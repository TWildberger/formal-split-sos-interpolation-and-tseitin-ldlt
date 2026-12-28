/-
  Solution.lean — Track W24B (`w24b_formal_split_sos_interpolation_and_tseitin_ldlt`)
  Choice-Free Pure-`Init` Lean v4.36.0 Proofs of All 15 Public Theorems (`0 sorry`,
  `0 Classical.choice`, `0 native_decide`, `0 Nat.sub`, `[propext, Quot.sound]` max).
-/
module

prelude
public import Init.Data.Fin.Basic
public import Init.Data.List.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Int.Pow
import Init.Data.Fin.Lemmas
import Init.Data.List.Lemmas
import Init.Omega
import Init.TacticsExtra
import Init.RCases

@[expose] public section

namespace SplitSoSInterpolationAndTseitinLDLT

-- ============================================================================
-- PART 0: Total Choice-Free Structural List & Arithmetic Combinators (`0 Nat.sub`)
-- ============================================================================

def InList {α : Type} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ InList x ys

def listMap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: listMap f xs

def listAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && listAll p xs

def natMax (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

def sumNatList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNatList xs

def sumListInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumListInt xs

def prodIntList : List Int → Int
  | [] => 1
  | x :: xs => x * prodIntList xs

def isPosInt : Int → Bool
  | .ofNat (_ + 1) => true
  | _ => false

def isNonnegInt : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

def isOddNat : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => isOddNat n

def boolToInt : Bool → Int
  | false => 0
  | true => 1

def boolXor : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

def allFin : (N : Nat) → List (Fin N)
  | 0 => []
  | N + 1 =>
    ⟨0, Nat.zero_lt_succ N⟩ ::
      listMap (fun i : Fin N => ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (allFin N)

def listGetInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetInt xs k

def listGetBoolPair : List (Bool × Bool) → Nat → (Bool × Bool)
  | [], _ => (false, false)
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetBoolPair xs k

def listGetBool : List Bool → Nat → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetBool xs k

-- ============================================================================
-- PART I: Pillar A — Shared `LetDAG`, `SplitSoSRefutation`, Monotone Extraction & `K24B_1`
-- ============================================================================

inductive SplitVar (nPriv nShared : Nat) where
  | priv (i : Fin nPriv)
  | shared (k : Fin nShared)

def evalSplitVar {nPriv nShared : Nat}
    (u : Fin nPriv → Int) (z : Fin nShared → Int) : SplitVar nPriv nShared → Int
  | .priv i => u i
  | .shared k => z k

def zeroVec (n : Nat) : Fin n → Int :=
  fun _ => 0

inductive GateOp (V : Type) where
  | const (c : Int)
  | input (v : V)
  | neg (src : Nat)
  | add (lhs rhs : Nat)
  | mul (lhs rhs : Nat)
  | sq (src : Nat)

structure LetDAG (V : Type) where
  gates : List (GateOp V)
  outIdx : Nat

def evalGateOp {V : Type} (inp : V → Int) (op : GateOp V) (env : List Int) : Int :=
  match op with
  | .const c => c
  | .input v => inp v
  | .neg s => -(listGetInt env s)
  | .add l r => listGetInt env l + listGetInt env r
  | .mul l r => listGetInt env l * listGetInt env r
  | .sq s =>
    let val := listGetInt env s
    val * val

def evalGates {V : Type} (inp : V → Int) : List (GateOp V) → List Int → List Int
  | [], env => env
  | op :: rest, env =>
    let val := evalGateOp inp op env
    evalGates inp rest (env ++ [val])

def evalLetDAG {V : Type} (D : LetDAG V) (inp : V → Int) : Int :=
  listGetInt (evalGates inp D.gates []) D.outIdx

def dagOps {V : Type} (D : LetDAG V) : Nat :=
  D.gates.length

def evalThresholdSep {V : Type} (D : LetDAG V) (inp : V → Int) : Bool :=
  isNonnegInt (evalLetDAG D inp)

inductive ArithTree (V : Type) where
  | const (c : Int)
  | input (v : V)
  | neg (t : ArithTree V)
  | add (l r : ArithTree V)
  | mul (l r : ArithTree V)

def evalArithTree {V : Type} (inp : V → Int) : ArithTree V → Int
  | .const c => c
  | .input v => inp v
  | .neg t => -(evalArithTree inp t)
  | .add l r => evalArithTree inp l + evalArithTree inp r
  | .mul l r => evalArithTree inp l * evalArithTree inp r

def arithTreeOps {V : Type} : ArithTree V → Nat
  | .const _ => 0
  | .input _ => 0
  | .neg t => 1 + arithTreeOps t
  | .add l r => 1 + arithTreeOps l + arithTreeOps r
  | .mul l r => 1 + arithTreeOps l + arithTreeOps r

def listGetTree {V : Type} : List (ArithTree V) → Nat → ArithTree V
  | [], _ => .const 0
  | t :: _, 0 => t
  | _ :: ts, k + 1 => listGetTree ts k

def unfoldGateToTree {V : Type} (op : GateOp V) (trees : List (ArithTree V)) : ArithTree V :=
  match op with
  | .const c => .const c
  | .input v => .input v
  | .neg s => .neg (listGetTree trees s)
  | .add l r => .add (listGetTree trees l) (listGetTree trees r)
  | .mul l r => .mul (listGetTree trees l) (listGetTree trees r)
  | .sq s =>
    let t := listGetTree trees s
    .mul t t

def unfoldGatesToTrees {V : Type} : List (GateOp V) → List (ArithTree V) → List (ArithTree V)
  | [], trees => trees
  | op :: rest, trees =>
    let t := unfoldGateToTree op trees
    unfoldGatesToTrees rest (trees ++ [t])

def unfoldDAGToTree {V : Type} (D : LetDAG V) : ArithTree V :=
  listGetTree (unfoldGatesToTrees D.gates []) D.outIdx

def wellFormedGates {V : Type} : List (GateOp V) → Nat → Bool
  | [], _ => true
  | op :: rest, avail =>
    let ok :=
      match op with
      | .const _ => true
      | .input _ => true
      | .neg s => Nat.ble (s + 1) avail
      | .add l r => Nat.ble (l + 1) avail && Nat.ble (r + 1) avail
      | .mul l r => Nat.ble (l + 1) avail && Nat.ble (r + 1) avail
      | .sq s => Nat.ble (s + 1) avail
    ok && wellFormedGates rest (avail + 1)

def wellFormedDAG {V : Type} (D : LetDAG V) : Bool :=
  match D.gates with
  | [] => false
  | _ => wellFormedGates D.gates 0 && Nat.ble (D.outIdx + 1) D.gates.length

def buildSquareChainGates : Nat → Nat → List (GateOp (Fin 1))
  | 0, _ => []
  | k + 1, prevIdx => .sq prevIdx :: buildSquareChainGates k (prevIdx + 1)

def sharedSquareChain (k : Nat) : LetDAG (Fin 1) where
  gates := .input ⟨0, Nat.zero_lt_succ 0⟩ :: buildSquareChainGates k 0
  outIdx := k

def evalWeightedSquares {V : Type} (inp : V → Int) : List (Int × LetDAG V) → Int
  | [] => 0
  | (w, p) :: rest =>
    let pv := evalLetDAG p inp
    w * (pv * pv) + evalWeightedSquares inp rest

def evalIdealPairs {V : Type} (inp : V → Int) : List (LetDAG V × LetDAG V) → Int
  | [] => 0
  | (m, f) :: rest =>
    evalLetDAG m inp * evalLetDAG f inp + evalIdealPairs inp rest

def evalSplitBranch {V : Type} (inp : V → Int)
    (sqs : List (Int × LetDAG V)) (its : List (LetDAG V × LetDAG V)) : Int :=
  evalWeightedSquares inp sqs + evalIdealPairs inp its

structure SplitSoSRefutation (nx ny nz : Nat)
    (axiomsA : List (LetDAG (SplitVar nx nz)))
    (axiomsB : List (LetDAG (SplitVar ny nz))) where
  refScale : Int
  refScalePos : 0 < refScale
  squaresA : List (Int × LetDAG (SplitVar nx nz))
  squaresANonneg : ∀ wp, InList wp squaresA → 0 ≤ wp.1
  idealA : List (LetDAG (SplitVar nx nz) × LetDAG (SplitVar nx nz))
  idealAValid : ∀ mf, InList mf idealA → InList mf.2 axiomsA
  branchADAG : LetDAG (SplitVar nx nz)
  branchADAGSound :
    ∀ (x : Fin nx → Int) (z : Fin nz → Int),
      evalLetDAG branchADAG (evalSplitVar x z) =
        evalSplitBranch (evalSplitVar x z) squaresA idealA
  squaresB : List (Int × LetDAG (SplitVar ny nz))
  squaresBNonneg : ∀ uq, InList uq squaresB → 0 ≤ uq.1
  idealB : List (LetDAG (SplitVar ny nz) × LetDAG (SplitVar ny nz))
  idealBValid : ∀ ng, InList ng idealB → InList ng.2 axiomsB
  branchBDAG : LetDAG (SplitVar ny nz)
  branchBDAGSound :
    ∀ (y : Fin ny → Int) (z : Fin nz → Int),
      evalLetDAG branchBDAG (evalSplitVar y z) =
        evalSplitBranch (evalSplitVar y z) squaresB idealB
  refutationEq :
    ∀ (x : Fin nx → Int) (y : Fin ny → Int) (z : Fin nz → Int),
      -refScale =
        evalLetDAG branchADAG (evalSplitVar x z) +
        evalLetDAG branchBDAG (evalSplitVar y z)

def splitDAGOps {nx ny nz : Nat}
    {axiomsA : List (LetDAG (SplitVar nx nz))}
    {axiomsB : List (LetDAG (SplitVar ny nz))}
    (π : SplitSoSRefutation nx ny nz axiomsA axiomsB) : Nat :=
  dagOps π.branchADAG + dagOps π.branchBDAG

def SatSplitSystem {nPriv nShared : Nat}
    (axioms : List (LetDAG (SplitVar nPriv nShared))) (z : Fin nShared → Int) : Prop :=
  ∃ u : Fin nPriv → Int, ∀ F, InList F axioms → evalLetDAG F (evalSplitVar u z) = 0

def specializeGateZeroPriv {nx nz : Nat}
    (op : GateOp (SplitVar nx nz)) (zeroMask : List Bool) : (GateOp (Fin nz) × Bool) :=
  match op with
  | .const c => (.const c, decide (c = 0))
  | .input (.priv _) => (.const 0, true)
  | .input (.shared k) => (.input k, false)
  | .neg s =>
    match listGetBool zeroMask s with
    | true => (.const 0, true)
    | false => (.neg s, false)
  | .add l r =>
    match listGetBool zeroMask l, listGetBool zeroMask r with
    | true, true => (.const 0, true)
    | _, _ => (.add l r, false)
  | .mul l r =>
    match listGetBool zeroMask l || listGetBool zeroMask r with
    | true => (.const 0, true)
    | false => (.mul l r, false)
  | .sq s =>
    match listGetBool zeroMask s with
    | true => (.const 0, true)
    | false => (.sq s, false)

def specializeGatesZeroPriv {nx nz : Nat} :
    List (GateOp (SplitVar nx nz)) → List Bool → List (GateOp (Fin nz))
  | [], _ => []
  | op :: rest, zMask =>
    let (op', isZ) := specializeGateZeroPriv op zMask
    op' :: specializeGatesZeroPriv rest (zMask ++ [isZ])

def extractSplitInterpolantDAG {nx ny nz : Nat}
    {axiomsA : List (LetDAG (SplitVar nx nz))}
    {axiomsB : List (LetDAG (SplitVar ny nz))}
    (π : SplitSoSRefutation nx ny nz axiomsA axiomsB) : LetDAG (Fin nz) where
  gates := specializeGatesZeroPriv π.branchADAG.gates []
  outIdx := π.branchADAG.outIdx

def inferMonoGateFlag {V : Type} (op : GateOp V) (flags : List (Bool × Bool)) : (Bool × Bool) :=
  match op with
  | .const c => (true, isNonnegInt c)
  | .input _ => (true, true)
  | .neg _ => (false, false)
  | .add l r =>
    let (ml, nl) := listGetBoolPair flags l
    let (mr, nr) := listGetBoolPair flags r
    (ml && mr, nl && nr)
  | .mul l r =>
    let (ml, nl) := listGetBoolPair flags l
    let (mr, nr) := listGetBoolPair flags r
    (ml && nl && mr && nr, nl && nr)
  | .sq s =>
    let (ms, ns) := listGetBoolPair flags s
    (ms && ns, true)

def inferMonoFlags {V : Type} : List (GateOp V) → List (Bool × Bool) → List (Bool × Bool)
  | [], flags => flags
  | op :: rest, flags =>
    let fl := inferMonoGateFlag op flags
    inferMonoFlags rest (flags ++ [fl])

def validMonotoneDAG {V : Type} (D : LetDAG V) : Bool :=
  (listGetBoolPair (inferMonoFlags D.gates []) D.outIdx).1

def PointwiseNonneg {n : Nat} (z : Fin n → Int) : Prop :=
  ∀ k : Fin n, 0 ≤ z k

def PointwiseLe {n : Nat} (z z' : Fin n → Int) : Prop :=
  ∀ k : Fin n, z k ≤ z' k

def BoolVecLe {n : Nat} (b b' : Fin n → Bool) : Prop :=
  ∀ k : Fin n, b k = true → b' k = true

def boolVecToInt {n : Nat} (b : Fin n → Bool) : Fin n → Int :=
  fun k => boolToInt (b k)

def SeparatesOnCube {nz : Nat}
    (D : LetDAG (Fin nz))
    (satABool satBBool : (Fin nz → Bool) → Prop) : Prop :=
  (∀ b, satABool b → evalThresholdSep D (boolVecToInt b) = true) ∧
  (∀ b, satBBool b → evalThresholdSep D (boolVecToInt b) = false)

def MonotoneOnCube {nz : Nat} (D : LetDAG (Fin nz)) : Prop :=
  ∀ b b' : Fin nz → Bool,
    BoolVecLe b b' →
    evalThresholdSep D (boolVecToInt b) = true →
    evalThresholdSep D (boolVecToInt b') = true

def f1_0 : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩
def f2_0 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
def f2_1 : Fin 2 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩

def cliqueCoverAxiomA0 : LetDAG (SplitVar 1 2) where
  gates :=
    [ .input (.shared f2_0)
    , .input (.shared f2_1)
    , .add 0 1
    , .const (-1)
    , .add 2 3
    , .input (.priv f1_0)
    , .sq 5
    , .neg 6
    , .add 4 7
    ]
  outIdx := 8

def cliqueCoverAxiomsA : List (LetDAG (SplitVar 1 2)) :=
  [cliqueCoverAxiomA0]

def coloringExclAxiomB0 : LetDAG (SplitVar 2 2) :=
  { gates := [.input (.priv f2_0), .const (-1), .add 0 1], outIdx := 2 }

def coloringExclAxiomB1 : LetDAG (SplitVar 2 2) :=
  { gates := [.input (.priv f2_0), .input (.shared f2_0), .mul 0 1], outIdx := 2 }

def coloringExclAxiomB2 : LetDAG (SplitVar 2 2) :=
  { gates := [.input (.priv f2_1), .const (-1), .add 0 1], outIdx := 2 }

def coloringExclAxiomB3 : LetDAG (SplitVar 2 2) :=
  { gates := [.input (.priv f2_1), .input (.shared f2_1), .mul 0 1], outIdx := 2 }

def coloringExclAxiomsB : List (LetDAG (SplitVar 2 2)) :=
  [coloringExclAxiomB0, coloringExclAxiomB1, coloringExclAxiomB2, coloringExclAxiomB3]

def setCoord0 {n : Nat} (val : Int) (u : Fin (n + 1) → Int) : Fin (n + 1) → Int :=
  fun i =>
    match i.1 with
    | 0 => val
    | _ => u i

def mixedSecondDiff0 {nx ny nz : Nat}
    (H : (Fin (nx + 1) → Int) → (Fin (ny + 1) → Int) → (Fin nz → Int) → Int)
    (xBase : Fin (nx + 1) → Int) (yBase : Fin (ny + 1) → Int) (z : Fin nz → Int) : Int :=
  H (setCoord0 1 xBase) (setCoord0 1 yBase) z -
  H (setCoord0 1 xBase) (setCoord0 0 yBase) z -
  H (setCoord0 0 xBase) (setCoord0 1 yBase) z +
  H (setCoord0 0 xBase) (setCoord0 0 yBase) z

def coupledSquareXY {nx ny nz : Nat}
    (x : Fin (nx + 1) → Int) (y : Fin (ny + 1) → Int) (_ : Fin nz → Int) : Int :=
  let d := x ⟨0, Nat.zero_lt_succ nx⟩ - y ⟨0, Nat.zero_lt_succ ny⟩
  d * d

-- ============================================================================
-- PART II: Pillar B — `F_2` Parity Systems, `LDL^T` SoS Pseudo-Expectations & Tseitin
-- ============================================================================

structure ParityEq (v : Nat) where
  vars : List (Fin v)
  rhsOdd : Bool

abbrev F2ParitySystem (v : Nat) := List (ParityEq v)

def evalParityLHS {v : Nat} (x : Fin v → Bool) : List (Fin v) → Bool
  | [] => false
  | i :: rest => boolXor (x i) (evalParityLHS x rest)

def satisfiesF2System {v : Nat} (sys : F2ParitySystem v) (x : Fin v → Bool) : Prop :=
  ∀ eq, InList eq sys → evalParityLHS x eq.vars = eq.rhsOdd

def countFinInEqs {v : Nat} (target : Fin v) : List (ParityEq v) → Nat
  | [] => 0
  | eq :: rest =>
    let here := sumNatList (listMap (fun j => match Nat.beq j.1 target.1 with | true => 1 | false => 0) eq.vars)
    here + countFinInEqs target rest

def xorRhsList {v : Nat} : List (ParityEq v) → Bool
  | [] => false
  | eq :: rest => boolXor eq.rhsOdd (xorRhsList rest)

def listAny {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => p x || listAny p xs

def finListEq {v : Nat} : List (Fin v) → List (Fin v) → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a.1 b.1 && finListEq as bs
  | _, _ => false

def parityEqBeq {v : Nat} (e1 e2 : ParityEq v) : Bool :=
  finListEq e1.vars e2.vars && Bool.beq e1.rhsOdd e2.rhsOdd

def validF2LinearRefutationBool {v : Nat} (sys : F2ParitySystem v) (witness : List (ParityEq v)) : Bool :=
  listAll (fun eq => listAny (fun sEq => parityEqBeq eq sEq) sys) witness &&
  listAll (fun i => !(isOddNat (countFinInEqs i witness))) (allFin v) &&
  xorRhsList witness

abbrev Exps (v : Nat) := Fin v → Nat
abbrev SoSPoly (v : Nat) := List (Exps v × Int)

def zeroExps (v : Nat) : Exps v :=
  fun _ => 0

def addExps {v : Nat} (e1 e2 : Exps v) : Exps v :=
  fun i => e1 i + e2 i

def expsEq {v : Nat} (e1 e2 : Exps v) : Bool :=
  listAll (fun i => Nat.beq (e1 i) (e2 i)) (allFin v)

def expsDeg {v : Nat} (e : Exps v) : Nat :=
  sumNatList (listMap e (allFin v))

def sosPolyDeg {v : Nat} : SoSPoly v → Nat
  | [] => 0
  | (e, _) :: ts => natMax (expsDeg e) (sosPolyDeg ts)

def coeffAt {v : Nat} : SoSPoly v → Exps v → Int
  | [], _ => 0
  | (e, c) :: ts, m =>
    (match expsEq e m with | true => c | false => 0) + coeffAt ts m

def PolyEq {v : Nat} (P Q : SoSPoly v) : Prop :=
  ∀ m : Exps v, coeffAt P m = coeffAt Q m

def sosPolyScale {v : Nat} (k : Int) : SoSPoly v → SoSPoly v
  | [] => []
  | (e, c) :: ts => (e, k * c) :: sosPolyScale k ts

def sosPolyMulTerm {v : Nat} (e1 : Exps v) (c1 : Int) : SoSPoly v → SoSPoly v
  | [] => []
  | (e2, c2) :: ts => (addExps e1 e2, c1 * c2) :: sosPolyMulTerm e1 c1 ts

def sosPolyMul {v : Nat} : SoSPoly v → SoSPoly v → SoSPoly v
  | [], _ => []
  | (e1, c1) :: ts, Q => sosPolyMulTerm e1 c1 Q ++ sosPolyMul ts Q

def evalExpsAt {v : Nat} (e : Exps v) (z : Fin v → Int) : Int :=
  prodIntList (listMap (fun i => (z i) ^ (e i)) (allFin v))

def evalSoSPolyAt {v : Nat} : SoSPoly v → (Fin v → Int) → Int
  | [], _ => 0
  | (e, c) :: ts, z => c * evalExpsAt e z + evalSoSPolyAt ts z

def evalFunctional {v : Nat} (μ : Exps v → Int) : SoSPoly v → Int
  | [] => 0
  | (e, c) :: ts => c * μ e + evalFunctional μ ts

def sumFinInt (r : Nat) (g : Fin r → Int) : Int :=
  sumListInt (listMap g (allFin r))

def basisPoly {v r : Nat} (basis : Fin r → Exps v) (qCoeffs : Fin r → Int) : SoSPoly v :=
  listMap (fun i => (basis i, qCoeffs i)) (allFin r)

def validGramLDLTBool {v r : Nat} (μ : Exps v → Int) (basis : Fin r → Exps v)
    (sCong : Int) (L : Fin r → Fin r → Int) (D : Fin r → Int) : Bool :=
  isPosInt sCong &&
  listAll (fun a => isNonnegInt (D a)) (allFin r) &&
  listAll (fun i =>
    listAll (fun j =>
      decide (sCong * μ (addExps (basis i) (basis j)) =
        sumFinInt r (fun a => D a * L i a * L j a))) (allFin r)) (allFin r)

def ValidGramLDLT {v r : Nat} (μ : Exps v → Int) (basis : Fin r → Exps v)
    (sCong : Int) (L : Fin r → Fin r → Int) (D : Fin r → Int) : Prop :=
  0 < sCong ∧
  (∀ a : Fin r, 0 ≤ D a) ∧
  (∀ i j : Fin r,
    sCong * μ (addExps (basis i) (basis j)) =
      sumFinInt r (fun a => D a * L i a * L j a))

def expandSquares {v : Nat} : List (Int × SoSPoly v) → SoSPoly v
  | [] => []
  | (w, q) :: rest => sosPolyScale w (sosPolyMul q q) ++ expandSquares rest

def expandIdeal {v : Nat} : List (SoSPoly v × SoSPoly v) → SoSPoly v
  | [] => []
  | (m, f) :: rest => sosPolyMul m f ++ expandIdeal rest

structure SoSRefutation {v : Nat} (d : Nat) (axioms : List (SoSPoly v)) where
  refScale : Int
  refScalePos : 0 < refScale
  squares : List (Int × SoSPoly v)
  squaresValid : ∀ wq, InList wq squares → 0 ≤ wq.1 ∧ sosPolyDeg wq.2 * 2 ≤ d
  idealTerms : List (SoSPoly v × SoSPoly v)
  idealValid : ∀ mf, InList mf idealTerms → InList mf.2 axioms ∧ sosPolyDeg mf.1 + sosPolyDeg mf.2 ≤ d
  refutationEq : PolyEq [(zeroExps v, -refScale)] (expandSquares squares ++ expandIdeal idealTerms)

def annihilatesAllAxiomsBool {v : Nat} (μ : Exps v → Int) (axioms : List (SoSPoly v)) : Bool :=
  listAll (fun f => decide (evalFunctional μ f = 0)) axioms

def varExp (v : Nat) (idx : Nat) (pow : Nat) : Exps v :=
  fun i => match Nat.beq i.1 idx with | true => pow | false => 0

def pairExp (v : Nat) (i1 i2 : Nat) : Exps v :=
  addExps (varExp v i1 1) (varExp v i2 1)

def tripleExp (v : Nat) (i1 i2 i3 : Nat) : Exps v :=
  addExps (pairExp v i1 i2) (varExp v i3 1)

def quadExp (v : Nat) (i1 i2 i3 i4 : Nat) : Exps v :=
  addExps (pairExp v i1 i2) (pairExp v i3 i4)

def spinSqAxioms (v : Nat) : List (SoSPoly v) :=
  listMap (fun i : Fin v => [(varExp v i.1 2, 1), (zeroExps v, -1)]) (allFin v)

def mkFinLit : (k rem : Nat) → Fin (rem + k + 1)
  | 0, rem => ⟨0, Nat.zero_lt_succ rem⟩
  | k + 1, rem =>
    let prev := mkFinLit k rem
    ⟨prev.1 + 1, Nat.succ_lt_succ prev.2⟩

def xor4F2System : F2ParitySystem 4 :=
  [ { vars := [mkFinLit 0 3, mkFinLit 1 2, mkFinLit 2 1, mkFinLit 3 0], rhsOdd := true }
  , { vars := [mkFinLit 0 3, mkFinLit 1 2], rhsOdd := false }
  , { vars := [mkFinLit 2 1, mkFinLit 3 0], rhsOdd := false }
  ]

def xor4Coupled4XorAxioms : List (SoSPoly 4) :=
  spinSqAxioms 4 ++
  [ [(quadExp 4 0 1 2 3, 1), (zeroExps 4, 1)]
  , [(pairExp 4 0 1, 1), (zeroExps 4, -1)]
  , [(pairExp 4 2 3, 1), (zeroExps 4, -1)]
  ]

def deg1Basis4Raw : Fin 5 → Exps 4 :=
  fun u =>
    match u.1 with
    | 0 => zeroExps 4
    | 1 => varExp 4 0 1
    | 2 => varExp 4 1 1
    | 3 => varExp 4 2 1
    | _ => varExp 4 3 1

def deg1Basis4Face : Fin 3 → Exps 4 :=
  fun u =>
    match u.1 with
    | 0 => zeroExps 4
    | 1 => varExp 4 0 1
    | _ => varExp 4 2 1

def k4F2System : F2ParitySystem 6 :=
  [ { vars := [mkFinLit 0 5, mkFinLit 1 4, mkFinLit 2 3], rhsOdd := true }
  , { vars := [mkFinLit 0 5, mkFinLit 3 2, mkFinLit 4 1], rhsOdd := true }
  , { vars := [mkFinLit 1 4, mkFinLit 3 2, mkFinLit 5 0], rhsOdd := true }
  , { vars := [mkFinLit 2 3, mkFinLit 4 1, mkFinLit 5 0], rhsOdd := false }
  ]

def k4BalancedSplitAxioms : List (SoSPoly 6) :=
  spinSqAxioms 6 ++
  [ [(pairExp 6 0 1, 1), (varExp 6 2 1, 1)]
  , [(pairExp 6 0 2, 1), (varExp 6 1 1, 1)]
  , [(pairExp 6 1 2, 1), (varExp 6 0 1, 1)]
  , [(pairExp 6 0 3, 1), (varExp 6 4 1, 1)]
  , [(pairExp 6 0 4, 1), (varExp 6 3 1, 1)]
  , [(pairExp 6 3 4, 1), (varExp 6 0 1, 1)]
  , [(pairExp 6 1 3, 1), (varExp 6 5 1, 1)]
  , [(pairExp 6 1 5, 1), (varExp 6 3 1, 1)]
  , [(pairExp 6 3 5, 1), (varExp 6 1 1, 1)]
  , [(pairExp 6 2 4, 1), (varExp 6 5 1, -1)]
  , [(pairExp 6 2 5, 1), (varExp 6 4 1, -1)]
  , [(pairExp 6 4 5, 1), (varExp 6 2 1, -1)]
  ]

def k5F2System : F2ParitySystem 10 :=
  [ { vars := [mkFinLit 0 9, mkFinLit 1 8, mkFinLit 2 7, mkFinLit 3 6], rhsOdd := true }
  , { vars := [mkFinLit 0 9, mkFinLit 4 5, mkFinLit 5 4, mkFinLit 6 3], rhsOdd := true }
  , { vars := [mkFinLit 1 8, mkFinLit 4 5, mkFinLit 7 2, mkFinLit 8 1], rhsOdd := true }
  , { vars := [mkFinLit 2 7, mkFinLit 5 4, mkFinLit 7 2, mkFinLit 9 0], rhsOdd := true }
  , { vars := [mkFinLit 3 6, mkFinLit 6 3, mkFinLit 8 1, mkFinLit 9 0], rhsOdd := true }
  ]

def k5FullDegree4AndSplitAxioms : List (SoSPoly 10) :=
  spinSqAxioms 10 ++
  [ [(quadExp 10 0 1 2 3, 1), (zeroExps 10, 1)]
  , [(quadExp 10 0 4 5 6, 1), (zeroExps 10, 1)]
  , [(quadExp 10 1 4 7 8, 1), (zeroExps 10, 1)]
  , [(quadExp 10 2 5 7 9, 1), (zeroExps 10, 1)]
  , [(quadExp 10 3 6 8 9, 1), (zeroExps 10, 1)]
  , [(pairExp 10 0 1, 1), (pairExp 10 2 3, 1)]
  , [(pairExp 10 0 2, 1), (pairExp 10 1 3, 1)]
  , [(pairExp 10 0 3, 1), (pairExp 10 1 2, 1)]
  , [(pairExp 10 0 4, 1), (pairExp 10 5 6, 1)]
  , [(pairExp 10 0 5, 1), (pairExp 10 4 6, 1)]
  , [(pairExp 10 0 6, 1), (pairExp 10 4 5, 1)]
  , [(pairExp 10 1 4, 1), (pairExp 10 7 8, 1)]
  , [(pairExp 10 1 7, 1), (pairExp 10 4 8, 1)]
  , [(pairExp 10 1 8, 1), (pairExp 10 4 7, 1)]
  , [(pairExp 10 2 5, 1), (pairExp 10 7 9, 1)]
  , [(pairExp 10 2 7, 1), (pairExp 10 5 9, 1)]
  , [(pairExp 10 2 9, 1), (pairExp 10 5 7, 1)]
  , [(pairExp 10 3 6, 1), (pairExp 10 8 9, 1)]
  , [(pairExp 10 3 8, 1), (pairExp 10 6 9, 1)]
  , [(pairExp 10 3 9, 1), (pairExp 10 6 8, 1)]
  ]

def deg1Basis3 : Fin 4 → Exps 3 :=
  fun u =>
    match u.1 with
    | 0 => zeroExps 3
    | 1 => varExp 3 0 1
    | 2 => varExp 3 1 1
    | _ => varExp 3 2 1

def mutantNegPivotMoments3 (e : Exps 3) : Int :=
  match Nat.ble (expsDeg e) 2 with
  | false => 0
  | true =>
    match expsEq e (zeroExps 3) || expsEq e (varExp 3 0 2) ||
          expsEq e (varExp 3 1 2) || expsEq e (varExp 3 2 2) with
    | true => 3
    | false =>
      match expsEq e (pairExp 3 0 1) || expsEq e (pairExp 3 1 2) || expsEq e (pairExp 3 0 2) with
      | true => -2
      | false => 0

def mutantNegPivotFactorL3 : Fin 4 → Fin 4 → Int :=
  fun i a =>
    match i.1, a.1 with
    | 0, 0 => 1
    | 1, 1 => 3
    | 2, 1 => -2
    | 2, 2 => 1
    | 3, 1 => -2
    | 3, 2 => -2
    | 3, 3 => 1
    | _, _ => 0

def mutantNegPivotPivotsD3 : Fin 4 → Int :=
  fun a =>
    match a.1 with
    | 0 => 9
    | 1 => 1
    | 2 => 5
    | _ => -15

def c3Odd2XorFullAxioms : List (SoSPoly 3) :=
  spinSqAxioms 3 ++
  [ [(pairExp 3 0 1, 1), (zeroExps 3, 1)]
  , [(pairExp 3 0 2, 1), (zeroExps 3, 1)]
  , [(pairExp 3 1 2, 1), (zeroExps 3, 1)]
  ]

def c3Odd2XorOmittedThirdAxioms : List (SoSPoly 3) :=
  spinSqAxioms 3 ++
  [ [(pairExp 3 0 1, 1), (zeroExps 3, 1)]
  , [(pairExp 3 0 2, 1), (zeroExps 3, 1)]
  ]

-- ============================================================================
-- PRIVATE PROOF INFRASTRUCTURE (`0 Classical.choice`, `0 Nat.sub`, `0 native_decide`)
-- ============================================================================

private theorem bool_and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true =>
    cases b with
    | false => exact Bool.noConfusion h
    | true => exact ⟨rfl, rfl⟩

private theorem bool_or_true {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false =>
    cases b with
    | true => exact Or.inr rfl
    | false => exact Bool.noConfusion h

private theorem nat_beq_eq {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem nat_beq_refl (a : Nat) : Nat.beq a a = true :=
  Nat.beq_refl a

private theorem nat_ble_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem nat_le_ble {a b : Nat} (h : a ≤ b) : Nat.ble a b = true :=
  Nat.ble_eq_true_of_le h

private theorem natMax_ge_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  cases h : Nat.ble a b with
  | true => exact nat_ble_le h
  | false => exact Nat.le_refl a

private theorem natMax_ge_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl b
  | false =>
    cases Nat.le_total a b with
    | inl hab =>
      rw [nat_le_ble hab] at h
      exact Bool.noConfusion h
    | inr hba => exact hba

private theorem isPosInt_iff_pos (z : Int) : isPosInt z = true ↔ 0 < z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · nomatch h
      · nomatch h
    | succ k => exact ⟨fun _ => Int.ofNat_succ_pos k, fun _ => rfl⟩
  | negSucc _ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · nomatch h
    · nomatch h

private theorem isNonnegInt_iff_nonneg (z : Int) : isNonnegInt z = true ↔ 0 ≤ z := by
  cases z with
  | ofNat n => exact ⟨fun _ => Int.natCast_nonneg n, fun _ => rfl⟩
  | negSucc k =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · nomatch h
    · have hn : Int.negSucc k < 0 := Int.negSucc_lt_zero k
      omega

private theorem isNonnegInt_false_of_neg {z : Int} (h : z < 0) : isNonnegInt z = false := by
  cases hB : isNonnegInt z with
  | false => rfl
  | true =>
    have hnn := (isNonnegInt_iff_nonneg z).mp hB
    omega

private theorem int_mul_self_nonneg (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n => exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc k =>
    have hn : Int.negSucc k < 0 := Int.negSucc_lt_zero k
    have hpos : 0 ≤ -(Int.negSucc k) := by omega
    have hEq : (-(Int.negSucc k)) * (-(Int.negSucc k)) = Int.negSucc k * Int.negSucc k := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← hEq]
    exact Int.mul_nonneg hpos hpos

private theorem inList_append_iff {α : Type} {x : α} {as bs : List α} :
    InList x (as ++ bs) ↔ (InList x as ∨ InList x bs) := by
  induction as with
  | nil =>
    refine ⟨fun h => Or.inr h, fun h => ?_⟩
    cases h with
    | inl h0 => exact False.elim h0
    | inr h1 => exact h1
  | cons a rest ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with
      | inl ha => exact Or.inl (Or.inl ha)
      | inr hr =>
        cases ih.mp hr with
        | inl h1 => exact Or.inl (Or.inr h1)
        | inr h2 => exact Or.inr h2
    · cases h with
      | inl h1 =>
        cases h1 with
        | inl ha => exact Or.inl ha
        | inr hr => exact Or.inr (ih.mpr (Or.inl hr))
      | inr h2 => exact Or.inr (ih.mpr (Or.inr h2))

private theorem inList_map_of {α β : Type} (f : α → β) {x : α} {xs : List α}
    (h : InList x xs) : InList (f x) (listMap f xs) := by
  induction xs with
  | nil => exact False.elim h
  | cons y rest ih =>
    cases h with
    | inl hxy =>
      subst hxy
      exact Or.inl rfl
    | inr hr => exact Or.inr (ih hr)

private theorem inList_map_elim {α β : Type} {f : α → β} {y : β} {xs : List α}
    (h : InList y (listMap f xs)) : ∃ x, InList x xs ∧ f x = y := by
  induction xs with
  | nil => exact False.elim h
  | cons x rest ih =>
    cases h with
    | inl hy => exact ⟨x, Or.inl rfl, hy.symm⟩
    | inr hr =>
      rcases ih hr with ⟨z, hz, hfz⟩
      exact ⟨z, Or.inr hz, hfz⟩

private theorem listAll_elim {α : Type} {p : α → Bool} {xs : List α}
    (h : listAll p xs = true) : ∀ x, InList x xs → p x = true := by
  induction xs with
  | nil =>
    intro _ hIn
    exact False.elim hIn
  | cons y rest ih =>
    unfold listAll at h
    rcases bool_and_true h with ⟨hpy, hrest⟩
    intro x hIn
    cases hIn with
    | inl hxy =>
      subst hxy
      exact hpy
    | inr hr => exact ih hrest x hr

private theorem listAny_elim {α : Type} {p : α → Bool} {xs : List α}
    (h : listAny p xs = true) : ∃ x, InList x xs ∧ p x = true := by
  induction xs with
  | nil => exact Bool.noConfusion h
  | cons y rest ih =>
    unfold listAny at h
    cases bool_or_true h with
    | inl hpy => exact ⟨y, Or.inl rfl, hpy⟩
    | inr hrest =>
      rcases ih hrest with ⟨x, hx, hpx⟩
      exact ⟨x, Or.inr hx, hpx⟩

private theorem mem_allFin {N : Nat} (i : Fin N) : InList i (allFin N) := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    unfold allFin
    match i with
    | ⟨0, _⟩ =>
      left
      exact Fin.ext rfl
    | ⟨k + 1, hk⟩ =>
      right
      let j : Fin N := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      exact inList_map_of (fun u : Fin N => (⟨u.1 + 1, Nat.succ_lt_succ u.2⟩ : Fin (N + 1))) (ih j)

-- ----------------------------------------------------------------------------
-- Pillar A Proofs (Theorems 1–7)
-- ----------------------------------------------------------------------------

theorem split_sos_branch_x_invariance {nx ny nz : Nat}
    {axiomsA : List (LetDAG (SplitVar nx nz))}
    {axiomsB : List (LetDAG (SplitVar ny nz))}
    (π : SplitSoSRefutation nx ny nz axiomsA axiomsB)
    (x : Fin nx → Int) (y : Fin ny → Int) (z : Fin nz → Int) :
    evalLetDAG π.branchADAG (evalSplitVar (zeroVec nx) z) =
      evalLetDAG π.branchADAG (evalSplitVar x z) ∧
    evalLetDAG π.branchBDAG (evalSplitVar (zeroVec ny) z) =
      evalLetDAG π.branchBDAG (evalSplitVar y z) := by
  refine ⟨?_, ?_⟩
  · have h0 := π.refutationEq (zeroVec nx) (zeroVec ny) z
    have hx := π.refutationEq x (zeroVec ny) z
    omega
  · have h0 := π.refutationEq (zeroVec nx) (zeroVec ny) z
    have hy := π.refutationEq (zeroVec nx) y z
    omega

private theorem specializeGatesZeroPriv_length {nx nz : Nat} :
    ∀ (gs : List (GateOp (SplitVar nx nz))) (zMask : List Bool),
      (specializeGatesZeroPriv gs zMask).length = gs.length
  | [], _ => rfl
  | op :: rest, zMask => by
    unfold specializeGatesZeroPriv
    dsimp
    exact congrArg (· + 1) (specializeGatesZeroPriv_length rest (zMask ++ [(specializeGateZeroPriv op zMask).2]))

private theorem listGetInt_append_step :
    ∀ (env : List Int) (v : Int) (zMask : List Bool) (b : Bool),
      env.length = zMask.length →
      (∀ k, listGetBool zMask k = true → listGetInt env k = 0) →
      (b = true → v = 0) →
      ∀ k, listGetBool (zMask ++ [b]) k = true → listGetInt (env ++ [v]) k = 0
  | [], v, [], b, _, _, hb, k, hk => by
    cases k with
    | zero => exact hb hk
    | succ k' => exact Bool.noConfusion hk
  | _ :: _, _, [], _, hLen, _, _, _, _ => Nat.noConfusion hLen
  | [], _, _ :: _, _, hLen, _, _, _, _ => Nat.noConfusion hLen
  | x :: xs, v, m :: ms, b, hLen, hPrev, hb, k, hk => by
    cases k with
    | zero => exact hPrev 0 hk
    | succ k' =>
      exact listGetInt_append_step xs v ms b (Nat.succ.inj hLen)
        (fun j hj => hPrev (j + 1) hj) hb k' hk

private theorem specializeGateZeroPriv_eval {nx nz : Nat}
    (z : Fin nz → Int) (op : GateOp (SplitVar nx nz))
    (env : List Int) (zMask : List Bool)
    (hMask : ∀ k, listGetBool zMask k = true → listGetInt env k = 0) :
    evalGateOp z (specializeGateZeroPriv op zMask).1 env =
      evalGateOp (evalSplitVar (zeroVec nx) z) op env ∧
    ((specializeGateZeroPriv op zMask).2 = true →
      evalGateOp (evalSplitVar (zeroVec nx) z) op env = 0) := by
  cases op with
  | const c =>
    refine ⟨rfl, ?_⟩
    intro hc
    exact of_decide_eq_true hc
  | input sv =>
    cases sv with
    | priv i => exact ⟨rfl, fun _ => rfl⟩
    | shared k => exact ⟨rfl, fun h => Bool.noConfusion h⟩
  | neg s =>
    dsimp [specializeGateZeroPriv]
    cases hs : listGetBool zMask s with
    | true =>
      dsimp [evalGateOp]
      rw [hMask s hs]
      exact ⟨rfl, fun _ => rfl⟩
    | false =>
      exact ⟨rfl, fun h => Bool.noConfusion h⟩
  | add l r =>
    dsimp [specializeGateZeroPriv]
    cases hl : listGetBool zMask l with
    | true =>
      cases hr : listGetBool zMask r with
      | true =>
        dsimp [evalGateOp]
        rw [hMask l hl, hMask r hr]
        exact ⟨rfl, fun _ => rfl⟩
      | false =>
        exact ⟨rfl, fun h => Bool.noConfusion h⟩
    | false =>
      cases hr : listGetBool zMask r <;> exact ⟨rfl, fun h => Bool.noConfusion h⟩
  | mul l r =>
    dsimp [specializeGateZeroPriv]
    cases hOr : (listGetBool zMask l || listGetBool zMask r) with
    | false =>
      exact ⟨rfl, fun h => Bool.noConfusion h⟩
    | true =>
      dsimp [evalGateOp]
      cases bool_or_true hOr with
      | inl hl =>
        rw [hMask l hl, Int.zero_mul]
        exact ⟨rfl, fun _ => rfl⟩
      | inr hr =>
        rw [hMask r hr, Int.mul_zero]
        exact ⟨rfl, fun _ => rfl⟩
  | sq s =>
    dsimp [specializeGateZeroPriv]
    cases hs : listGetBool zMask s with
    | true =>
      dsimp [evalGateOp]
      rw [hMask s hs]
      exact ⟨rfl, fun _ => rfl⟩
    | false =>
      exact ⟨rfl, fun h => Bool.noConfusion h⟩

private theorem specializeGatesZeroPriv_eval {nx nz : Nat} (z : Fin nz → Int) :
    ∀ (gs : List (GateOp (SplitVar nx nz))) (env : List Int) (zMask : List Bool),
      env.length = zMask.length →
      (∀ k, listGetBool zMask k = true → listGetInt env k = 0) →
      evalGates z (specializeGatesZeroPriv gs zMask) env =
        evalGates (evalSplitVar (zeroVec nx) z) gs env
  | [], _, _, _, _ => rfl
  | op :: rest, env, zMask, hLen, hMask => by
    rcases specializeGateZeroPriv_eval z op env zMask hMask with ⟨hVal, hIsZ⟩
    unfold specializeGatesZeroPriv evalGates
    rcases hSp : specializeGateZeroPriv op zMask with ⟨op', isZ⟩
    rw [hSp] at hVal hIsZ
    dsimp at hVal hIsZ ⊢
    rw [hVal]
    let val := evalGateOp (evalSplitVar (zeroVec nx) z) op env
    have hLen' : (env ++ [val]).length = (zMask ++ [isZ]).length := by
      rw [List.length_append, List.length_append, hLen]
      rfl
    exact specializeGatesZeroPriv_eval z rest (env ++ [val]) (zMask ++ [isZ]) hLen'
      (listGetInt_append_step env val zMask isZ hLen hMask hIsZ)

private theorem extractSplitInterpolantDAG_eval {nx ny nz : Nat}
    {axiomsA : List (LetDAG (SplitVar nx nz))}
    {axiomsB : List (LetDAG (SplitVar ny nz))}
    (π : SplitSoSRefutation nx ny nz axiomsA axiomsB) (z : Fin nz → Int) :
    evalLetDAG (extractSplitInterpolantDAG π) z =
      evalLetDAG π.branchADAG (evalSplitVar (zeroVec nx) z) := by
  unfold evalLetDAG extractSplitInterpolantDAG
  dsimp
  rw [specializeGatesZeroPriv_eval z π.branchADAG.gates [] [] rfl (fun k hk => Bool.noConfusion hk)]

private theorem evalWeightedSquares_nonneg {V : Type} (inp : V → Int) :
    ∀ (sqs : List (Int × LetDAG V)),
      (∀ wp, InList wp sqs → 0 ≤ wp.1) →
      0 ≤ evalWeightedSquares inp sqs
  | [], _ => Int.le_refl 0
  | (w, p) :: rest, hW => by
    unfold evalWeightedSquares
    dsimp
    have hw : 0 ≤ w := hW (w, p) (Or.inl rfl)
    have hsq : 0 ≤ evalLetDAG p inp * evalLetDAG p inp := int_mul_self_nonneg _
    have h1 : 0 ≤ w * (evalLetDAG p inp * evalLetDAG p inp) := Int.mul_nonneg hw hsq
    have h2 := evalWeightedSquares_nonneg inp rest (fun wp hwp => hW wp (Or.inr hwp))
    omega

private theorem evalIdealPairs_zero_of_sat {V : Type} (inp : V → Int)
    (axioms : List (LetDAG V)) (hSat : ∀ F, InList F axioms → evalLetDAG F inp = 0) :
    ∀ (its : List (LetDAG V × LetDAG V)),
      (∀ mf, InList mf its → InList mf.2 axioms) →
      evalIdealPairs inp its = 0
  | [], _ => rfl
  | (m, f) :: rest, hVal => by
    unfold evalIdealPairs
    rw [hSat f (hVal (m, f) (Or.inl rfl)), Int.mul_zero, Int.zero_add]
    exact evalIdealPairs_zero_of_sat inp axioms hSat rest (fun mf hmf => hVal mf (Or.inr hmf))

theorem split_sos_feasible_real_interpolant_sound_and_b5_size_bounded {nx ny nz : Nat}
    {axiomsA : List (LetDAG (SplitVar nx nz))}
    {axiomsB : List (LetDAG (SplitVar ny nz))}
    (π : SplitSoSRefutation nx ny nz axiomsA axiomsB) :
    dagOps (extractSplitInterpolantDAG π) ≤ splitDAGOps π ∧
    (∀ z : Fin nz → Int, SatSplitSystem axiomsA z →
      0 ≤ evalLetDAG (extractSplitInterpolantDAG π) z ∧
      evalThresholdSep (extractSplitInterpolantDAG π) z = true) ∧
    (∀ z : Fin nz → Int, SatSplitSystem axiomsB z →
      evalLetDAG (extractSplitInterpolantDAG π) z ≤ -π.refScale ∧
      evalThresholdSep (extractSplitInterpolantDAG π) z = false) ∧
    (∀ z : Fin nz → Int, ¬ (SatSplitSystem axiomsA z ∧ SatSplitSystem axiomsB z)) := by
  have hSize : dagOps (extractSplitInterpolantDAG π) ≤ splitDAGOps π := by
    unfold dagOps extractSplitInterpolantDAG splitDAGOps
    dsimp
    rw [specializeGatesZeroPriv_length]
    exact Nat.le_add_right _ _
  have hASound : ∀ z : Fin nz → Int, SatSplitSystem axiomsA z →
      0 ≤ evalLetDAG (extractSplitInterpolantDAG π) z := by
    intro z hSatA
    rcases hSatA with ⟨xStar, hxStar⟩
    rw [extractSplitInterpolantDAG_eval]
    rw [(split_sos_branch_x_invariance π xStar (zeroVec ny) z).1]
    rw [π.branchADAGSound xStar z]
    unfold evalSplitBranch
    have hSq := evalWeightedSquares_nonneg (evalSplitVar xStar z) π.squaresA π.squaresANonneg
    have hId := evalIdealPairs_zero_of_sat (evalSplitVar xStar z) axiomsA hxStar π.idealA π.idealAValid
    rw [hId, Int.add_zero]
    exact hSq
  have hBSound : ∀ z : Fin nz → Int, SatSplitSystem axiomsB z →
      evalLetDAG (extractSplitInterpolantDAG π) z ≤ -π.refScale := by
    intro z hSatB
    rcases hSatB with ⟨yStar, hyStar⟩
    rw [extractSplitInterpolantDAG_eval]
    have hRef := π.refutationEq (zeroVec nx) yStar z
    rw [π.branchBDAGSound yStar z] at hRef
    unfold evalSplitBranch at hRef
    have hSqB := evalWeightedSquares_nonneg (evalSplitVar yStar z) π.squaresB π.squaresBNonneg
    have hIdB := evalIdealPairs_zero_of_sat (evalSplitVar yStar z) axiomsB hyStar π.idealB π.idealBValid
    rw [hIdB] at hRef
    omega
  refine ⟨hSize, ?_, ?_, ?_⟩
  · intro z hA
    have hGe := hASound z hA
    exact ⟨hGe, (isNonnegInt_iff_nonneg _).mpr hGe⟩
  · intro z hB
    have hLe := hBSound z hB
    have hPos := π.refScalePos
    have hNeg : evalLetDAG (extractSplitInterpolantDAG π) z < 0 := by omega
    exact ⟨hLe, isNonnegInt_false_of_neg hNeg⟩
  · intro z hBoth
    rcases hBoth with ⟨hA, hB⟩
    have hGe := hASound z hA
    have hLe := hBSound z hB
    have hPos := π.refScalePos
    omega

private theorem listGetBoolPair_append_step :
    ∀ (env1 env2 : List Int) (v1 v2 : Int) (flags : List (Bool × Bool)) (fl : Bool × Bool),
      env1.length = flags.length →
      env2.length = flags.length →
      (∀ k, ((listGetBoolPair flags k).1 = true → listGetInt env1 k ≤ listGetInt env2 k) ∧
            ((listGetBoolPair flags k).2 = true → 0 ≤ listGetInt env1 k ∧ 0 ≤ listGetInt env2 k)) →
      (fl.1 = true → v1 ≤ v2) →
      (fl.2 = true → 0 ≤ v1 ∧ 0 ≤ v2) →
      ∀ k, ((listGetBoolPair (flags ++ [fl]) k).1 = true → listGetInt (env1 ++ [v1]) k ≤ listGetInt (env2 ++ [v2]) k) ∧
           ((listGetBoolPair (flags ++ [fl]) k).2 = true → 0 ≤ listGetInt (env1 ++ [v1]) k ∧ 0 ≤ listGetInt (env2 ++ [v2]) k)
  | [], [], v1, v2, [], fl, _, _, _, hM, hN, k => by
    cases k with
    | zero => exact ⟨hM, hN⟩
    | succ _ =>
      refine ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | _ :: _, _, _, _, [], _, h1, _, _, _, _, _ => Nat.noConfusion h1
  | [], _ :: _, _, _, [], _, _, h2, _, _, _, _ => Nat.noConfusion h2
  | [], _, _, _, _ :: _, _, h1, _, _, _, _, _ => Nat.noConfusion h1
  | _ :: _, [], _, _, _ :: _, _, _, h2, _, _, _, _ => Nat.noConfusion h2
  | x1 :: xs1, x2 :: xs2, v1, v2, f :: fs, fl, h1, h2, hPrev, hM, hN, k => by
    cases k with
    | zero => exact hPrev 0
    | succ k' =>
      exact listGetBoolPair_append_step xs1 xs2 v1 v2 fs fl
        (Nat.succ.inj h1) (Nat.succ.inj h2) (fun j => hPrev (j + 1)) hM hN k'

private theorem inferMonoGateFlag_sound {nz : Nat}
    (z z' : Fin nz → Int) (hz : PointwiseNonneg z) (hLe : PointwiseLe z z')
    (op : GateOp (Fin nz)) (env1 env2 : List Int) (flags : List (Bool × Bool))
    (hInv : ∀ k, ((listGetBoolPair flags k).1 = true → listGetInt env1 k ≤ listGetInt env2 k) ∧
                 ((listGetBoolPair flags k).2 = true → 0 ≤ listGetInt env1 k ∧ 0 ≤ listGetInt env2 k)) :
    ((inferMonoGateFlag op flags).1 = true → evalGateOp z op env1 ≤ evalGateOp z' op env2) ∧
    ((inferMonoGateFlag op flags).2 = true → 0 ≤ evalGateOp z op env1 ∧ 0 ≤ evalGateOp z' op env2) := by
  cases op with
  | const c =>
    refine ⟨fun _ => Int.le_refl c, ?_⟩
    intro hN
    have hc := (isNonnegInt_iff_nonneg c).mp hN
    exact ⟨hc, hc⟩
  | input k =>
    have hzk : 0 ≤ z k := hz k
    have hlek : z k ≤ z' k := hLe k
    have hzk' : 0 ≤ z' k := Int.le_trans hzk hlek
    exact ⟨fun _ => hlek, fun _ => ⟨hzk, hzk'⟩⟩
  | neg _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | add l r =>
    dsimp [inferMonoGateFlag, evalGateOp]
    refine ⟨?_, ?_⟩
    · intro hM
      rcases bool_and_true hM with ⟨hml, hmr⟩
      have hl := (hInv l).1 hml
      have hr := (hInv r).1 hmr
      omega
    · intro hN
      rcases bool_and_true hN with ⟨hnl, hnr⟩
      rcases (hInv l).2 hnl with ⟨hl1, hl2⟩
      rcases (hInv r).2 hnr with ⟨hr1, hr2⟩
      refine ⟨?_, ?_⟩
      · omega
      · omega
  | mul l r =>
    dsimp [inferMonoGateFlag, evalGateOp]
    refine ⟨?_, ?_⟩
    · intro hM
      rcases bool_and_true hM with ⟨h123, hnr⟩
      rcases bool_and_true h123 with ⟨h12, hmr⟩
      rcases bool_and_true h12 with ⟨hml, hnl⟩
      have hlLe := (hInv l).1 hml
      have hrLe := (hInv r).1 hmr
      rcases (hInv l).2 hnl with ⟨_, hl2nn⟩
      rcases (hInv r).2 hnr with ⟨hr1nn, _⟩
      exact Int.mul_le_mul hlLe hrLe hr1nn hl2nn
    · intro hN
      rcases bool_and_true hN with ⟨hnl, hnr⟩
      rcases (hInv l).2 hnl with ⟨hl1, hl2⟩
      rcases (hInv r).2 hnr with ⟨hr1, hr2⟩
      exact ⟨Int.mul_nonneg hl1 hr1, Int.mul_nonneg hl2 hr2⟩
  | sq s =>
    dsimp [inferMonoGateFlag, evalGateOp]
    refine ⟨?_, ?_⟩
    · intro hM
      rcases bool_and_true hM with ⟨hms, hns⟩
      have hsLe := (hInv s).1 hms
      rcases (hInv s).2 hns with ⟨hs1nn, hs2nn⟩
      exact Int.mul_le_mul hsLe hsLe hs1nn hs2nn
    · intro _
      exact ⟨int_mul_self_nonneg _, int_mul_self_nonneg _⟩

private theorem inferMonoFlags_sound {nz : Nat}
    (z z' : Fin nz → Int) (hz : PointwiseNonneg z) (hLe : PointwiseLe z z') :
    ∀ (gs : List (GateOp (Fin nz))) (env1 env2 : List Int) (flags : List (Bool × Bool)),
      env1.length = flags.length →
      env2.length = flags.length →
      (∀ k, ((listGetBoolPair flags k).1 = true → listGetInt env1 k ≤ listGetInt env2 k) ∧
            ((listGetBoolPair flags k).2 = true → 0 ≤ listGetInt env1 k ∧ 0 ≤ listGetInt env2 k)) →
      ∀ k, ((listGetBoolPair (inferMonoFlags gs flags) k).1 = true →
              listGetInt (evalGates z gs env1) k ≤ listGetInt (evalGates z' gs env2) k) ∧
           ((listGetBoolPair (inferMonoFlags gs flags) k).2 = true →
              0 ≤ listGetInt (evalGates z gs env1) k ∧ 0 ≤ listGetInt (evalGates z' gs env2) k)
  | [], _, _, _, _, _, hInv, k => hInv k
  | op :: rest, env1, env2, flags, h1, h2, hInv, k => by
    unfold inferMonoFlags evalGates
    rcases inferMonoGateFlag_sound z z' hz hLe op env1 env2 flags hInv with ⟨hM, hN⟩
    let v1 := evalGateOp z op env1
    let v2 := evalGateOp z' op env2
    let fl := inferMonoGateFlag op flags
    have h1' : (env1 ++ [v1]).length = (flags ++ [fl]).length := by
      rw [List.length_append, List.length_append, h1]
      rfl
    have h2' : (env2 ++ [v2]).length = (flags ++ [fl]).length := by
      rw [List.length_append, List.length_append, h2]
      rfl
    exact inferMonoFlags_sound z z' hz hLe rest (env1 ++ [v1]) (env2 ++ [v2]) (flags ++ [fl])
      h1' h2' (listGetBoolPair_append_step env1 env2 v1 v2 flags fl h1 h2 hInv hM hN) k

theorem monotone_z_split_sos_interpolant_monotone {nz : Nat}
    (D : LetDAG (Fin nz)) (hMono : validMonotoneDAG D = true) :
    (∀ z z' : Fin nz → Int,
      PointwiseNonneg z → PointwiseLe z z' → evalLetDAG D z ≤ evalLetDAG D z') ∧
    MonotoneOnCube D := by
  have hOrth : ∀ z z' : Fin nz → Int,
      PointwiseNonneg z → PointwiseLe z z' → evalLetDAG D z ≤ evalLetDAG D z' := by
    intro z z' hz hLe
    unfold evalLetDAG
    unfold validMonotoneDAG at hMono
    have hBase : ∀ k : Nat,
        ((listGetBoolPair [] k).1 = true → listGetInt [] k ≤ listGetInt [] k) ∧
        ((listGetBoolPair [] k).2 = true → 0 ≤ listGetInt [] k ∧ 0 ≤ listGetInt [] k) := by
      intro k
      exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
    exact (inferMonoFlags_sound z z' hz hLe D.gates [] [] [] rfl rfl hBase D.outIdx).1 hMono
  refine ⟨hOrth, ?_⟩
  intro b b' hBLe hSepTrue
  have hNN : PointwiseNonneg (boolVecToInt b) := by
    intro k
    unfold boolVecToInt boolToInt
    cases b k <;> decide
  have hPLe : PointwiseLe (boolVecToInt b) (boolVecToInt b') := by
    intro k
    unfold boolVecToInt boolToInt
    cases hbk : b k with
    | false =>
      cases b' k <;> decide
    | true =>
      rw [hBLe k hbk]
      exact Int.le_refl 1
  have hValLe := hOrth (boolVecToInt b) (boolVecToInt b') hNN hPLe
  have h0Le := (isNonnegInt_iff_nonneg _).mp hSepTrue
  exact (isNonnegInt_iff_nonneg _).mpr (Int.le_trans h0Le hValLe)

theorem monotone_lower_bound_implies_split_sos_dag_lower_bound {nx ny nz : Nat}
    {axiomsA : List (LetDAG (SplitVar nx nz))}
    {axiomsB : List (LetDAG (SplitVar ny nz))}
    (π : SplitSoSRefutation nx ny nz axiomsA axiomsB)
    (hMono : validMonotoneDAG (extractSplitInterpolantDAG π) = true)
    (L_mono : Nat)
    (hLB : ∀ C : LetDAG (Fin nz),
      MonotoneOnCube C →
      SeparatesOnCube C
        (fun b => SatSplitSystem axiomsA (boolVecToInt b))
        (fun b => SatSplitSystem axiomsB (boolVecToInt b)) →
      L_mono ≤ dagOps C) :
    L_mono ≤ dagOps (extractSplitInterpolantDAG π) ∧
    L_mono ≤ splitDAGOps π := by
  rcases split_sos_feasible_real_interpolant_sound_and_b5_size_bounded π with
    ⟨hSize, hSatA, hSatB, _⟩
  have hCubeMono := (monotone_z_split_sos_interpolant_monotone _ hMono).2
  have hSep : SeparatesOnCube (extractSplitInterpolantDAG π)
      (fun b => SatSplitSystem axiomsA (boolVecToInt b))
      (fun b => SatSplitSystem axiomsB (boolVecToInt b)) :=
    ⟨fun b hb => (hSatA (boolVecToInt b) hb).2,
     fun b hb => (hSatB (boolVecToInt b) hb).2⟩
  have h1 := hLB (extractSplitInterpolantDAG π) hCubeMono hSep
  exact ⟨h1, Nat.le_trans h1 hSize⟩

private theorem listGetTree_eval_append {V : Type} (inp : V → Int) :
    ∀ (trees : List (ArithTree V)) (t : ArithTree V) (env : List Int) (v : Int),
      trees.length = env.length →
      (∀ k, evalArithTree inp (listGetTree trees k) = listGetInt env k) →
      evalArithTree inp t = v →
      ∀ k, evalArithTree inp (listGetTree (trees ++ [t]) k) = listGetInt (env ++ [v]) k
  | [], t, [], v, _, _, htv, k => by
    cases k with
    | zero => exact htv
    | succ _ => rfl
  | _ :: _, _, [], _, hLen, _, _, _ => Nat.noConfusion hLen
  | [], _, _ :: _, _, hLen, _, _, _ => Nat.noConfusion hLen
  | t0 :: ts, t, x0 :: xs, v, hLen, hPrev, htv, k => by
    cases k with
    | zero => exact hPrev 0
    | succ k' =>
      exact listGetTree_eval_append inp ts t xs v (Nat.succ.inj hLen)
        (fun j => hPrev (j + 1)) htv k'

private theorem unfoldGatesToTrees_eval {V : Type} (inp : V → Int) :
    ∀ (gs : List (GateOp V)) (trees : List (ArithTree V)) (env : List Int),
      trees.length = env.length →
      (∀ k, evalArithTree inp (listGetTree trees k) = listGetInt env k) →
      ∀ k, evalArithTree inp (listGetTree (unfoldGatesToTrees gs trees) k) =
        listGetInt (evalGates inp gs env) k
  | [], _, _, _, hPrev, k => hPrev k
  | op :: rest, trees, env, hLen, hPrev, k => by
    unfold unfoldGatesToTrees evalGates
    let t := unfoldGateToTree op trees
    let v := evalGateOp inp op env
    have htv : evalArithTree inp t = v := by
      cases op with
      | const c => rfl
      | input x => rfl
      | neg s =>
        dsimp [t, v, unfoldGateToTree, evalGateOp, evalArithTree]
        rw [hPrev s]
      | add l r =>
        dsimp [t, v, unfoldGateToTree, evalGateOp, evalArithTree]
        rw [hPrev l, hPrev r]
      | mul l r =>
        dsimp [t, v, unfoldGateToTree, evalGateOp, evalArithTree]
        rw [hPrev l, hPrev r]
      | sq s =>
        dsimp [t, v, unfoldGateToTree, evalGateOp, evalArithTree]
        rw [hPrev s]
    have hLen' : (trees ++ [t]).length = (env ++ [v]).length := by
      rw [List.length_append, List.length_append, hLen]
      rfl
    exact unfoldGatesToTrees_eval inp rest (trees ++ [t]) (env ++ [v]) hLen'
      (listGetTree_eval_append inp trees t env v hLen hPrev htv) k

private theorem buildSquareChainGates_length :
    ∀ (m idx : Nat), (buildSquareChainGates m idx).length = m
  | 0, _ => rfl
  | m + 1, idx => congrArg (· + 1) (buildSquareChainGates_length m (idx + 1))

private theorem buildSquareChainGates_wf :
    ∀ (m idx : Nat), wellFormedGates (buildSquareChainGates m idx) (idx + 1) = true
  | 0, _ => rfl
  | m + 1, idx => by
    unfold buildSquareChainGates wellFormedGates
    dsimp
    rw [nat_le_ble (Nat.le_refl (idx + 1)), buildSquareChainGates_wf m (idx + 1)]
    rfl

private theorem listGetTree_last :
    ∀ {V : Type} (trees : List (ArithTree V)) (t : ArithTree V),
      listGetTree (trees ++ [t]) trees.length = t
  | _, [], t => rfl
  | _, _ :: rest, t => listGetTree_last rest t

private theorem squareChain_unfold_ops_clean :
    ∀ (m idx : Nat) (trees : List (ArithTree (Fin 1))),
      trees.length = idx + 1 →
      arithTreeOps (listGetTree trees idx) + 1 = 2 ^ idx →
      arithTreeOps (listGetTree (unfoldGatesToTrees (buildSquareChainGates m idx) trees) (idx + m)) + 1 =
        2 ^ (idx + m)
  | 0, idx, trees, _, hOps => by
    rw [Nat.add_zero]
    exact hOps
  | m + 1, idx, trees, hLen, hOps => by
    unfold buildSquareChainGates unfoldGatesToTrees
    let tPrev := listGetTree trees idx
    let tNew : ArithTree (Fin 1) := .mul tPrev tPrev
    have hLen' : (trees ++ [tNew]).length = (idx + 1) + 1 := by
      rw [List.length_append, hLen]
      rfl
    have hGetNew : listGetTree (trees ++ [tNew]) (idx + 1) = tNew := by
      rw [← hLen]
      exact listGetTree_last trees tNew
    have hOpsNew : arithTreeOps (listGetTree (trees ++ [tNew]) (idx + 1)) + 1 = 2 ^ (idx + 1) := by
      rw [hGetNew]
      change (1 + arithTreeOps tPrev + arithTreeOps tPrev) + 1 = 2 ^ (idx + 1)
      have hTwo : (1 + arithTreeOps tPrev + arithTreeOps tPrev) + 1 =
          (arithTreeOps tPrev + 1) * 2 := by omega
      rw [hTwo, hOps, Nat.pow_succ]
    have hStep := squareChain_unfold_ops_clean m (idx + 1) (trees ++ [tNew]) hLen' hOpsNew
    have hIdxEq : (idx + 1) + m = idx + (m + 1) := by omega
    rw [hIdxEq] at hStep
    exact hStep

theorem b5_let_dag_sharing_preserves_semantics_and_compresses_tree_ops :
    (∀ {V : Type} (D : LetDAG V) (inp : V → Int),
      evalArithTree inp (unfoldDAGToTree D) = evalLetDAG D inp) ∧
    (∀ k : Nat,
      wellFormedDAG (sharedSquareChain k) = true ∧
      dagOps (sharedSquareChain k) = k + 1 ∧
      arithTreeOps (unfoldDAGToTree (sharedSquareChain k)) + 1 = 2 ^ k) := by
  refine ⟨?_, ?_⟩
  · intro V D inp
    unfold unfoldDAGToTree evalLetDAG
    exact unfoldGatesToTrees_eval inp D.gates [] [] rfl (fun _ => rfl) D.outIdx
  · intro k
    have hDagOps : dagOps (sharedSquareChain k) = k + 1 := by
      unfold dagOps sharedSquareChain
      dsimp
      rw [buildSquareChainGates_length]
    have hWF : wellFormedDAG (sharedSquareChain k) = true := by
      unfold wellFormedDAG sharedSquareChain
      dsimp [wellFormedGates]
      rw [buildSquareChainGates_wf k 0, buildSquareChainGates_length k 0,
          nat_le_ble (Nat.le_refl (k + 1))]
      rfl
    have hTree : arithTreeOps (unfoldDAGToTree (sharedSquareChain k)) + 1 = 2 ^ k := by
      unfold unfoldDAGToTree sharedSquareChain
      dsimp [unfoldGatesToTrees, unfoldGateToTree]
      have h0 := squareChain_unfold_ops_clean k 0 [.input ⟨0, Nat.zero_lt_succ 0⟩] rfl rfl
      rw [Nat.zero_add] at h0
      exact h0
    exact ⟨hWF, hDagOps, hTree⟩

-- Concrete Clique-Cover vs. Coloring-Exclusion Split-SoS Witness (Theorem 6)

private def x0PrivDAG : LetDAG (SplitVar 1 2) :=
  { gates := [.input (.priv f1_0)], outIdx := 0 }

private def constOneADAG : LetDAG (SplitVar 1 2) :=
  { gates := [.const 1], outIdx := 0 }

private def concreteBranchADAG : LetDAG (SplitVar 1 2) where
  gates :=
    [ .input (.shared f2_0)   -- 0: z_0
    , .input (.shared f2_1)   -- 1: z_1
    , .add 0 1                -- 2: z_0 + z_1
    , .const (-1)             -- 3: -1
    , .add 2 3                -- 4: z_0 + z_1 - 1
    , .input (.priv f1_0)     -- 5: x_0
    , .sq 5                   -- 6: x_0^2
    , .neg 6                  -- 7: -x_0^2
    , .add 4 7                -- 8: z_0 + z_1 - 1 - x_0^2
    , .add 6 8                -- 9: x_0^2 + (z_0 + z_1 - 1 - x_0^2)
    ]
  outIdx := 9

private def z0SharedBDAG : LetDAG (SplitVar 2 2) :=
  { gates := [.input (.shared f2_0)], outIdx := 0 }

private def z1SharedBDAG : LetDAG (SplitVar 2 2) :=
  { gates := [.input (.shared f2_1)], outIdx := 0 }

private def constNegOneBDAG : LetDAG (SplitVar 2 2) :=
  { gates := [.const (-1)], outIdx := 0 }

private def concreteBranchBDAG : LetDAG (SplitVar 2 2) where
  gates :=
    [ .input (.shared f2_0)   -- 0: z_0
    , .input (.shared f2_1)   -- 1: z_1
    , .input (.priv f2_0)     -- 2: y_0
    , .input (.priv f2_1)     -- 3: y_1
    , .const (-1)             -- 4: -1
    , .add 2 4                -- 5: y_0 - 1
    , .mul 0 5                -- 6: z_0 * (y_0 - 1)
    , .mul 2 0                -- 7: y_0 * z_0
    , .mul 4 7                -- 8: (-1) * (y_0 * z_0)
    , .add 6 8                -- 9: z_0*(y_0-1) - y_0*z_0
    , .add 3 4                -- 10: y_1 - 1
    , .mul 1 10               -- 11: z_1 * (y_1 - 1)
    , .mul 3 1                -- 12: y_1 * z_1
    , .mul 4 12               -- 13: (-1) * (y_1 * z_1)
    , .add 11 13              -- 14: z_1*(y_1-1) - y_1*z_1
    , .add 9 14               -- 15: sum
    ]
  outIdx := 15

private def concreteCliqueColoringRefutation :
    SplitSoSRefutation 1 2 2 cliqueCoverAxiomsA coloringExclAxiomsB where
  refScale := 1
  refScalePos := by decide
  squaresA := [(1, x0PrivDAG)]
  squaresANonneg := by
    intro wp hIn
    cases hIn with
    | inl hEq =>
      subst hEq
      decide
    | inr hNil => exact False.elim hNil
  idealA := [(constOneADAG, cliqueCoverAxiomA0)]
  idealAValid := by
    intro mf hIn
    cases hIn with
    | inl hEq =>
      subst hEq
      exact Or.inl rfl
    | inr hNil => exact False.elim hNil
  branchADAG := concreteBranchADAG
  branchADAGSound := by
    intro x z
    dsimp [concreteBranchADAG, evalLetDAG, evalGates, evalGateOp, listGetInt,
           evalSplitBranch, evalWeightedSquares, evalIdealPairs,
           x0PrivDAG, constOneADAG, cliqueCoverAxiomA0, evalSplitVar]
    omega
  squaresB := []
  squaresBNonneg := fun _ h => False.elim h
  idealB :=
    [ (z0SharedBDAG, coloringExclAxiomB0)
    , (constNegOneBDAG, coloringExclAxiomB1)
    , (z1SharedBDAG, coloringExclAxiomB2)
    , (constNegOneBDAG, coloringExclAxiomB3)
    ]
  idealBValid := by
    intro ng hIn
    cases hIn with
    | inl h0 => subst h0; exact Or.inl rfl
    | inr h123 =>
      cases h123 with
      | inl h1 => subst h1; exact Or.inr (Or.inl rfl)
      | inr h23 =>
        cases h23 with
        | inl h2 => subst h2; exact Or.inr (Or.inr (Or.inl rfl))
        | inr h34 =>
          cases h34 with
          | inl h3 => subst h3; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          | inr hNil => exact False.elim hNil
  branchBDAG := concreteBranchBDAG
  branchBDAGSound := by
    intro y z
    dsimp [concreteBranchBDAG, evalLetDAG, evalGates, evalGateOp, listGetInt,
           evalSplitBranch, evalWeightedSquares, evalIdealPairs,
           z0SharedBDAG, z1SharedBDAG, constNegOneBDAG,
           coloringExclAxiomB0, coloringExclAxiomB1, coloringExclAxiomB2, coloringExclAxiomB3,
           evalSplitVar]
    omega
  refutationEq := by
    intro x y z
    dsimp [concreteBranchADAG, concreteBranchBDAG, evalLetDAG, evalGates, evalGateOp,
           listGetInt, evalSplitVar]
    have hCancel0 : z f2_0 * (y f2_0 + -1) + -1 * (y f2_0 * z f2_0) = -(z f2_0) := by
      have h1 : z f2_0 * (y f2_0 + -1) = z f2_0 * y f2_0 + z f2_0 * (-1) := Int.mul_add _ _ _
      have h2 : y f2_0 * z f2_0 = z f2_0 * y f2_0 := Int.mul_comm _ _
      rw [h1, h2]
      omega
    have hCancel1 : z f2_1 * (y f2_1 + -1) + -1 * (y f2_1 * z f2_1) = -(z f2_1) := by
      have h1 : z f2_1 * (y f2_1 + -1) = z f2_1 * y f2_1 + z f2_1 * (-1) := Int.mul_add _ _ _
      have h2 : y f2_1 * z f2_1 = z f2_1 * y f2_1 := Int.mul_comm _ _
      rw [h1, h2]
      omega
    rw [hCancel0, hCancel1]
    omega

theorem concrete_split_sos_clique_coloring_disjointness_witness :
    ∃ π : SplitSoSRefutation 1 2 2 cliqueCoverAxiomsA coloringExclAxiomsB,
      validMonotoneDAG (extractSplitInterpolantDAG π) = true ∧
      dagOps (extractSplitInterpolantDAG π) < splitDAGOps π ∧
      SatSplitSystem coloringExclAxiomsB (boolVecToInt (fun _ => false)) ∧
      SatSplitSystem cliqueCoverAxiomsA (boolVecToInt (fun i => Nat.beq i.1 0)) ∧
      SatSplitSystem cliqueCoverAxiomsA (boolVecToInt (fun _ => true)) := by
  refine ⟨concreteCliqueColoringRefutation, rfl, by decide, ?_, ?_, ?_⟩
  · refine ⟨fun _ => 1, ?_⟩
    intro F hIn
    cases hIn with
    | inl h0 => subst h0; rfl
    | inr hRest1 =>
      cases hRest1 with
      | inl h1 => subst h1; rfl
      | inr hRest2 =>
        cases hRest2 with
        | inl h2 => subst h2; rfl
        | inr hRest3 =>
          cases hRest3 with
          | inl h3 => subst h3; rfl
          | inr hNil => exact False.elim hNil
  · refine ⟨fun _ => 0, ?_⟩
    intro F hIn
    cases hIn with
    | inl h0 => subst h0; rfl
    | inr hNil => exact False.elim hNil
  · refine ⟨fun _ => 1, ?_⟩
    intro F hIn
    cases hIn with
    | inl h0 => subst h0; rfl
    | inr hNil => exact False.elim hNil

theorem k24b_coupled_xy_square_breaks_direct_split_evaluator {nx ny nz : Nat} :
    (∀ (F : (Fin (nx + 1) → Int) → (Fin nz → Int) → Int)
       (G : (Fin (ny + 1) → Int) → (Fin nz → Int) → Int)
       (xBase : Fin (nx + 1) → Int) (yBase : Fin (ny + 1) → Int) (z : Fin nz → Int),
       mixedSecondDiff0 (fun x y z' => F x z' + G y z') xBase yBase z = 0) ∧
    (∀ (xBase : Fin (nx + 1) → Int) (yBase : Fin (ny + 1) → Int) (z : Fin nz → Int),
       mixedSecondDiff0 coupledSquareXY xBase yBase z = -2) ∧
    (¬ ∃ (F : (Fin (nx + 1) → Int) → (Fin nz → Int) → Int)
         (G : (Fin (ny + 1) → Int) → (Fin nz → Int) → Int),
         ∀ x y z, coupledSquareXY x y z = F x z + G y z) := by
  have hSplitZero :
      ∀ (F : (Fin (nx + 1) → Int) → (Fin nz → Int) → Int)
        (G : (Fin (ny + 1) → Int) → (Fin nz → Int) → Int)
        (xBase : Fin (nx + 1) → Int) (yBase : Fin (ny + 1) → Int) (z : Fin nz → Int),
        mixedSecondDiff0 (fun x y z' => F x z' + G y z') xBase yBase z = 0 := by
    intro F G xBase yBase z
    unfold mixedSecondDiff0
    dsimp
    omega
  have hCoupledNeg2 :
      ∀ (xBase : Fin (nx + 1) → Int) (yBase : Fin (ny + 1) → Int) (z : Fin nz → Int),
        mixedSecondDiff0 coupledSquareXY xBase yBase z = -2 := by
    intro xBase yBase z
    rfl
  refine ⟨hSplitZero, hCoupledNeg2, ?_⟩
  intro hEx
  rcases hEx with ⟨F, G, hEq⟩
  have hFun : (coupledSquareXY (nx := nx) (ny := ny) (nz := nz)) =
      (fun x y z' => F x z' + G y z') := by
    funext x y z'
    exact hEq x y z'
  have h1 := hCoupledNeg2 (zeroVec (nx + 1)) (zeroVec (ny + 1)) (zeroVec nz)
  rw [hFun] at h1
  rw [hSplitZero F G (zeroVec (nx + 1)) (zeroVec (ny + 1)) (zeroVec nz)] at h1
  omega

-- ----------------------------------------------------------------------------
-- Pillar B Proofs (Theorems 8–15)
-- ----------------------------------------------------------------------------

-- Theorem 8: Universal 1-Line `F_2` Linear Parity Refutation

private def boolToNat : Bool → Nat
  | false => 0
  | true => 1

private theorem isOddNat_add : ∀ (a b : Nat), isOddNat (a + b) = boolXor (isOddNat a) (isOddNat b)
  | 0, b => by
    rw [Nat.zero_add]
    cases isOddNat b <;> rfl
  | 1, 0 => rfl
  | 1, 1 => rfl
  | 1, b + 2 => by
    have hEq : 1 + (b + 2) = (1 + b) + 2 := by omega
    rw [hEq]
    change isOddNat (1 + b) = boolXor true (isOddNat b)
    rw [isOddNat_add 1 b]
    rfl
  | a + 2, b => by
    have hEq : (a + 2) + b = (a + b) + 2 := by omega
    rw [hEq]
    change isOddNat (a + b) = boolXor (isOddNat a) (isOddNat b)
    exact isOddNat_add a b

private theorem finListEq_eq {v : Nat} :
    ∀ {as bs : List (Fin v)}, finListEq as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: as, b :: bs, h => by
    unfold finListEq at h
    rcases bool_and_true h with ⟨hab, hrest⟩
    have haEq : a = b := Fin.ext (nat_beq_eq hab)
    rw [haEq, finListEq_eq hrest]

private theorem parityEqBeq_eq {v : Nat} {e1 e2 : ParityEq v}
    (h : parityEqBeq e1 e2 = true) : e1 = e2 := by
  unfold parityEqBeq at h
  rcases bool_and_true h with ⟨hv, hr⟩
  cases e1 with
  | mk v1 r1 =>
    cases e2 with
    | mk v2 r2 =>
      dsimp at hv hr
      have hvEq := finListEq_eq hv
      have hrEq : r1 = r2 := by
        cases r1 <;> cases r2 <;> first | rfl | exact Bool.noConfusion hr
      rw [hvEq, hrEq]

private def countVarInList {v : Nat} (i : Fin v) (vs : List (Fin v)) : Nat :=
  sumNatList (listMap (fun j => match Nat.beq j.1 i.1 with | true => 1 | false => 0) vs)

private theorem sum_indicator_over_allFin {v : Nat} (x : Fin v → Bool) (j : Fin v) :
    sumNatList (listMap (fun i =>
      boolToNat (x i) * (match Nat.beq j.1 i.1 with | true => 1 | false => 0)) (allFin v)) =
      boolToNat (x j) := by
  have hGen : ∀ (xs : List (Fin v)),
      (∀ a, InList a xs → ∀ b, InList b xs → a = b → True) →
      sumNatList (listMap (fun i =>
        boolToNat (x i) * (match Nat.beq j.1 i.1 with | true => 1 | false => 0)) xs) =
        boolToNat (x j) * sumNatList (listMap (fun i =>
          match Nat.beq j.1 i.1 with | true => 1 | false => 0) xs) := by
    intro xs _
    induction xs with
    | nil => rfl
    | cons i rest ih =>
      dsimp [listMap, sumNatList]
      rw [ih (fun _ _ _ _ _ => trivial), Nat.mul_add]
      cases hEq : Nat.beq j.1 i.1 with
      | false => rfl
      | true =>
        have hji : j = i := Fin.ext (nat_beq_eq hEq)
        rw [hji]
  rw [hGen (allFin v) (fun _ _ _ _ _ => trivial)]
  have hCountOne : ∀ (N : Nat) (u : Fin N),
      sumNatList (listMap (fun i : Fin N =>
        match Nat.beq u.1 i.1 with | true => 1 | false => 0) (allFin N)) = 1 := by
    intro N
    induction N with
    | zero => intro u; exact Fin.elim0 u
    | succ N ih =>
      intro u
      unfold allFin
      dsimp [listMap, sumNatList]
      have hMapShift : ∀ (ys : List (Fin N)) (val : Nat),
          listMap (fun i : Fin (N + 1) =>
            match Nat.beq (val + 1) i.1 with | true => 1 | false => 0)
            (listMap (fun w : Fin N => (⟨w.1 + 1, Nat.succ_lt_succ w.2⟩ : Fin (N + 1))) ys) =
          listMap (fun w : Fin N =>
            match Nat.beq val w.1 with | true => 1 | false => 0) ys := by
        intro ys val
        induction ys with
        | nil => rfl
        | cons w restY ihY =>
          dsimp [listMap]
          have hBeqSucc : Nat.beq (val + 1) (w.1 + 1) = Nat.beq val w.1 := by
            cases h1 : Nat.beq (val + 1) (w.1 + 1) with
            | true =>
              have heq := Nat.succ.inj (nat_beq_eq h1)
              subst heq
              rw [nat_beq_refl]
            | false =>
              cases h2 : Nat.beq val w.1 with
              | false => rfl
              | true =>
                have heq := nat_beq_eq h2
                subst heq
                rw [nat_beq_refl] at h1
                exact Bool.noConfusion h1
          rw [hBeqSucc, ihY]
      match u with
      | ⟨0, _⟩ =>
        have hZeroTail : ∀ (ys : List (Fin N)),
            sumNatList (listMap (fun i : Fin (N + 1) =>
              match Nat.beq 0 i.1 with | true => 1 | false => 0)
              (listMap (fun w : Fin N => (⟨w.1 + 1, Nat.succ_lt_succ w.2⟩ : Fin (N + 1))) ys)) = 0 := by
          intro ys
          induction ys with
          | nil => rfl
          | cons w restY ihY =>
            dsimp [listMap, sumNatList]
            have h0False : Nat.beq 0 (w.1 + 1) = false := rfl
            rw [h0False, Nat.zero_add]
            exact ihY
        rw [hZeroTail (allFin N)]
        rfl
      | ⟨k + 1, hk⟩ =>
        change 0 + sumNatList (listMap (fun i : Fin (N + 1) =>
          match Nat.beq (k + 1) i.1 with | true => 1 | false => 0)
          (listMap (fun w : Fin N => (⟨w.1 + 1, Nat.succ_lt_succ w.2⟩ : Fin (N + 1))) (allFin N))) = 1
        rw [Nat.zero_add, hMapShift (allFin N) k]
        exact ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  rw [hCountOne v j, Nat.mul_one]

private theorem sumNatList_map_add {α : Type} (f g : α → Nat) :
    ∀ (xs : List α),
      sumNatList (listMap (fun a => f a + g a) xs) =
        sumNatList (listMap f xs) + sumNatList (listMap g xs)
  | [] => rfl
  | a :: rest => by
    dsimp [listMap, sumNatList]
    rw [sumNatList_map_add f g rest]
    omega

private theorem evalParityLHS_eq_odd_sum {v : Nat} (x : Fin v → Bool) :
    ∀ (vs : List (Fin v)),
      evalParityLHS x vs =
        isOddNat (sumNatList (listMap (fun i => boolToNat (x i) * countVarInList i vs) (allFin v)))
  | [] => by
    have hZero : ∀ (ys : List (Fin v)),
        sumNatList (listMap (fun i => boolToNat (x i) * countVarInList i []) ys) = 0 := by
      intro ys
      induction ys with
      | nil => rfl
      | cons i rest ih =>
        dsimp [listMap, sumNatList, countVarInList]
        rw [Nat.zero_add]
        exact ih
    rw [hZero (allFin v)]
    rfl
  | j :: rest => by
    unfold evalParityLHS
    have hSplit :
        listMap (fun i => boolToNat (x i) * countVarInList i (j :: rest)) (allFin v) =
        listMap (fun i =>
          boolToNat (x i) * (match Nat.beq j.1 i.1 with | true => 1 | false => 0) +
          boolToNat (x i) * countVarInList i rest) (allFin v) := by
      have hFun :
          (fun i : Fin v => boolToNat (x i) * countVarInList i (j :: rest)) =
          (fun i : Fin v =>
            boolToNat (x i) * (match Nat.beq j.1 i.1 with | true => 1 | false => 0) +
            boolToNat (x i) * countVarInList i rest) := by
        funext i
        unfold countVarInList
        dsimp [listMap, sumNatList]
        rw [Nat.mul_add]
      rw [hFun]
    rw [hSplit, sumNatList_map_add, isOddNat_add, sum_indicator_over_allFin x j,
        ← evalParityLHS_eq_odd_sum x rest]
    cases x j <;> rfl

private theorem xorAllEquations_eq_odd_count {v : Nat} (x : Fin v → Bool)
    (sys : F2ParitySystem v) (hSat : satisfiesF2System sys x) :
    ∀ (w : List (ParityEq v)),
      (∀ eq, InList eq w → InList eq sys) →
      xorRhsList w =
        isOddNat (sumNatList (listMap (fun i => boolToNat (x i) * countFinInEqs i w) (allFin v)))
  | [], _ => by
    have hZero : ∀ (ys : List (Fin v)),
        sumNatList (listMap (fun i => boolToNat (x i) * countFinInEqs i []) ys) = 0 := by
      intro ys
      induction ys with
      | nil => rfl
      | cons i rest ih =>
        dsimp [listMap, sumNatList, countFinInEqs]
        rw [Nat.zero_add]
        exact ih
    rw [hZero (allFin v)]
    rfl
  | eq :: rest, hSub => by
    unfold xorRhsList
    have hEqSat : evalParityLHS x eq.vars = eq.rhsOdd := hSat eq (hSub eq (Or.inl rfl))
    rw [← hEqSat, evalParityLHS_eq_odd_sum x eq.vars,
        xorAllEquations_eq_odd_count x sys hSat rest (fun e he => hSub e (Or.inr he)),
        ← isOddNat_add, ← sumNatList_map_add]
    have hFun :
        (fun i : Fin v =>
          boolToNat (x i) * countVarInList i eq.vars +
          boolToNat (x i) * countFinInEqs i rest) =
        (fun i : Fin v => boolToNat (x i) * countFinInEqs i (eq :: rest)) := by
      funext i
      change boolToNat (x i) * countVarInList i eq.vars +
          boolToNat (x i) * countFinInEqs i rest =
        boolToNat (x i) * (countVarInList i eq.vars + countFinInEqs i rest)
      exact (Nat.mul_add (boolToNat (x i)) _ _).symm
    rw [hFun]

private theorem odd_sum_even_terms_false {v : Nat} (x : Fin v → Bool) (w : List (ParityEq v))
    (hEven : ∀ i : Fin v, isOddNat (countFinInEqs i w) = false) :
    ∀ (ys : List (Fin v)),
      isOddNat (sumNatList (listMap (fun i => boolToNat (x i) * countFinInEqs i w) ys)) = false
  | [] => rfl
  | i :: rest => by
    dsimp [listMap, sumNatList]
    rw [isOddNat_add, odd_sum_even_terms_false x w hEven rest]
    cases x i with
    | false =>
      change boolXor (isOddNat (0 * countFinInEqs i w)) false = false
      rw [Nat.zero_mul]
      rfl
    | true =>
      change boolXor (isOddNat (1 * countFinInEqs i w)) false = false
      rw [Nat.one_mul, hEven i]
      rfl

theorem f2_parity_sum_refutes_odd_charge_tseitin :
    (∀ {v : Nat} (sys : F2ParitySystem v) (w : List (ParityEq v)),
      validF2LinearRefutationBool sys w = true →
      ∀ x : Fin v → Bool, ¬ satisfiesF2System sys x) ∧
    validF2LinearRefutationBool xor4F2System xor4F2System = true ∧
    validF2LinearRefutationBool k4F2System k4F2System = true ∧
    validF2LinearRefutationBool k5F2System k5F2System = true := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro v sys w hValid x hSat
  unfold validF2LinearRefutationBool at hValid
  rcases bool_and_true hValid with ⟨h12, hOddRhs⟩
  rcases bool_and_true h12 with ⟨hMemAll, hEvenAll⟩
  have hSub : ∀ eq, InList eq w → InList eq sys := by
    intro eq hInW
    have hAny := listAll_elim hMemAll eq hInW
    rcases listAny_elim hAny with ⟨sEq, hsIn, hBeq⟩
    rw [parityEqBeq_eq hBeq]
    exact hsIn
  have hEven : ∀ i : Fin v, isOddNat (countFinInEqs i w) = false := by
    intro i
    have hNot := listAll_elim hEvenAll i (mem_allFin i)
    cases h : isOddNat (countFinInEqs i w) with
    | false => rfl
    | true =>
      rw [h] at hNot
      exact Bool.noConfusion hNot
  have hEq := xorAllEquations_eq_odd_count x sys hSat w hSub
  rw [hOddRhs, odd_sum_even_terms_false x w hEven (allFin v)] at hEq
  exact Bool.noConfusion hEq

-- ----------------------------------------------------------------------------
-- Theorem 9 & Theorem 10: `LDL^T`, `SoSRefutation` Soundness & `B5` Facial Reduction
-- ----------------------------------------------------------------------------

private theorem evalFunctional_append {v : Nat} (μ : Exps v → Int) :
    ∀ (P Q : SoSPoly v), evalFunctional μ (P ++ Q) = evalFunctional μ P + evalFunctional μ Q
  | [], _ => by
    dsimp [evalFunctional]
    rw [Int.zero_add]
  | (e, c) :: ts, Q => by
    dsimp [evalFunctional]
    rw [evalFunctional_append μ ts Q, Int.add_assoc]

private theorem evalFunctional_scale {v : Nat} (μ : Exps v → Int) (k : Int) :
    ∀ (P : SoSPoly v), evalFunctional μ (sosPolyScale k P) = k * evalFunctional μ P
  | [] => by
    dsimp [sosPolyScale, evalFunctional]
    rw [Int.mul_zero]
  | (e, c) :: ts => by
    dsimp [sosPolyScale, evalFunctional]
    rw [evalFunctional_scale μ k ts, Int.mul_add, Int.mul_assoc]

private theorem sumListInt_map_add {α : Type} (f g : α → Int) :
    ∀ (xs : List α),
      sumListInt (listMap (fun a => f a + g a) xs) =
        sumListInt (listMap f xs) + sumListInt (listMap g xs)
  | [] => rfl
  | a :: rest => by
    dsimp [listMap, sumListInt]
    rw [sumListInt_map_add f g rest]
    omega

private theorem sumListInt_map_scale {α : Type} (k : Int) (f : α → Int) :
    ∀ (xs : List α),
      sumListInt (listMap (fun a => k * f a) xs) = k * sumListInt (listMap f xs)
  | [] => by
    dsimp [listMap, sumListInt]
    rw [Int.mul_zero]
  | a :: rest => by
    dsimp [listMap, sumListInt]
    rw [sumListInt_map_scale k f rest, Int.mul_add]

private theorem sumListInt_nonneg :
    ∀ {xs : List Int}, (∀ x, InList x xs → 0 ≤ x) → 0 ≤ sumListInt xs
  | [], _ => Int.le_refl 0
  | x :: rest, h => by
    unfold sumListInt
    have hx := h x (Or.inl rfl)
    have hr := sumListInt_nonneg (fun y hy => h y (Or.inr hy))
    omega

private def UniqueList {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (∀ y, InList y xs → x ≠ y) ∧ UniqueList xs

private theorem expsEq_refl {v : Nat} (e : Exps v) : expsEq e e = true := by
  unfold expsEq
  have hAll : ∀ (xs : List (Fin v)), listAll (fun i => Nat.beq (e i) (e i)) xs = true := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i rest ih =>
      unfold listAll
      rw [nat_beq_refl, ih]
      rfl
  exact hAll (allFin v)

private theorem expsEq_eq {v : Nat} {e1 e2 : Exps v} (h : expsEq e1 e2 = true) : e1 = e2 := by
  unfold expsEq at h
  funext i
  exact nat_beq_eq (listAll_elim h i (mem_allFin i))

private def dedupExps {v : Nat} : List (Exps v) → List (Exps v)
  | [] => []
  | e :: rest =>
    let tail := dedupExps rest
    match listAny (fun m => expsEq e m) tail with
    | true => tail
    | false => e :: tail

private theorem dedupExps_mem {v : Nat} (x : Exps v) :
    ∀ (xs : List (Exps v)), InList x xs → InList x (dedupExps xs)
  | [], h => False.elim h
  | e :: rest, h => by
    unfold dedupExps
    dsimp
    cases hAny : listAny (fun m => expsEq e m) (dedupExps rest) with
    | true =>
      cases h with
      | inl hxe =>
        subst hxe
        rcases listAny_elim hAny with ⟨m, hmIn, hEq⟩
        rw [expsEq_eq hEq]
        exact hmIn
      | inr hr => exact dedupExps_mem x rest hr
    | false =>
      cases h with
      | inl hxe => exact Or.inl hxe
      | inr hr => exact Or.inr (dedupExps_mem x rest hr)

private theorem listAny_false_all {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, listAny p xs = false → ∀ y, InList y xs → p y = false
  | [], _, _, hIn => False.elim hIn
  | x :: rest, h, y, hIn => by
    unfold listAny at h
    cases hpx : p x with
    | true =>
      rw [hpx] at h
      exact Bool.noConfusion h
    | false =>
      rw [hpx] at h
      cases hIn with
      | inl hyx =>
        subst hyx
        exact hpx
      | inr hr => exact listAny_false_all h y hr

private theorem dedupExps_unique {v : Nat} : ∀ (xs : List (Exps v)), UniqueList (dedupExps xs)
  | [] => trivial
  | e :: rest => by
    unfold dedupExps
    dsimp
    cases hAny : listAny (fun m => expsEq e m) (dedupExps rest) with
    | true => exact dedupExps_unique rest
    | false =>
      refine ⟨?_, dedupExps_unique rest⟩
      intro y hy heq
      have hFalse := listAny_false_all hAny y hy
      rw [← heq, expsEq_refl] at hFalse
      exact Bool.noConfusion hFalse

private theorem single_term_support_sum {v : Nat} (μ : Exps v → Int) (e : Exps v) (c : Int) :
    ∀ (S : List (Exps v)),
      UniqueList S →
      InList e S →
      sumListInt (listMap (fun m => (match expsEq e m with | true => c | false => 0) * μ m) S) =
        c * μ e
  | [], _, hIn => False.elim hIn
  | m :: rest, hU, hIn => by
    rcases hU with ⟨hHead, hTail⟩
    dsimp [listMap, sumListInt]
    cases hIn with
    | inl hem =>
      subst hem
      rw [expsEq_refl]
      have hZeroRest : ∀ (ys : List (Exps v)),
          (∀ y, InList y ys → e ≠ y) →
          sumListInt (listMap (fun y => (match expsEq e y with | true => c | false => 0) * μ y) ys) = 0 := by
        intro ys hNe
        induction ys with
        | nil => rfl
        | cons y rs ih =>
          dsimp [listMap, sumListInt]
          cases hEq : expsEq e y with
          | true => exact False.elim (hNe y (Or.inl rfl) (expsEq_eq hEq))
          | false =>
            rw [Int.zero_mul, Int.zero_add]
            exact ih (fun w hw => hNe w (Or.inr hw))
      rw [hZeroRest rest hHead, Int.add_zero]
    | inr hInRest =>
      cases hEq : expsEq e m with
      | true =>
        have hem := expsEq_eq hEq
        exact False.elim (hHead e hInRest hem.symm)
      | false =>
        rw [Int.zero_mul, Int.zero_add]
        exact single_term_support_sum μ e c rest hTail hInRest

private theorem evalFunctional_eq_support_sum {v : Nat} (μ : Exps v → Int)
    (S : List (Exps v)) (hU : UniqueList S) :
    ∀ (P : SoSPoly v),
      (∀ ec, InList ec P → InList ec.1 S) →
      sumListInt (listMap (fun m => coeffAt P m * μ m) S) = evalFunctional μ P
  | [], _ => by
    have hZ : ∀ (ys : List (Exps v)),
        sumListInt (listMap (fun m => coeffAt ([] : SoSPoly v) m * μ m) ys) = 0 := by
      intro ys
      induction ys with
      | nil => rfl
      | cons y rs ih =>
        dsimp [listMap, sumListInt, coeffAt]
        rw [Int.zero_mul, Int.zero_add]
        exact ih
    exact hZ S
  | (e, c) :: ts, hSupp => by
    unfold evalFunctional
    have hSplit :
        listMap (fun m => coeffAt ((e, c) :: ts) m * μ m) S =
        listMap (fun m =>
          (match expsEq e m with | true => c | false => 0) * μ m + coeffAt ts m * μ m) S := by
      have hFun :
          (fun m => coeffAt ((e, c) :: ts) m * μ m) =
          (fun m =>
            (match expsEq e m with | true => c | false => 0) * μ m + coeffAt ts m * μ m) := by
        funext m
        dsimp only [coeffAt]
        rw [Int.add_mul]
      rw [hFun]
    rw [hSplit, sumListInt_map_add,
        single_term_support_sum μ e c S hU (hSupp (e, c) (Or.inl rfl)),
        evalFunctional_eq_support_sum μ S hU ts (fun ec hec => hSupp ec (Or.inr hec))]

private theorem evalFunctional_congr {v : Nat} {μ : Exps v → Int} {P Q : SoSPoly v}
    (hEq : PolyEq P Q) : evalFunctional μ P = evalFunctional μ Q := by
  let S := dedupExps (listMap Prod.fst (P ++ Q))
  have hUS : UniqueList S := dedupExps_unique _
  have hSuppP : ∀ ec, InList ec P → InList ec.1 S := by
    intro ec hec
    exact dedupExps_mem ec.1 _ (inList_map_of Prod.fst (inList_append_iff.mpr (Or.inl hec)))
  have hSuppQ : ∀ ec, InList ec Q → InList ec.1 S := by
    intro ec hec
    exact dedupExps_mem ec.1 _ (inList_map_of Prod.fst (inList_append_iff.mpr (Or.inr hec)))
  rw [← evalFunctional_eq_support_sum μ S hUS P hSuppP,
      ← evalFunctional_eq_support_sum μ S hUS Q hSuppQ]
  have hFun : (fun m => coeffAt P m * μ m) = (fun m => coeffAt Q m * μ m) := by
    funext m
    rw [hEq m]
  rw [hFun]

private theorem evalFunctional_mul_basis_lists {v r : Nat}
    (μ : Exps v → Int) (basis : Fin r → Exps v) (pCoeffs qCoeffs : Fin r → Int)
    (xs ys : List (Fin r)) :
    evalFunctional μ (sosPolyMul (listMap (fun i => (basis i, pCoeffs i)) xs)
                                 (listMap (fun j => (basis j, qCoeffs j)) ys)) =
      sumListInt (listMap (fun i =>
        sumListInt (listMap (fun j =>
          pCoeffs i * qCoeffs j * μ (addExps (basis i) (basis j))) ys)) xs) := by
  induction xs with
  | nil => rfl
  | cons i restX ihX =>
    dsimp [listMap, sosPolyMul, sumListInt]
    rw [evalFunctional_append, ihX]
    have hTerm :
        evalFunctional μ (sosPolyMulTerm (basis i) (pCoeffs i)
          (listMap (fun j => (basis j, qCoeffs j)) ys)) =
          sumListInt (listMap (fun j =>
            pCoeffs i * qCoeffs j * μ (addExps (basis i) (basis j))) ys) := by
      clear ihX restX
      induction ys with
      | nil => rfl
      | cons j restY ihY =>
        dsimp [listMap, sosPolyMulTerm, evalFunctional, sumListInt]
        rw [ihY]
    rw [hTerm]

private theorem double_sum_factor_single_col {r : Nat}
    (qCoeffs col : Fin r → Int) (da : Int) (xs ys : List (Fin r)) :
    sumListInt (listMap (fun i =>
      sumListInt (listMap (fun j =>
        qCoeffs i * qCoeffs j * (da * col i * col j)) ys)) xs) =
      da * (sumListInt (listMap (fun i => qCoeffs i * col i) xs) *
            sumListInt (listMap (fun j => qCoeffs j * col j) ys)) := by
  have hInner : ∀ i : Fin r,
      sumListInt (listMap (fun j => qCoeffs i * qCoeffs j * (da * col i * col j)) ys) =
        (da * (qCoeffs i * col i)) * sumListInt (listMap (fun j => qCoeffs j * col j) ys) := by
    intro i
    rw [← sumListInt_map_scale]
    have hFun :
        (fun j => qCoeffs i * qCoeffs j * (da * col i * col j)) =
          (fun j => (da * (qCoeffs i * col i)) * (qCoeffs j * col j)) := by
      funext j
      have h1 : da * col i * col j = (da * col i) * col j := rfl
      rw [h1, Int.mul_assoc (qCoeffs i) (qCoeffs j) ((da * col i) * col j)]
      have h2 : qCoeffs j * ((da * col i) * col j) =
          (da * col i) * (qCoeffs j * col j) := by
        rw [← Int.mul_assoc (qCoeffs j) (da * col i) (col j),
            Int.mul_comm (qCoeffs j) (da * col i),
            Int.mul_assoc (da * col i) (qCoeffs j) (col j)]
      rw [h2, ← Int.mul_assoc (qCoeffs i) (da * col i) (qCoeffs j * col j)]
      have h3 : qCoeffs i * (da * col i) = da * (qCoeffs i * col i) := by
        rw [← Int.mul_assoc (qCoeffs i) da (col i),
            Int.mul_comm (qCoeffs i) da,
            Int.mul_assoc da (qCoeffs i) (col i)]
      rw [h3]
    rw [hFun]
  induction xs with
  | nil =>
    dsimp [listMap, sumListInt]
    rw [Int.zero_mul, Int.mul_zero]
  | cons i restX ihX =>
    dsimp [listMap, sumListInt]
    rw [hInner i, ihX]
    let S := sumListInt (listMap (fun j => qCoeffs j * col j) ys)
    let A := sumListInt (listMap (fun u => qCoeffs u * col u) restX)
    change (da * (qCoeffs i * col i)) * S + da * (A * S) = da * ((qCoeffs i * col i + A) * S)
    rw [Int.add_mul, Int.mul_add, Int.mul_assoc da (qCoeffs i * col i) S]

private theorem double_sum_ldlt_decomp {r : Nat}
    (qCoeffs : Fin r → Int) (L : Fin r → Fin r → Int) (D : Fin r → Int)
    (xs ys zs : List (Fin r)) :
    sumListInt (listMap (fun i =>
      sumListInt (listMap (fun j =>
        qCoeffs i * qCoeffs j * sumListInt (listMap (fun a => D a * L i a * L j a) zs)) ys)) xs) =
      sumListInt (listMap (fun a =>
        D a * (sumListInt (listMap (fun i => qCoeffs i * L i a) xs) *
               sumListInt (listMap (fun j => qCoeffs j * L j a) ys))) zs) := by
  induction zs with
  | nil =>
    dsimp [listMap, sumListInt]
    have hRowZero : ∀ (u : Fin r) (ws : List (Fin r)),
        sumListInt (listMap (fun j => qCoeffs u * qCoeffs j * 0) ws) = 0 := by
      intro u ws
      induction ws with
      | nil => rfl
      | cons j restY ihY =>
        dsimp [listMap, sumListInt]
        rw [Int.mul_zero, Int.zero_add, ihY]
    induction xs with
    | nil => rfl
    | cons i restX ihX =>
      dsimp [listMap, sumListInt]
      rw [hRowZero i ys, ihX]
      rfl
  | cons a restZ ihZ =>
    have hSplitOuter :
        listMap (fun i =>
          sumListInt (listMap (fun j =>
            qCoeffs i * qCoeffs j *
              sumListInt (listMap (fun b => D b * L i b * L j b) (a :: restZ))) ys)) xs =
        listMap (fun i =>
          sumListInt (listMap (fun j => qCoeffs i * qCoeffs j * (D a * L i a * L j a)) ys) +
          sumListInt (listMap (fun j =>
            qCoeffs i * qCoeffs j *
              sumListInt (listMap (fun b => D b * L i b * L j b) restZ)) ys)) xs := by
      have hFun :
          (fun i =>
            sumListInt (listMap (fun j =>
              qCoeffs i * qCoeffs j *
                sumListInt (listMap (fun b => D b * L i b * L j b) (a :: restZ))) ys)) =
          (fun i =>
            sumListInt (listMap (fun j => qCoeffs i * qCoeffs j * (D a * L i a * L j a)) ys) +
            sumListInt (listMap (fun j =>
              qCoeffs i * qCoeffs j *
                sumListInt (listMap (fun b => D b * L i b * L j b) restZ)) ys)) := by
        funext i
        rw [← sumListInt_map_add]
        have hInFun :
            (fun j =>
              qCoeffs i * qCoeffs j *
                sumListInt (listMap (fun b => D b * L i b * L j b) (a :: restZ))) =
            (fun j =>
              qCoeffs i * qCoeffs j * (D a * L i a * L j a) +
              qCoeffs i * qCoeffs j *
                sumListInt (listMap (fun b => D b * L i b * L j b) restZ)) := by
          funext j
          dsimp [listMap, sumListInt]
          rw [Int.mul_add]
        rw [hInFun]
      rw [hFun]
    rw [hSplitOuter, sumListInt_map_add, ihZ]
    dsimp [listMap, sumListInt]
    rw [double_sum_factor_single_col qCoeffs (fun u => L u a) (D a) xs ys]

private theorem gram_ldlt_nonneg_core {v r : Nat}
    (μ : Exps v → Int) (basis : Fin r → Exps v)
    (sCong : Int) (L : Fin r → Fin r → Int) (D : Fin r → Int)
    (hCert : ValidGramLDLT μ basis sCong L D) (qCoeffs : Fin r → Int) :
    0 ≤ evalFunctional μ (sosPolyMul (basisPoly basis qCoeffs) (basisPoly basis qCoeffs)) := by
  rcases hCert with ⟨hSCong, hD, hEq⟩
  unfold basisPoly
  rw [evalFunctional_mul_basis_lists]
  let val := sumListInt (listMap (fun i =>
    sumListInt (listMap (fun j =>
      qCoeffs i * qCoeffs j * μ (addExps (basis i) (basis j))) (allFin r))) (allFin r))
  have hScaled :
      sCong * val =
        sumListInt (listMap (fun a =>
          D a * (sumListInt (listMap (fun i => qCoeffs i * L i a) (allFin r)) *
                 sumListInt (listMap (fun j => qCoeffs j * L j a) (allFin r)))) (allFin r)) := by
    dsimp [val]
    rw [← sumListInt_map_scale]
    have hFun1 :
        (fun i =>
          sCong * sumListInt (listMap (fun j =>
            qCoeffs i * qCoeffs j * μ (addExps (basis i) (basis j))) (allFin r))) =
        (fun i =>
          sumListInt (listMap (fun j =>
            qCoeffs i * qCoeffs j *
              sumListInt (listMap (fun a => D a * L i a * L j a) (allFin r))) (allFin r))) := by
      funext i
      rw [← sumListInt_map_scale]
      have hFun2 :
          (fun j => sCong * (qCoeffs i * qCoeffs j * μ (addExps (basis i) (basis j)))) =
          (fun j =>
            qCoeffs i * qCoeffs j *
              sumListInt (listMap (fun a => D a * L i a * L j a) (allFin r))) := by
        funext j
        have hAssoc : sCong * (qCoeffs i * qCoeffs j * μ (addExps (basis i) (basis j))) =
            qCoeffs i * qCoeffs j * (sCong * μ (addExps (basis i) (basis j))) := by
          rw [← Int.mul_assoc sCong (qCoeffs i * qCoeffs j) _,
              Int.mul_comm sCong (qCoeffs i * qCoeffs j),
              Int.mul_assoc (qCoeffs i * qCoeffs j) sCong _]
        rw [hAssoc, hEq i j]
        rfl
      rw [hFun2]
    rw [hFun1]
    exact double_sum_ldlt_decomp qCoeffs L D (allFin r) (allFin r) (allFin r)
  have hRHSNonneg : 0 ≤ sCong * val := by
    rw [hScaled]
    apply sumListInt_nonneg
    intro term hTerm
    rcases inList_map_elim hTerm with ⟨a, _, rfl⟩
    exact Int.mul_nonneg (hD a)
      (int_mul_self_nonneg (sumListInt (listMap (fun i => qCoeffs i * L i a) (allFin r))))
  cases hNN : isNonnegInt val with
  | true => exact (isNonnegInt_iff_nonneg val).mp hNN
  | false =>
    have hValNeg : val < 0 := by
      cases hV : val with
      | ofNat _ =>
        rw [hV] at hNN
        exact Bool.noConfusion hNN
      | negSucc k => exact Int.negSucc_lt_zero k
    have hProdNeg : sCong * val < 0 := Int.mul_neg_of_pos_of_neg hSCong hValNeg
    omega

private theorem expandSquares_eval_nonneg {v : Nat} (d : Nat) (μ : Exps v → Int)
    (hSquares : ∀ q : SoSPoly v, sosPolyDeg q * 2 ≤ d → 0 ≤ evalFunctional μ (sosPolyMul q q)) :
    ∀ (sqs : List (Int × SoSPoly v)),
      (∀ wq, InList wq sqs → 0 ≤ wq.1 ∧ sosPolyDeg wq.2 * 2 ≤ d) →
      0 ≤ evalFunctional μ (expandSquares sqs)
  | [], _ => Int.le_refl 0
  | (w, q) :: rest, hValid => by
    unfold expandSquares
    rw [evalFunctional_append, evalFunctional_scale]
    rcases hValid (w, q) (Or.inl rfl) with ⟨hw, hq⟩
    have h1 : 0 ≤ w * evalFunctional μ (sosPolyMul q q) := Int.mul_nonneg hw (hSquares q hq)
    have h2 := expandSquares_eval_nonneg d μ hSquares rest (fun wq hwq => hValid wq (Or.inr hwq))
    omega

private theorem expandIdeal_eval_zero {v : Nat} (d : Nat)
    (axioms : List (SoSPoly v)) (μ : Exps v → Int)
    (hIdeal : ∀ (m f : SoSPoly v),
      InList f axioms → sosPolyDeg m + sosPolyDeg f ≤ d → evalFunctional μ (sosPolyMul m f) = 0) :
    ∀ (its : List (SoSPoly v × SoSPoly v)),
      (∀ mf, InList mf its → InList mf.2 axioms ∧ sosPolyDeg mf.1 + sosPolyDeg mf.2 ≤ d) →
      evalFunctional μ (expandIdeal its) = 0
  | [], _ => rfl
  | (m, f) :: rest, hValid => by
    unfold expandIdeal
    rw [evalFunctional_append]
    rcases hValid (m, f) (Or.inl rfl) with ⟨hf, hDeg⟩
    rw [hIdeal m f hf hDeg,
        expandIdeal_eval_zero d axioms μ hIdeal rest (fun mf hmf => hValid mf (Or.inr hmf))]
    rfl

private theorem pseudoExpect_blocks_core {v : Nat} (d : Nat)
    (axioms : List (SoSPoly v)) (μ : Exps v → Int)
    (hNorm : 0 < evalFunctional μ [(zeroExps v, 1)])
    (hSquares : ∀ q : SoSPoly v, sosPolyDeg q * 2 ≤ d → 0 ≤ evalFunctional μ (sosPolyMul q q))
    (hIdeal : ∀ (m f : SoSPoly v),
      InList f axioms → sosPolyDeg m + sosPolyDeg f ≤ d → evalFunctional μ (sosPolyMul m f) = 0) :
    SoSRefutation d axioms → False := by
  intro R
  have hMuOne : 0 < μ (zeroExps v) := by
    dsimp [evalFunctional] at hNorm
    omega
  have hLHS : evalFunctional μ [(zeroExps v, -R.refScale)] < 0 := by
    dsimp [evalFunctional]
    have hPosProd : 0 < R.refScale * μ (zeroExps v) := Int.mul_pos R.refScalePos hMuOne
    rw [Int.neg_mul]
    omega
  have hEq := evalFunctional_congr (μ := μ) R.refutationEq
  rw [evalFunctional_append] at hEq
  have hSq := expandSquares_eval_nonneg d μ hSquares R.squares R.squaresValid
  have hId := expandIdeal_eval_zero d axioms μ hIdeal R.idealTerms R.idealValid
  omega

theorem gram_ldlt_and_pseudoexpectation_block_sos_refutation :
    (∀ {v r : Nat} (μ : Exps v → Int) (basis : Fin r → Exps v)
       (sCong : Int) (L : Fin r → Fin r → Int) (D : Fin r → Int),
       ValidGramLDLT μ basis sCong L D →
       ∀ qCoeffs : Fin r → Int,
         0 ≤ evalFunctional μ (sosPolyMul (basisPoly basis qCoeffs) (basisPoly basis qCoeffs))) ∧
    (∀ {v : Nat} (d : Nat) (axioms : List (SoSPoly v)) (μ : Exps v → Int),
       0 < evalFunctional μ [(zeroExps v, 1)] →
       (∀ q : SoSPoly v, sosPolyDeg q * 2 ≤ d → 0 ≤ evalFunctional μ (sosPolyMul q q)) →
       (∀ m f : SoSPoly v, InList f axioms → sosPolyDeg m + sosPolyDeg f ≤ d →
         evalFunctional μ (sosPolyMul m f) = 0) →
       SoSRefutation d axioms → False) :=
  ⟨fun μ b s L D h q => gram_ldlt_nonneg_core μ b s L D h q,
   fun d axs μ hn hs hi => pseudoExpect_blocks_core d axs μ hn hs hi⟩

private theorem validGramLDLT_of_bool {v r : Nat}
    {μ : Exps v → Int} {basis : Fin r → Exps v}
    {sCong : Int} {L : Fin r → Fin r → Int} {D : Fin r → Int}
    (h : validGramLDLTBool μ basis sCong L D = true) :
    ValidGramLDLT μ basis sCong L D := by
  unfold validGramLDLTBool at h
  rcases bool_and_true h with ⟨h12, hMat⟩
  rcases bool_and_true h12 with ⟨hS, hDPiv⟩
  refine ⟨(isPosInt_iff_pos sCong).mp hS, ?_, ?_⟩
  · intro a
    exact (isNonnegInt_iff_nonneg (D a)).mp (listAll_elim hDPiv a (mem_allFin a))
  · intro i j
    have hi := listAll_elim hMat i (mem_allFin i)
    have hij := listAll_elim hi j (mem_allFin j)
    exact of_decide_eq_true hij

private theorem sumListInt_swap {α β : Type} (f : α → β → Int) :
    ∀ (xs : List α) (ys : List β),
      sumListInt (listMap (fun a => sumListInt (listMap (fun b => f a b) ys)) xs) =
        sumListInt (listMap (fun b => sumListInt (listMap (fun a => f a b) xs)) ys)
  | [], ys => by
    dsimp [listMap, sumListInt]
    have hZ : ∀ (ws : List β), sumListInt (listMap (fun _ => (0 : Int)) ws) = 0 := by
      intro ws
      induction ws with
      | nil => rfl
      | cons _ rs ih =>
        dsimp [listMap, sumListInt]
        rw [Int.zero_add, ih]
    exact (hZ ys).symm
  | a :: rest, ys => by
    dsimp [listMap, sumListInt]
    rw [sumListInt_swap f rest ys, ← sumListInt_map_add]

theorem b5_facial_reduced_ldlt_lifts_to_full_basis_with_strict_entry_savings
    {v rRaw rFace : Nat}
    (μ : Exps v → Int)
    (rawBasis : Fin rRaw → Exps v)
    (faceBasis : Fin rFace → Exps v)
    (P : Fin rRaw → Fin rFace → Int)
    (sCong : Int) (L : Fin rFace → Fin rFace → Int) (D : Fin rFace → Int)
    (hShrink : rFace < rRaw)
    (hFactor : ∀ i j : Fin rRaw,
      μ (addExps (rawBasis i) (rawBasis j)) =
        sumFinInt rFace (fun u =>
          sumFinInt rFace (fun w => P i u * P j w * μ (addExps (faceBasis u) (faceBasis w)))))
    (hFaceLDLT : ValidGramLDLT μ faceBasis sCong L D) :
    rFace * rFace < rRaw * rRaw ∧
    ∀ qCoeffs : Fin rRaw → Int,
      0 ≤ evalFunctional μ (sosPolyMul (basisPoly rawBasis qCoeffs) (basisPoly rawBasis qCoeffs)) := by
  have hSqLt : rFace * rFace < rRaw * rRaw := by
    have h1 : rFace * rFace ≤ rFace * rRaw := Nat.mul_le_mul_left rFace (Nat.le_of_lt hShrink)
    have hRawPos : 0 < rRaw := Nat.lt_of_le_of_lt (Nat.zero_le rFace) hShrink
    have h2 : rFace * rRaw < rRaw * rRaw := Nat.mul_lt_mul_of_pos_right hShrink hRawPos
    exact Nat.lt_of_le_of_lt h1 h2
  refine ⟨hSqLt, ?_⟩
  intro qCoeffs
  let faceCoeffs : Fin rFace → Int := fun u => sumFinInt rRaw (fun i => qCoeffs i * P i u)
  have hFaceNN := gram_ldlt_nonneg_core μ faceBasis sCong L D hFaceLDLT faceCoeffs
  have hEqEval :
      evalFunctional μ (sosPolyMul (basisPoly rawBasis qCoeffs) (basisPoly rawBasis qCoeffs)) =
        evalFunctional μ (sosPolyMul (basisPoly faceBasis faceCoeffs) (basisPoly faceBasis faceCoeffs)) := by
    unfold basisPoly
    rw [evalFunctional_mul_basis_lists, evalFunctional_mul_basis_lists]
    have hOuter :
        (fun i : Fin rRaw =>
          sumListInt (listMap (fun j : Fin rRaw =>
            qCoeffs i * qCoeffs j * μ (addExps (rawBasis i) (rawBasis j))) (allFin rRaw))) =
        (fun i : Fin rRaw =>
          sumListInt (listMap (fun u : Fin rFace =>
            (qCoeffs i * P i u) *
              sumListInt (listMap (fun w : Fin rFace =>
                faceCoeffs w * μ (addExps (faceBasis u) (faceBasis w))) (allFin rFace))) (allFin rFace))) := by
      funext i
      have hSubJ :
          (fun j : Fin rRaw =>
            qCoeffs i * qCoeffs j * μ (addExps (rawBasis i) (rawBasis j))) =
          (fun j : Fin rRaw =>
            sumListInt (listMap (fun u : Fin rFace =>
              sumListInt (listMap (fun w : Fin rFace =>
                (qCoeffs i * P i u) * ((qCoeffs j * P j w) * μ (addExps (faceBasis u) (faceBasis w))))
                (allFin rFace))) (allFin rFace))) := by
        funext j
        rw [hFactor i j]
        unfold sumFinInt
        rw [← sumListInt_map_scale]
        have hU :
            (fun u : Fin rFace =>
              (qCoeffs i * qCoeffs j) *
                sumListInt (listMap (fun w : Fin rFace =>
                  P i u * P j w * μ (addExps (faceBasis u) (faceBasis w))) (allFin rFace))) =
            (fun u : Fin rFace =>
              sumListInt (listMap (fun w : Fin rFace =>
                (qCoeffs i * P i u) * ((qCoeffs j * P j w) * μ (addExps (faceBasis u) (faceBasis w))))
                (allFin rFace))) := by
          funext u
          rw [← sumListInt_map_scale]
          have hW :
              (fun w : Fin rFace =>
                (qCoeffs i * qCoeffs j) * (P i u * P j w * μ (addExps (faceBasis u) (faceBasis w)))) =
              (fun w : Fin rFace =>
                (qCoeffs i * P i u) * ((qCoeffs j * P j w) * μ (addExps (faceBasis u) (faceBasis w)))) := by
            funext w
            have hA : (qCoeffs i * qCoeffs j) * (P i u * P j w) =
                (qCoeffs i * P i u) * (qCoeffs j * P j w) := by
              rw [Int.mul_assoc (qCoeffs i) (qCoeffs j) (P i u * P j w),
                  ← Int.mul_assoc (qCoeffs j) (P i u) (P j w),
                  Int.mul_comm (qCoeffs j) (P i u),
                  Int.mul_assoc (P i u) (qCoeffs j) (P j w),
                  ← Int.mul_assoc (qCoeffs i) (P i u) (qCoeffs j * P j w)]
            rw [← Int.mul_assoc (qCoeffs i * qCoeffs j) (P i u * P j w) _, hA,
                Int.mul_assoc (qCoeffs i * P i u) (qCoeffs j * P j w) _]
          rw [hW]
        rw [hU]
      rw [hSubJ, sumListInt_swap]
      have hU2 :
          (fun u : Fin rFace =>
            sumListInt (listMap (fun j : Fin rRaw =>
              sumListInt (listMap (fun w : Fin rFace =>
                (qCoeffs i * P i u) * ((qCoeffs j * P j w) * μ (addExps (faceBasis u) (faceBasis w))))
                (allFin rFace))) (allFin rRaw))) =
          (fun u : Fin rFace =>
            (qCoeffs i * P i u) *
              sumListInt (listMap (fun w : Fin rFace =>
                faceCoeffs w * μ (addExps (faceBasis u) (faceBasis w))) (allFin rFace))) := by
        funext u
        rw [sumListInt_swap, ← sumListInt_map_scale]
        have hW2 :
            (fun w : Fin rFace =>
              sumListInt (listMap (fun j : Fin rRaw =>
                (qCoeffs i * P i u) * ((qCoeffs j * P j w) * μ (addExps (faceBasis u) (faceBasis w))))
                (allFin rRaw))) =
            (fun w : Fin rFace =>
              (qCoeffs i * P i u) * (faceCoeffs w * μ (addExps (faceBasis u) (faceBasis w)))) := by
          funext w
          rw [sumListInt_map_scale]
          have hJ2 :
              (fun j : Fin rRaw =>
                (qCoeffs j * P j w) * μ (addExps (faceBasis u) (faceBasis w))) =
              (fun j : Fin rRaw =>
                μ (addExps (faceBasis u) (faceBasis w)) * (qCoeffs j * P j w)) := by
            funext j
            exact Int.mul_comm _ _
          rw [hJ2, sumListInt_map_scale]
          change (qCoeffs i * P i u) * (μ (addExps (faceBasis u) (faceBasis w)) * faceCoeffs w) = _
          rw [Int.mul_comm (μ _) (faceCoeffs w)]
        rw [hW2]
      rw [hU2]
    rw [hOuter, sumListInt_swap]
    have hFinalU :
        (fun u : Fin rFace =>
          sumListInt (listMap (fun i : Fin rRaw =>
            (qCoeffs i * P i u) *
              sumListInt (listMap (fun w : Fin rFace =>
                faceCoeffs w * μ (addExps (faceBasis u) (faceBasis w))) (allFin rFace)))
            (allFin rRaw))) =
        (fun u : Fin rFace =>
          sumListInt (listMap (fun w : Fin rFace =>
            faceCoeffs u * faceCoeffs w * μ (addExps (faceBasis u) (faceBasis w))) (allFin rFace))) := by
      funext u
      let S_u := sumListInt (listMap (fun w : Fin rFace =>
        faceCoeffs w * μ (addExps (faceBasis u) (faceBasis w))) (allFin rFace))
      have hCommI :
          (fun i : Fin rRaw => (qCoeffs i * P i u) * S_u) =
          (fun i : Fin rRaw => S_u * (qCoeffs i * P i u)) := by
        funext i
        exact Int.mul_comm _ _
      rw [hCommI, sumListInt_map_scale]
      change S_u * faceCoeffs u = _
      rw [Int.mul_comm S_u (faceCoeffs u)]
      dsimp [S_u]
      rw [← sumListInt_map_scale]
      have hW3 :
          (fun w : Fin rFace =>
            faceCoeffs u * (faceCoeffs w * μ (addExps (faceBasis u) (faceBasis w)))) =
          (fun w : Fin rFace =>
            faceCoeffs u * faceCoeffs w * μ (addExps (faceBasis u) (faceBasis w))) := by
        funext w
        rw [← Int.mul_assoc]
      rw [hW3]
    rw [hFinalU]
  rw [hEqEval]
  exact hFaceNN

-- ----------------------------------------------------------------------------
-- Generic Parity-Defined Moment Helpers (Eliminating Spin-Square Case Splits!)
-- ----------------------------------------------------------------------------

private theorem isOddNat_add_two (n : Nat) : isOddNat (n + 2) = isOddNat n := rfl

private theorem addExps_comm {v : Nat} (e1 e2 : Exps v) : addExps e1 e2 = addExps e2 e1 := by
  funext i
  exact Nat.add_comm (e1 i) (e2 i)

private theorem addExps_zero_left {v : Nat} (e : Exps v) : addExps (zeroExps v) e = e := by
  funext i
  exact Nat.zero_add (e i)

private theorem addExps_zero_right {v : Nat} (e : Exps v) : addExps e (zeroExps v) = e := by
  funext i
  exact Nat.add_zero (e i)

private theorem evalFunctional_mulTerm_scale {v : Nat} (μ : Exps v → Int)
    (e1 : Exps v) (c1 : Int) (Q : SoSPoly v) :
    evalFunctional μ (sosPolyMulTerm e1 c1 Q) =
      c1 * evalFunctional μ (sosPolyMulTerm e1 1 Q) := by
  induction Q with
  | nil =>
    dsimp [sosPolyMulTerm, evalFunctional]
    rw [Int.mul_zero]
  | cons t rest ih =>
    rcases t with ⟨e2, c2⟩
    dsimp [sosPolyMulTerm, evalFunctional]
    rw [ih, Int.one_mul, Int.mul_add, Int.mul_assoc]

private theorem evalFunctional_mulTerm_zeroExps {v : Nat} (μ : Exps v → Int)
    (c : Int) (f : SoSPoly v) :
    evalFunctional μ (sosPolyMulTerm (zeroExps v) c f) = c * evalFunctional μ f := by
  induction f with
  | nil =>
    dsimp [sosPolyMulTerm, evalFunctional]
    rw [Int.mul_zero]
  | cons t rest ih =>
    rcases t with ⟨e, cf⟩
    dsimp [sosPolyMulTerm, evalFunctional]
    rw [addExps_zero_left, ih, Int.mul_add, Int.mul_assoc]

private theorem exps_deg0_eq_zero {v : Nat} {e : Exps v} (h : expsDeg e = 0) : e = zeroExps v := by
  unfold expsDeg at h
  have hAllZero : ∀ (xs : List (Fin v)), sumNatList (listMap e xs) = 0 → ∀ i, InList i xs → e i = 0 := by
    intro xs
    induction xs with
    | nil =>
      intro _ _ hIn
      exact False.elim hIn
    | cons j rest ih =>
      dsimp [listMap, sumNatList]
      intro hSum i hIn
      have hj0 : e j = 0 := by omega
      have hRest0 : sumNatList (listMap e rest) = 0 := by omega
      cases hIn with
      | inl hij =>
        subst hij
        exact hj0
      | inr hr => exact ih hRest0 i hr
  funext i
  exact hAllZero (allFin v) h i (mem_allFin i)

private theorem deg0_mul_annihilates {v : Nat} (μ : Exps v → Int) (f : SoSPoly v)
    (hfZero : evalFunctional μ f = 0) :
    ∀ (m : SoSPoly v), sosPolyDeg m = 0 → evalFunctional μ (sosPolyMul m f) = 0
  | [], _ => rfl
  | (e, c) :: ts, hDeg0 => by
    unfold sosPolyDeg at hDeg0
    have h1 := natMax_ge_left (expsDeg e) (sosPolyDeg ts)
    have h2 := natMax_ge_right (expsDeg e) (sosPolyDeg ts)
    have he0 : expsDeg e = 0 := by omega
    have hts0 : sosPolyDeg ts = 0 := by omega
    unfold sosPolyMul
    rw [evalFunctional_append, exps_deg0_eq_zero he0, evalFunctional_mulTerm_zeroExps,
        hfZero, Int.mul_zero, deg0_mul_annihilates μ f hfZero ts hts0]
    rfl

private theorem spinSq_annihilates_of_parity_inv {v : Nat} (μ : Exps v → Int)
    (idx : Nat)
    (hInv : ∀ em : Exps v, μ (addExps em (varExp v idx 2)) = μ em) :
    ∀ (m : SoSPoly v),
      evalFunctional μ (sosPolyMul m [(varExp v idx 2, 1), (zeroExps v, -1)]) = 0
  | [] => rfl
  | (em, cm) :: ts => by
    dsimp [sosPolyMul, sosPolyMulTerm, evalFunctional]
    rw [spinSq_annihilates_of_parity_inv μ idx hInv ts, hInv em, addExps_zero_right]
    have hCancel : cm * 1 * μ em + (cm * -1 * μ em + 0) = 0 := by
      rw [Int.mul_one, Int.mul_neg, Int.mul_one, Int.add_zero, Int.neg_mul]
      omega
    exact hCancel

private theorem isOddNat_add_varExp2 {v : Nat} (em : Exps v) (idx : Nat) (i : Fin v) :
    isOddNat (addExps em (varExp v idx 2) i) = isOddNat (em i) := by
  unfold addExps varExp
  cases Nat.beq i.1 idx with
  | false => rw [Nat.add_zero]
  | true => rfl

private theorem coeffAt_append {v : Nat} :
    ∀ (P Q : SoSPoly v) (m : Exps v), coeffAt (P ++ Q) m = coeffAt P m + coeffAt Q m
  | [], _, _ => by
    dsimp [coeffAt]
    rw [Int.zero_add]
  | (e, c) :: ts, Q, m => by
    dsimp [coeffAt]
    rw [coeffAt_append ts Q m, Int.add_assoc]

private def lift_sos_refutation {v : Nat} {d1 d2 : Nat} {axioms : List (SoSPoly v)}
    (hLe : d1 ≤ d2) (R : SoSRefutation d1 axioms) : SoSRefutation d2 axioms where
  refScale := R.refScale
  refScalePos := R.refScalePos
  squares := R.squares
  squaresValid := fun wq hwq =>
    let ⟨hw, hd⟩ := R.squaresValid wq hwq
    ⟨hw, Nat.le_trans hd hLe⟩
  idealTerms := R.idealTerms
  idealValid := fun mf hmf =>
    let ⟨hf, hd⟩ := R.idealValid mf hmf
    ⟨hf, Nat.le_trans hd hLe⟩
  refutationEq := R.refutationEq

-- Generic Feature-Inner-Product Square Nonnegativity Lemma!
-- Whenever `μ(e1 + e2) = ∑_{a : Fin K} Φ(e1, a) * Φ(e2, a)` for all terms in `q`,
-- `evalFunctional μ (q * q) = ∑_{a : Fin K} (∑_{(e,c) ∈ q} c * Φ(e, a))^2 ≥ 0`!
private def evalFeatureSlot {v : Nat} (Φ : Exps v → Nat → Int) (a : Nat) : SoSPoly v → Int
  | [] => 0
  | (e, c) :: ts => c * Φ e a + evalFeatureSlot Φ a ts

private theorem feature_mulTerm_eq {v : Nat} (μ : Exps v → Int)
    (Φ : Exps v → Nat → Int) (K : Nat)
    (e1 : Exps v) (c1 : Int)
    (Q : SoSPoly v)
    (hDot : ∀ ec2, InList ec2 Q →
      μ (addExps e1 ec2.1) = sumFinInt K (fun a => Φ e1 a.1 * Φ ec2.1 a.1)) :
    evalFunctional μ (sosPolyMulTerm e1 c1 Q) =
      sumFinInt K (fun a => (c1 * Φ e1 a.1) * evalFeatureSlot Φ a.1 Q) := by
  induction Q with
  | nil =>
    dsimp [sosPolyMulTerm, evalFunctional, sumFinInt]
    have hZ : ∀ (xs : List (Fin K)),
        sumListInt (listMap (fun a : Fin K => (c1 * Φ e1 a.1) * 0) xs) = 0 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a rs ih =>
        dsimp [listMap, sumListInt]
        rw [Int.mul_zero, Int.zero_add, ih]
    exact (hZ (allFin K)).symm
  | cons hd rest ih =>
    rcases hd with ⟨e2, c2⟩
    dsimp [sosPolyMulTerm, evalFunctional]
    rw [hDot (e2, c2) (Or.inl rfl), ih (fun ec hec => hDot ec (Or.inr hec))]
    unfold sumFinInt
    rw [← sumListInt_map_scale, ← sumListInt_map_add]
    have hFun :
        (fun a : Fin K =>
          (c1 * c2) * (Φ e1 a.1 * Φ e2 a.1) + (c1 * Φ e1 a.1) * evalFeatureSlot Φ a.1 rest) =
        (fun a : Fin K =>
          (c1 * Φ e1 a.1) * evalFeatureSlot Φ a.1 ((e2, c2) :: rest)) := by
      funext a
      dsimp [evalFeatureSlot]
      rw [Int.mul_add]
      have hM : (c1 * c2) * (Φ e1 a.1 * Φ e2 a.1) = (c1 * Φ e1 a.1) * (c2 * Φ e2 a.1) := by
        rw [Int.mul_assoc c1 c2 (Φ e1 a.1 * Φ e2 a.1),
            ← Int.mul_assoc c2 (Φ e1 a.1) (Φ e2 a.1),
            Int.mul_comm c2 (Φ e1 a.1),
            Int.mul_assoc (Φ e1 a.1) c2 (Φ e2 a.1),
            ← Int.mul_assoc c1 (Φ e1 a.1) (c2 * Φ e2 a.1)]
      rw [hM]
    rw [hFun]

private theorem feature_isometry_square_nonneg {v : Nat} (μ : Exps v → Int)
    (Φ : Exps v → Nat → Int) (K : Nat) (q : SoSPoly v)
    (hDot : ∀ ec1, InList ec1 q → ∀ ec2, InList ec2 q →
      μ (addExps ec1.1 ec2.1) = sumFinInt K (fun a => Φ ec1.1 a.1 * Φ ec2.1 a.1)) :
    0 ≤ evalFunctional μ (sosPolyMul q q) := by
  have hBilin : ∀ (P : SoSPoly v),
      (∀ ec1, InList ec1 P → ∀ ec2, InList ec2 q →
        μ (addExps ec1.1 ec2.1) = sumFinInt K (fun a => Φ ec1.1 a.1 * Φ ec2.1 a.1)) →
      evalFunctional μ (sosPolyMul P q) =
        sumFinInt K (fun a => evalFeatureSlot Φ a.1 P * evalFeatureSlot Φ a.1 q) := by
    intro P
    induction P with
    | nil =>
      intro _
      dsimp [sosPolyMul, evalFunctional, sumFinInt]
      have hZ : ∀ (xs : List (Fin K)),
          sumListInt (listMap (fun a : Fin K => 0 * evalFeatureSlot Φ a.1 q) xs) = 0 := by
        intro xs
        induction xs with
        | nil => rfl
        | cons a rs ih =>
          dsimp [listMap, sumListInt]
          rw [Int.zero_mul, Int.zero_add, ih]
      exact (hZ (allFin K)).symm
    | cons hd rest ih =>
      rcases hd with ⟨e1, c1⟩
      intro hSub
      dsimp [sosPolyMul]
      rw [evalFunctional_append,
          feature_mulTerm_eq μ Φ K e1 c1 q (hSub (e1, c1) (Or.inl rfl)),
          ih (fun ec1 h1 => hSub ec1 (Or.inr h1))]
      unfold sumFinInt
      rw [← sumListInt_map_add]
      have hFun :
          (fun a : Fin K =>
            (c1 * Φ e1 a.1) * evalFeatureSlot Φ a.1 q +
            evalFeatureSlot Φ a.1 rest * evalFeatureSlot Φ a.1 q) =
          (fun a : Fin K =>
            evalFeatureSlot Φ a.1 ((e1, c1) :: rest) * evalFeatureSlot Φ a.1 q) := by
        funext a
        dsimp [evalFeatureSlot]
        rw [Int.add_mul]
      rw [hFun]
  rw [hBilin q hDot]
  unfold sumFinInt
  apply sumListInt_nonneg
  intro x hx
  rcases inList_map_elim hx with ⟨a, _, rfl⟩
  exact int_mul_self_nonneg _

-- Sparse 1-Hot Signed Feature Dot Lemma:
-- When `Φ(e, a) := if a == slot(e) then sign(e) else 0` with `slot(e) < K`,
-- `sumFinInt K (fun a => Φ(e1, a.1) * Φ(e2, a.1))` equals
-- `if slot(e1) == slot(e2) then sign(e1) * sign(e2) else 0`!
private theorem sparse_slot_sumFinInt_eq (K : Nat)
    (s1 s2 : Nat) (sg1 sg2 : Int) (hs1 : s1 < K) :
    sumFinInt K (fun a =>
      (match Nat.beq a.1 s1 with | true => sg1 | false => 0) *
      (match Nat.beq a.1 s2 with | true => sg2 | false => 0)) =
      match Nat.beq s1 s2 with
      | true => sg1 * sg2
      | false => 0 := by
  induction K generalizing s1 s2 with
  | zero => omega
  | succ K ih =>
    unfold sumFinInt allFin
    dsimp [listMap, sumListInt]
    have hShift : ∀ (xs : List (Fin K)),
        listMap (fun a : Fin (K + 1) =>
          (match Nat.beq a.1 s1 with | true => sg1 | false => 0) *
          (match Nat.beq a.1 s2 with | true => sg2 | false => 0))
          (listMap (fun i : Fin K => (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (K + 1))) xs) =
        listMap (fun i : Fin K =>
          (match Nat.beq (i.1 + 1) s1 with | true => sg1 | false => 0) *
          (match Nat.beq (i.1 + 1) s2 with | true => sg2 | false => 0)) xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons i rs ihX =>
        dsimp [listMap]
        rw [ihX]
    rw [hShift (allFin K)]
    cases s1 with
    | zero =>
      have hTailZero : ∀ (xs : List (Fin K)),
          sumListInt (listMap (fun i : Fin K =>
            (match Nat.beq (i.1 + 1) 0 with | true => sg1 | false => 0) *
            (match Nat.beq (i.1 + 1) s2 with | true => sg2 | false => 0)) xs) = 0 := by
        intro xs
        induction xs with
        | nil => rfl
        | cons i rs ihX =>
          dsimp [listMap, sumListInt]
          have hb0 : Nat.beq (i.1 + 1) 0 = false := rfl
          rw [hb0]
          dsimp
          rw [Int.zero_mul, Int.zero_add, ihX]
      rw [hTailZero (allFin K), Int.add_zero]
      cases s2 with
      | zero => rfl
      | succ s2' =>
        have hb0 : Nat.beq 0 (s2' + 1) = false := rfl
        rw [hb0]
        dsimp
        rw [Int.mul_zero]
    | succ s1' =>
      change 0 * (match Nat.beq 0 s2 with | true => sg2 | false => 0) +
        sumListInt (listMap (fun i : Fin K =>
          (match Nat.beq (i.1 + 1) (s1' + 1) with | true => sg1 | false => 0) *
          (match Nat.beq (i.1 + 1) s2 with | true => sg2 | false => 0)) (allFin K)) = _
      rw [Int.zero_mul, Int.zero_add]
      cases s2 with
      | zero =>
        have hTailZero2 : ∀ (xs : List (Fin K)),
            sumListInt (listMap (fun i : Fin K =>
              (match Nat.beq (i.1 + 1) (s1' + 1) with | true => sg1 | false => 0) *
              (match Nat.beq (i.1 + 1) 0 with | true => sg2 | false => 0)) xs) = 0 := by
          intro xs
          induction xs with
          | nil => rfl
          | cons i rs ihX =>
            dsimp [listMap, sumListInt]
            have hb0 : Nat.beq (i.1 + 1) 0 = false := rfl
            rw [hb0]
            dsimp
            rw [Int.mul_zero, Int.zero_add, ihX]
        rw [hTailZero2 (allFin K)]
        rfl
      | succ s2' =>
        have hBeqSucc : ∀ (a b : Nat), Nat.beq (a + 1) (b + 1) = Nat.beq a b := by
          intro a b
          cases h1 : Nat.beq (a + 1) (b + 1) with
          | true =>
            have hab := Nat.succ.inj (nat_beq_eq h1)
            subst hab
            rw [nat_beq_refl]
          | false =>
            cases h2 : Nat.beq a b with
            | false => rfl
            | true =>
              have hab := nat_beq_eq h2
              subst hab
              rw [nat_beq_refl] at h1
              exact Bool.noConfusion h1
        have hMapEq :
            (fun i : Fin K =>
              (match Nat.beq (i.1 + 1) (s1' + 1) with | true => sg1 | false => 0) *
              (match Nat.beq (i.1 + 1) (s2' + 1) with | true => sg2 | false => 0)) =
            (fun i : Fin K =>
              (match Nat.beq i.1 s1' with | true => sg1 | false => 0) *
              (match Nat.beq i.1 s2' with | true => sg2 | false => 0)) := by
          funext i
          rw [hBeqSucc i.1 s1', hBeqSucc i.1 s2']
        rw [hMapEq, hBeqSucc s1' s2']
        exact ih s1' s2' (Nat.lt_of_succ_lt_succ hs1)

-- ----------------------------------------------------------------------------
-- Theorem 11: 4-Variable Coupled 4-XOR Trichotomy (`5×5 -> 3×3` Facial Reduction)
-- ----------------------------------------------------------------------------

private def f4_0 : Fin 4 := mkFinLit 0 3
private def f4_1 : Fin 4 := mkFinLit 1 2
private def f4_2 : Fin 4 := mkFinLit 2 1
private def f4_3 : Fin 4 := mkFinLit 3 0

private def parityMask4 (e : Exps 4) : Nat :=
  (match isOddNat (e f4_0) with | true => 1 | false => 0) +
  (match isOddNat (e f4_1) with | true => 2 | false => 0) +
  (match isOddNat (e f4_2) with | true => 4 | false => 0) +
  (match isOddNat (e f4_3) with | true => 8 | false => 0)

private def xor4MaskVal : Nat → Int
  | 0 => 1
  | 3 => 1
  | 12 => 1
  | 15 => 1
  | _ => 0

private def xor4Moments (e : Exps 4) : Int :=
  xor4MaskVal (parityMask4 e)

private def xor4Slot : Nat → Nat
  | 0 => 0
  | 3 => 0
  | 12 => 0
  | 15 => 0
  | 1 => 1
  | 2 => 1
  | 13 => 1
  | 14 => 1
  | 4 => 2
  | 8 => 2
  | 7 => 2
  | 11 => 2
  | _ => 3

private theorem xor4_slot_lt4 (m : Nat) : xor4Slot m < 4 := by
  unfold xor4Slot
  split <;> decide

private def allMasks4 : List (Bool × Bool × Bool × Bool) :=
  [ (false,false,false,false), (false,false,false,true), (false,false,true,false), (false,false,true,true)
  , (false,true,false,false),  (false,true,false,true),  (false,true,true,false),  (false,true,true,true)
  , (true,false,false,false),  (true,false,false,true),  (true,false,true,false),  (true,false,true,true)
  , (true,true,false,false),   (true,true,false,true),   (true,true,true,false),   (true,true,true,true)
  ]

private def mask4OfBools (b : Bool × Bool × Bool × Bool) : Nat :=
  (match b.1 with | true => 1 | false => 0) +
  (match b.2.1 with | true => 2 | false => 0) +
  (match b.2.2.1 with | true => 4 | false => 0) +
  (match b.2.2.2 with | true => 8 | false => 0)

private def xorBools4 (a b : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool :=
  (boolXor a.1 b.1, boolXor a.2.1 b.2.1, boolXor a.2.2.1 b.2.2.1, boolXor a.2.2.2 b.2.2.2)

private theorem mem_allMasks4 (b : Bool × Bool × Bool × Bool) : InList b allMasks4 := by
  rcases b with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))

private theorem xor4_sparse_dot_check :
    listAll (fun a =>
      listAll (fun b =>
        decide (xor4MaskVal (mask4OfBools (xorBools4 a b)) =
          match Nat.beq (xor4Slot (mask4OfBools a)) (xor4Slot (mask4OfBools b)) with
          | true => 1
          | false => 0)) allMasks4) allMasks4 = true :=
  rfl

private theorem int_pow_zero_eq (a : Int) : a ^ (0 : Nat) = 1 := Int.pow_zero a
private theorem int_pow_one_eq (a : Int) : a ^ (1 : Nat) = a := by
  rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
private theorem int_pow_two_eq (a : Int) : a ^ (2 : Nat) = a * a := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

private def xor4Deg4Refutation : SoSRefutation 4 xor4Coupled4XorAxioms where
  refScale := 2
  refScalePos := by decide
  squares := []
  squaresValid := fun _ h => False.elim h
  idealTerms :=
    [ ([(zeroExps 4, -1)], [(quadExp 4 0 1 2 3, 1), (zeroExps 4, 1)])
    , ([(pairExp 4 2 3, 1)], [(pairExp 4 0 1, 1), (zeroExps 4, -1)])
    , ([(zeroExps 4, 1)], [(pairExp 4 2 3, 1), (zeroExps 4, -1)])
    ]
  idealValid := by
    intro mf hIn
    cases hIn with
    | inl h0 =>
      subst h0
      refine ⟨?_, by decide⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | inr hRest1 =>
      cases hRest1 with
      | inl h1 =>
        subst h1
        refine ⟨?_, by decide⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | inr hRest2 =>
        cases hRest2 with
        | inl h2 =>
          subst h2
          refine ⟨?_, by decide⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        | inr hNil => exact False.elim hNil
  refutationEq := by
    intro m
    dsimp [expandSquares, expandIdeal, sosPolyMul, sosPolyMulTerm, coeffAt]
    have hE1 : addExps (zeroExps 4) (quadExp 4 0 1 2 3) = quadExp 4 0 1 2 3 := addExps_zero_left _
    have hE2 : addExps (zeroExps 4) (zeroExps 4) = zeroExps 4 := addExps_zero_left _
    have hE3 : addExps (pairExp 4 2 3) (pairExp 4 0 1) = quadExp 4 0 1 2 3 := by
      funext i
      unfold quadExp pairExp addExps varExp
      omega
    have hE4 : addExps (pairExp 4 2 3) (zeroExps 4) = pairExp 4 2 3 := addExps_zero_right _
    have hE5 : addExps (zeroExps 4) (pairExp 4 2 3) = pairExp 4 2 3 := addExps_zero_left _
    rw [hE1, hE2, hE3, hE4, hE5]
    cases expsEq (quadExp 4 0 1 2 3) m <;>
      cases expsEq (zeroExps 4) m <;>
      cases expsEq (pairExp 4 2 3) m <;> rfl

theorem xor4_coupled_4xor_f2_vs_degree2_sos_separation_and_degree4_rescue :
    (∀ z : Fin 4 → Int, ¬ (∀ f, InList f xor4Coupled4XorAxioms → evalSoSPolyAt f z = 0)) ∧
    (SoSRefutation 2 xor4Coupled4XorAxioms → False) ∧
    Nonempty (SoSRefutation 4 xor4Coupled4XorAxioms) := by
  refine ⟨?_, ?_, ⟨xor4Deg4Refutation⟩⟩
  · intro z hAll
    have hQuad := hAll [(quadExp 4 0 1 2 3, 1), (zeroExps 4, 1)]
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have hP01 := hAll [(pairExp 4 0 1, 1), (zeroExps 4, -1)]
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have hP23 := hAll [(pairExp 4 2 3, 1), (zeroExps 4, -1)]
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    dsimp [evalSoSPolyAt, evalExpsAt, allFin, listMap, prodIntList,
           quadExp, pairExp, addExps, varExp, zeroExps] at hQuad hP01 hP23
    change 1 * ((z f4_0 ^ (1 : Nat)) * ((z f4_1 ^ (1 : Nat)) * ((z f4_2 ^ (1 : Nat)) * ((z f4_3 ^ (1 : Nat)) * 1)))) +
      (1 * ((z f4_0 ^ (0 : Nat)) * ((z f4_1 ^ (0 : Nat)) * ((z f4_2 ^ (0 : Nat)) * ((z f4_3 ^ (0 : Nat)) * 1)))) + 0) = 0 at hQuad
    change 1 * ((z f4_0 ^ (1 : Nat)) * ((z f4_1 ^ (1 : Nat)) * ((z f4_2 ^ (0 : Nat)) * ((z f4_3 ^ (0 : Nat)) * 1)))) +
      ((-1) * ((z f4_0 ^ (0 : Nat)) * ((z f4_1 ^ (0 : Nat)) * ((z f4_2 ^ (0 : Nat)) * ((z f4_3 ^ (0 : Nat)) * 1)))) + 0) = 0 at hP01
    change 1 * ((z f4_0 ^ (0 : Nat)) * ((z f4_1 ^ (0 : Nat)) * ((z f4_2 ^ (1 : Nat)) * ((z f4_3 ^ (1 : Nat)) * 1)))) +
      ((-1) * ((z f4_0 ^ (0 : Nat)) * ((z f4_1 ^ (0 : Nat)) * ((z f4_2 ^ (0 : Nat)) * ((z f4_3 ^ (0 : Nat)) * 1)))) + 0) = 0 at hP23
    simp only [int_pow_one_eq, int_pow_zero_eq, Int.mul_one, Int.one_mul, Int.add_zero] at hQuad hP01 hP23
    have h01Eq : z f4_0 * z f4_1 = 1 := by omega
    have h23Eq : z f4_2 * z f4_3 = 1 := by omega
    have hProd : (z f4_0 * (z f4_1 * (z f4_2 * z f4_3))) =
        (z f4_0 * z f4_1) * (z f4_2 * z f4_3) := by
      rw [← Int.mul_assoc (z f4_0) (z f4_1) (z f4_2 * z f4_3)]
    rw [hProd, h01Eq, h23Eq] at hQuad
    omega
  · apply pseudoExpect_blocks_core 2 xor4Coupled4XorAxioms xor4Moments
    · decide
    · intro q _
      let Φ4 : Exps 4 → Nat → Int := fun e a =>
        match Nat.beq a (xor4Slot (parityMask4 e)) with | true => 1 | false => 0
      apply feature_isometry_square_nonneg xor4Moments Φ4 4 q
      intro ec1 _ ec2 _
      rw [sparse_slot_sumFinInt_eq 4 (xor4Slot (parityMask4 ec1.1)) (xor4Slot (parityMask4 ec2.1))
          1 1 (xor4_slot_lt4 _)]
      let bA : Bool × Bool × Bool × Bool :=
        (isOddNat (ec1.1 f4_0), isOddNat (ec1.1 f4_1), isOddNat (ec1.1 f4_2), isOddNat (ec1.1 f4_3))
      let bB : Bool × Bool × Bool × Bool :=
        (isOddNat (ec2.1 f4_0), isOddNat (ec2.1 f4_1), isOddNat (ec2.1 f4_2), isOddNat (ec2.1 f4_3))
      have hMaskA : parityMask4 ec1.1 = mask4OfBools bA := rfl
      have hMaskB : parityMask4 ec2.1 = mask4OfBools bB := rfl
      have hMaskAdd : parityMask4 (addExps ec1.1 ec2.1) = mask4OfBools (xorBools4 bA bB) := by
        unfold parityMask4 addExps mask4OfBools xorBools4
        rw [isOddNat_add, isOddNat_add, isOddNat_add, isOddNat_add]
      unfold xor4Moments
      rw [hMaskAdd, hMaskA, hMaskB]
      have hRow := listAll_elim xor4_sparse_dot_check bA (mem_allMasks4 bA)
      have hCell := listAll_elim hRow bB (mem_allMasks4 bB)
      have hEq := of_decide_eq_true hCell
      rw [Int.one_mul]
      exact hEq
    · intro m f hfIn hDeg
      have hSpinInv : ∀ idx : Nat, ∀ em : Exps 4,
          xor4Moments (addExps em (varExp 4 idx 2)) = xor4Moments em := by
        intro idx em
        unfold xor4Moments parityMask4
        rw [isOddNat_add_varExp2, isOddNat_add_varExp2, isOddNat_add_varExp2, isOddNat_add_varExp2]
      cases hfIn with
      | inl h0 => subst h0; exact spinSq_annihilates_of_parity_inv xor4Moments 0 (hSpinInv 0) m
      | inr hR1 =>
        cases hR1 with
        | inl h1 => subst h1; exact spinSq_annihilates_of_parity_inv xor4Moments 1 (hSpinInv 1) m
        | inr hR2 =>
          cases hR2 with
          | inl h2 => subst h2; exact spinSq_annihilates_of_parity_inv xor4Moments 2 (hSpinInv 2) m
          | inr hR3 =>
            cases hR3 with
            | inl h3 => subst h3; exact spinSq_annihilates_of_parity_inv xor4Moments 3 (hSpinInv 3) m
            | inr hR4 =>
              cases hR4 with
              | inl h4 =>
                subst h4
                have hfD : sosPolyDeg [(quadExp 4 0 1 2 3, (1 : Int)), (zeroExps 4, 1)] = 4 := rfl
                rw [hfD] at hDeg
                omega
              | inr hR5 =>
                cases hR5 with
                | inl h5 =>
                  subst h5
                  have hfD : sosPolyDeg [(pairExp 4 0 1, (1 : Int)), (zeroExps 4, -1)] = 2 := rfl
                  rw [hfD] at hDeg
                  have hm0 : sosPolyDeg m = 0 := by omega
                  exact deg0_mul_annihilates xor4Moments _ rfl m hm0
                | inr hR6 =>
                  cases hR6 with
                  | inl h6 =>
                    subst h6
                    have hfD : sosPolyDeg [(pairExp 4 2 3, (1 : Int)), (zeroExps 4, -1)] = 2 := rfl
                    rw [hfD] at hDeg
                    have hm0 : sosPolyDeg m = 0 := by omega
                    exact deg0_mul_annihilates xor4Moments _ rfl m hm0
                  | inr hNil => exact False.elim hNil

-- ----------------------------------------------------------------------------
-- Theorem 12: `K_4` Odd-Charge 3-Regular Tseitin Sharp Degree-2 vs. Degree-4 Threshold
-- ----------------------------------------------------------------------------

private def f6_0 : Fin 6 := mkFinLit 0 5
private def f6_1 : Fin 6 := mkFinLit 1 4
private def f6_2 : Fin 6 := mkFinLit 2 3
private def f6_3 : Fin 6 := mkFinLit 3 2
private def f6_4 : Fin 6 := mkFinLit 4 1
private def f6_5 : Fin 6 := mkFinLit 5 0

private def deg1Basis6 : Fin 7 → Exps 6 :=
  fun u =>
    match u.1 with
    | 0 => zeroExps 6
    | 1 => varExp 6 0 1
    | 2 => varExp 6 1 1
    | 3 => varExp 6 2 1
    | 4 => varExp 6 3 1
    | 5 => varExp 6 4 1
    | _ => varExp 6 5 1

private def parityMask6 (e : Exps 6) : Nat :=
  (match isOddNat (e f6_0) with | true => 1 | false => 0) +
  (match isOddNat (e f6_1) with | true => 2 | false => 0) +
  (match isOddNat (e f6_2) with | true => 4 | false => 0) +
  (match isOddNat (e f6_3) with | true => 8 | false => 0) +
  (match isOddNat (e f6_4) with | true => 16 | false => 0) +
  (match isOddNat (e f6_5) with | true => 32 | false => 0)

/-- Synthesized correlated degree-2 moment functional on `K_4` (`E[1]=4, E[s0*s5]=1, E[s_e^2]=4`),
    certified by `7×7` integer `LDL^T` with `sCong = 4, D = [16, 1, 16, 16, 16, 16, 15]`. -/
private def k4CorrelatedDeg2Moments (e : Exps 6) : Int :=
  match parityMask6 e with
  | 0 => 4
  | 33 => 1
  | _ => 0

private def k4CorrelatedFactorL : Fin 7 → Fin 7 → Int :=
  fun i a =>
    match i.1, a.1 with
    | 0, 0 => 1
    | 1, 1 => 4
    | 2, 2 => 1
    | 3, 3 => 1
    | 4, 4 => 1
    | 5, 5 => 1
    | 6, 1 => 1
    | 6, 6 => 1
    | _, _ => 0

private def k4CorrelatedPivotsD : Fin 7 → Int :=
  fun a =>
    match a.1 with
    | 0 => 16
    | 1 => 1
    | 2 => 16
    | 3 => 16
    | 4 => 16
    | 5 => 16
    | _ => 15

private theorem k4_deg2_ldlt_valid :
    validGramLDLTBool k4CorrelatedDeg2Moments deg1Basis6 4 k4CorrelatedFactorL k4CorrelatedPivotsD = true :=
  rfl

-- Explicit 7-basis expansion for degree-<=1 polynomials in 6 variables (0 case-explosion!)
private theorem exps6_eq_of_vals {e1 e2 : Exps 6}
    (h0 : e1 f6_0 = e2 f6_0) (h1 : e1 f6_1 = e2 f6_1) (h2 : e1 f6_2 = e2 f6_2)
    (h3 : e1 f6_3 = e2 f6_3) (h4 : e1 f6_4 = e2 f6_4) (h5 : e1 f6_5 = e2 f6_5) :
    e1 = e2 := by
  funext i
  match i with
  | ⟨0, hi⟩ => have hc : (⟨0, hi⟩ : Fin 6) = f6_0 := Fin.ext rfl; rw [hc]; exact h0
  | ⟨1, hi⟩ => have hc : (⟨1, hi⟩ : Fin 6) = f6_1 := Fin.ext rfl; rw [hc]; exact h1
  | ⟨2, hi⟩ => have hc : (⟨2, hi⟩ : Fin 6) = f6_2 := Fin.ext rfl; rw [hc]; exact h2
  | ⟨3, hi⟩ => have hc : (⟨3, hi⟩ : Fin 6) = f6_3 := Fin.ext rfl; rw [hc]; exact h3
  | ⟨4, hi⟩ => have hc : (⟨4, hi⟩ : Fin 6) = f6_4 := Fin.ext rfl; rw [hc]; exact h4
  | ⟨5, hi⟩ => have hc : (⟨5, hi⟩ : Fin 6) = f6_5 := Fin.ext rfl; rw [hc]; exact h5
  | ⟨k + 6, hi⟩ => omega

private theorem exps6_deg_le1_mem_basis {e : Exps 6} (h : expsDeg e ≤ 1) :
    ∃ u : Fin 7, e = deg1Basis6 u := by
  change e f6_0 + (e f6_1 + (e f6_2 + (e f6_3 + (e f6_4 + (e f6_5 + 0))))) ≤ 1 at h
  cases h0 : e f6_0 with
  | succ k0 =>
    rw [h0] at h
    have hk0 : k0 = 0 := by omega
    subst hk0
    refine ⟨mkFinLit 1 5, exps6_eq_of_vals h0
      (by change e f6_1 = 0; omega) (by change e f6_2 = 0; omega)
      (by change e f6_3 = 0; omega) (by change e f6_4 = 0; omega) (by change e f6_5 = 0; omega)⟩
  | zero =>
    rw [h0] at h
    cases h1 : e f6_1 with
    | succ k1 =>
      rw [h1] at h
      have hk1 : k1 = 0 := by omega
      subst hk1
      refine ⟨mkFinLit 2 4, exps6_eq_of_vals h0 h1
        (by change e f6_2 = 0; omega) (by change e f6_3 = 0; omega)
        (by change e f6_4 = 0; omega) (by change e f6_5 = 0; omega)⟩
    | zero =>
      rw [h1] at h
      cases h2 : e f6_2 with
      | succ k2 =>
        rw [h2] at h
        have hk2 : k2 = 0 := by omega
        subst hk2
        refine ⟨mkFinLit 3 3, exps6_eq_of_vals h0 h1 h2
          (by change e f6_3 = 0; omega) (by change e f6_4 = 0; omega) (by change e f6_5 = 0; omega)⟩
      | zero =>
        rw [h2] at h
        cases h3 : e f6_3 with
        | succ k3 =>
          rw [h3] at h
          have hk3 : k3 = 0 := by omega
          subst hk3
          refine ⟨mkFinLit 4 2, exps6_eq_of_vals h0 h1 h2 h3
            (by change e f6_4 = 0; omega) (by change e f6_5 = 0; omega)⟩
        | zero =>
          rw [h3] at h
          cases h4 : e f6_4 with
          | succ k4 =>
            rw [h4] at h
            have hk4 : k4 = 0 := by omega
            subst hk4
            refine ⟨mkFinLit 5 1, exps6_eq_of_vals h0 h1 h2 h3 h4 (by change e f6_5 = 0; omega)⟩
          | zero =>
            rw [h4] at h
            cases h5 : e f6_5 with
            | succ k5 =>
              rw [h5] at h
              have hk5 : k5 = 0 := by omega
              subst hk5
              refine ⟨mkFinLit 6 0, exps6_eq_of_vals h0 h1 h2 h3 h4 h5⟩
            | zero =>
              refine ⟨mkFinLit 0 6, exps6_eq_of_vals h0 h1 h2 h3 h4 h5⟩

private theorem deg1Basis6_unique (u w : Fin 7) (hEq : expsEq (deg1Basis6 u) (deg1Basis6 w) = true) :
    u = w := by
  have hCheck : listAll (fun a : Fin 7 =>
      listAll (fun b : Fin 7 =>
        !(expsEq (deg1Basis6 a) (deg1Basis6 b)) || Nat.beq a.1 b.1) (allFin 7)) (allFin 7) = true := rfl
  have h1 := listAll_elim hCheck u (mem_allFin u)
  have h2 := listAll_elim h1 w (mem_allFin w)
  rw [hEq] at h2
  exact Fin.ext (nat_beq_eq h2)

private theorem poly_eq_on_deg1Basis6 (q : SoSPoly 6) (hq : sosPolyDeg q ≤ 1) :
    let qCoeffs : Fin 7 → Int := fun u => coeffAt q (deg1Basis6 u)
    evalFunctional k4CorrelatedDeg2Moments (sosPolyMul q q) =
      evalFunctional k4CorrelatedDeg2Moments
        (sosPolyMul (basisPoly deg1Basis6 qCoeffs) (basisPoly deg1Basis6 qCoeffs)) := by
  intro qCoeffs
  have hLeftExpand : ∀ (P Q : SoSPoly 6), sosPolyDeg P ≤ 1 →
      evalFunctional k4CorrelatedDeg2Moments (sosPolyMul P Q) =
        sumFinInt 7 (fun u => coeffAt P (deg1Basis6 u) *
          evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 u) 1 Q)) := by
    intro P Q
    induction P with
    | nil =>
      intro _
      dsimp [sosPolyMul, evalFunctional, sumFinInt]
      have hZ : ∀ (xs : List (Fin 7)),
          sumListInt (listMap (fun u : Fin 7 =>
            0 * evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 u) 1 Q)) xs) = 0 := by
        intro xs
        induction xs with
        | nil => rfl
        | cons _ rs ihX =>
          dsimp [listMap, sumListInt]
          rw [Int.zero_mul, Int.zero_add, ihX]
      exact (hZ (allFin 7)).symm
    | cons hd ts ih =>
      rcases hd with ⟨e, c⟩
      intro hDegP
      unfold sosPolyDeg at hDegP
      have heDeg : expsDeg e ≤ 1 := Nat.le_trans (natMax_ge_left _ _) hDegP
      have htsDeg : sosPolyDeg ts ≤ 1 := Nat.le_trans (natMax_ge_right _ _) hDegP
      rcases exps6_deg_le1_mem_basis heDeg with ⟨u0, rfl⟩
      dsimp [sosPolyMul]
      rw [evalFunctional_append, evalFunctional_mulTerm_scale, ih htsDeg]
      unfold sumFinInt
      have hSplit :
          listMap (fun u : Fin 7 => coeffAt ((deg1Basis6 u0, c) :: ts) (deg1Basis6 u) *
            evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 u) 1 Q)) (allFin 7) =
          listMap (fun u : Fin 7 =>
            (match expsEq (deg1Basis6 u0) (deg1Basis6 u) with | true => c | false => 0) *
              evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 u) 1 Q) +
            coeffAt ts (deg1Basis6 u) *
              evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 u) 1 Q)) (allFin 7) := by
        have hFun :
            (fun u : Fin 7 => coeffAt ((deg1Basis6 u0, c) :: ts) (deg1Basis6 u) *
              evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 u) 1 Q)) =
            (fun u : Fin 7 =>
              (match expsEq (deg1Basis6 u0) (deg1Basis6 u) with | true => c | false => 0) *
                evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 u) 1 Q) +
              coeffAt ts (deg1Basis6 u) *
                evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 u) 1 Q)) := by
          funext u
          change ((match expsEq (deg1Basis6 u0) (deg1Basis6 u) with | true => c | false => 0) +
              coeffAt ts (deg1Basis6 u)) *
            evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 u) 1 Q) =
            (match expsEq (deg1Basis6 u0) (deg1Basis6 u) with | true => c | false => 0) *
              evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 u) 1 Q) +
            coeffAt ts (deg1Basis6 u) *
              evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 u) 1 Q)
          rw [Int.add_mul]
        rw [hFun]
      rw [hSplit, sumListInt_map_add]
      have hOneHit :
          sumListInt (listMap (fun u : Fin 7 =>
            (match expsEq (deg1Basis6 u0) (deg1Basis6 u) with | true => c | false => 0) *
              evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 u) 1 Q)) (allFin 7)) =
            c * evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 u0) 1 Q) := by
        let g := fun u : Fin 7 => evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 u) 1 Q)
        change sumListInt (listMap (fun u : Fin 7 =>
          (match expsEq (deg1Basis6 u0) (deg1Basis6 u) with | true => c | false => 0) * g u) (allFin 7)) =
          c * g u0
        match u0 with
        | ⟨0, h⟩ =>
          have hc : (⟨0, h⟩ : Fin 7) = mkFinLit 0 6 := Fin.ext rfl; rw [hc]
          change c * g (mkFinLit 0 6) + (0 * g (mkFinLit 1 5) + (0 * g (mkFinLit 2 4) + (0 * g (mkFinLit 3 3) + (0 * g (mkFinLit 4 2) + (0 * g (mkFinLit 5 1) + (0 * g (mkFinLit 6 0) + 0)))))) = c * g (mkFinLit 0 6)
          simp only [Int.zero_mul, Int.add_zero]
        | ⟨1, h⟩ =>
          have hc : (⟨1, h⟩ : Fin 7) = mkFinLit 1 5 := Fin.ext rfl; rw [hc]
          change 0 * g (mkFinLit 0 6) + (c * g (mkFinLit 1 5) + (0 * g (mkFinLit 2 4) + (0 * g (mkFinLit 3 3) + (0 * g (mkFinLit 4 2) + (0 * g (mkFinLit 5 1) + (0 * g (mkFinLit 6 0) + 0)))))) = c * g (mkFinLit 1 5)
          simp only [Int.zero_mul, Int.zero_add, Int.add_zero]
        | ⟨2, h⟩ =>
          have hc : (⟨2, h⟩ : Fin 7) = mkFinLit 2 4 := Fin.ext rfl; rw [hc]
          change 0 * g (mkFinLit 0 6) + (0 * g (mkFinLit 1 5) + (c * g (mkFinLit 2 4) + (0 * g (mkFinLit 3 3) + (0 * g (mkFinLit 4 2) + (0 * g (mkFinLit 5 1) + (0 * g (mkFinLit 6 0) + 0)))))) = c * g (mkFinLit 2 4)
          simp only [Int.zero_mul, Int.zero_add, Int.add_zero]
        | ⟨3, h⟩ =>
          have hc : (⟨3, h⟩ : Fin 7) = mkFinLit 3 3 := Fin.ext rfl; rw [hc]
          change 0 * g (mkFinLit 0 6) + (0 * g (mkFinLit 1 5) + (0 * g (mkFinLit 2 4) + (c * g (mkFinLit 3 3) + (0 * g (mkFinLit 4 2) + (0 * g (mkFinLit 5 1) + (0 * g (mkFinLit 6 0) + 0)))))) = c * g (mkFinLit 3 3)
          simp only [Int.zero_mul, Int.zero_add, Int.add_zero]
        | ⟨4, h⟩ =>
          have hc : (⟨4, h⟩ : Fin 7) = mkFinLit 4 2 := Fin.ext rfl; rw [hc]
          change 0 * g (mkFinLit 0 6) + (0 * g (mkFinLit 1 5) + (0 * g (mkFinLit 2 4) + (0 * g (mkFinLit 3 3) + (c * g (mkFinLit 4 2) + (0 * g (mkFinLit 5 1) + (0 * g (mkFinLit 6 0) + 0)))))) = c * g (mkFinLit 4 2)
          simp only [Int.zero_mul, Int.zero_add, Int.add_zero]
        | ⟨5, h⟩ =>
          have hc : (⟨5, h⟩ : Fin 7) = mkFinLit 5 1 := Fin.ext rfl; rw [hc]
          change 0 * g (mkFinLit 0 6) + (0 * g (mkFinLit 1 5) + (0 * g (mkFinLit 2 4) + (0 * g (mkFinLit 3 3) + (0 * g (mkFinLit 4 2) + (c * g (mkFinLit 5 1) + (0 * g (mkFinLit 6 0) + 0)))))) = c * g (mkFinLit 5 1)
          simp only [Int.zero_mul, Int.zero_add, Int.add_zero]
        | ⟨6, h⟩ =>
          have hc : (⟨6, h⟩ : Fin 7) = mkFinLit 6 0 := Fin.ext rfl; rw [hc]
          change 0 * g (mkFinLit 0 6) + (0 * g (mkFinLit 1 5) + (0 * g (mkFinLit 2 4) + (0 * g (mkFinLit 3 3) + (0 * g (mkFinLit 4 2) + (0 * g (mkFinLit 5 1) + (c * g (mkFinLit 6 0) + 0)))))) = c * g (mkFinLit 6 0)
          simp only [Int.zero_mul, Int.zero_add, Int.add_zero]
        | ⟨k + 7, h⟩ => omega
      rw [hOneHit, Int.add_comm]
  have hSymmTerm : ∀ (e1 : Exps 6) (Q : SoSPoly 6),
      evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm e1 1 Q) =
        evalFunctional k4CorrelatedDeg2Moments (sosPolyMul Q [(e1, 1)]) := by
    intro e1 Q
    induction Q with
    | nil => rfl
    | cons t rest ih =>
      rcases t with ⟨e2, c2⟩
      dsimp [sosPolyMulTerm, sosPolyMul, evalFunctional]
      rw [Int.one_mul, Int.mul_one, addExps_comm e1 e2, ih]
  have hBasisDeg : sosPolyDeg (basisPoly deg1Basis6 qCoeffs) ≤ 1 := by
    have hVal : sosPolyDeg (basisPoly deg1Basis6 qCoeffs) = 1 := rfl
    rw [hVal]
    exact Nat.le_refl 1
  have hBasisCoeff : ∀ u : Fin 7, coeffAt (basisPoly deg1Basis6 qCoeffs) (deg1Basis6 u) = qCoeffs u := by
    intro u
    match u with
    | ⟨0, h⟩ =>
      have hc : (⟨0, h⟩ : Fin 7) = mkFinLit 0 6 := Fin.ext rfl; rw [hc]
      change qCoeffs (mkFinLit 0 6) + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))) = qCoeffs (mkFinLit 0 6); omega
    | ⟨1, h⟩ =>
      have hc : (⟨1, h⟩ : Fin 7) = mkFinLit 1 5 := Fin.ext rfl; rw [hc]
      change 0 + (qCoeffs (mkFinLit 1 5) + (0 + (0 + (0 + (0 + (0 + 0)))))) = qCoeffs (mkFinLit 1 5); omega
    | ⟨2, h⟩ =>
      have hc : (⟨2, h⟩ : Fin 7) = mkFinLit 2 4 := Fin.ext rfl; rw [hc]
      change 0 + (0 + (qCoeffs (mkFinLit 2 4) + (0 + (0 + (0 + (0 + 0)))))) = qCoeffs (mkFinLit 2 4); omega
    | ⟨3, h⟩ =>
      have hc : (⟨3, h⟩ : Fin 7) = mkFinLit 3 3 := Fin.ext rfl; rw [hc]
      change 0 + (0 + (0 + (qCoeffs (mkFinLit 3 3) + (0 + (0 + (0 + 0)))))) = qCoeffs (mkFinLit 3 3); omega
    | ⟨4, h⟩ =>
      have hc : (⟨4, h⟩ : Fin 7) = mkFinLit 4 2 := Fin.ext rfl; rw [hc]
      change 0 + (0 + (0 + (0 + (qCoeffs (mkFinLit 4 2) + (0 + (0 + 0)))))) = qCoeffs (mkFinLit 4 2); omega
    | ⟨5, h⟩ =>
      have hc : (⟨5, h⟩ : Fin 7) = mkFinLit 5 1 := Fin.ext rfl; rw [hc]
      change 0 + (0 + (0 + (0 + (0 + (qCoeffs (mkFinLit 5 1) + (0 + 0)))))) = qCoeffs (mkFinLit 5 1); omega
    | ⟨6, h⟩ =>
      have hc : (⟨6, h⟩ : Fin 7) = mkFinLit 6 0 := Fin.ext rfl; rw [hc]
      change 0 + (0 + (0 + (0 + (0 + (0 + (qCoeffs (mkFinLit 6 0) + 0)))))) = qCoeffs (mkFinLit 6 0); omega
    | ⟨k + 7, h⟩ => omega
  rw [hLeftExpand q q hq, hLeftExpand (basisPoly deg1Basis6 qCoeffs) (basisPoly deg1Basis6 qCoeffs) hBasisDeg]
  have hFunEq :
      (fun u : Fin 7 =>
        coeffAt q (deg1Basis6 u) *
          evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 u) 1 q)) =
      (fun u : Fin 7 =>
        coeffAt (basisPoly deg1Basis6 qCoeffs) (deg1Basis6 u) *
          evalFunctional k4CorrelatedDeg2Moments
            (sosPolyMulTerm (deg1Basis6 u) 1 (basisPoly deg1Basis6 qCoeffs))) := by
    funext u
    rw [hBasisCoeff u,
        hSymmTerm (deg1Basis6 u) q,
        hSymmTerm (deg1Basis6 u) (basisPoly deg1Basis6 qCoeffs),
        hLeftExpand q [(deg1Basis6 u, 1)] hq,
        hLeftExpand (basisPoly deg1Basis6 qCoeffs) [(deg1Basis6 u, 1)] hBasisDeg]
    have hIn :
        (fun w : Fin 7 =>
          coeffAt q (deg1Basis6 w) *
            evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 w) 1 [(deg1Basis6 u, 1)])) =
        (fun w : Fin 7 =>
          coeffAt (basisPoly deg1Basis6 qCoeffs) (deg1Basis6 w) *
            evalFunctional k4CorrelatedDeg2Moments (sosPolyMulTerm (deg1Basis6 w) 1 [(deg1Basis6 u, 1)])) := by
      funext w
      rw [hBasisCoeff w]
    rw [hIn]
  rw [hFunEq]

private def k4ExplicitDeg4Refutation : SoSRefutation 4 k4BalancedSplitAxioms where
  refScale := 2
  refScalePos := by decide
  squares := []
  squaresValid := fun _ h => False.elim h
  idealTerms :=
    [ ([(pairExp 6 1 2, -1)], [(pairExp 6 1 2, 1), (varExp 6 0 1, 1)])
    , ([(pairExp 6 1 2, 1)],  [(pairExp 6 3 4, 1), (varExp 6 0 1, 1)])
    , ([(pairExp 6 2 4, -1)], [(pairExp 6 1 3, 1), (varExp 6 5 1, 1)])
    , ([(varExp 6 2 1, 1)],   [(pairExp 6 4 5, 1), (varExp 6 2 1, -1)])
    , ([(varExp 6 2 2, 1)],   [(varExp 6 1 2, 1), (zeroExps 6, -1)])
    , ([(zeroExps 6, 2)],     [(varExp 6 2 2, 1), (zeroExps 6, -1)])
    ]
  idealValid := by
    intro mf hIn
    cases hIn with
    | inl h0 =>
      subst h0
      refine ⟨?_, by decide⟩
      -- index 8 in k4BalancedSplitAxioms (6 spin squares + 3rd of vertex 0)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    | inr hR1 =>
      cases hR1 with
      | inl h1 =>
        subst h1
        refine ⟨?_, by decide⟩
        -- index 11 (6 spin squares + 6th split)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      | inr hR2 =>
        cases hR2 with
        | inl h2 =>
          subst h2
          refine ⟨?_, by decide⟩
          -- index 12 (6 spin squares + 7th split)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
        | inr hR3 =>
          cases hR3 with
          | inl h3 =>
            subst h3
            refine ⟨?_, by decide⟩
            -- index 17 (last element of k4BalancedSplitAxioms)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
          | inr hR4 =>
            cases hR4 with
            | inl h4 =>
              subst h4
              refine ⟨?_, by decide⟩
              -- spin square 1 (index 1)
              exact Or.inr (Or.inl rfl)
            | inr hR5 =>
              cases hR5 with
              | inl h5 =>
                subst h5
                refine ⟨?_, by decide⟩
                -- spin square 2 (index 2)
                exact Or.inr (Or.inr (Or.inl rfl))
              | inr hNil => exact False.elim hNil
  refutationEq := by
    intro m
    dsimp [expandSquares, expandIdeal, sosPolyMul, sosPolyMulTerm, coeffAt]
    let eSq12 : Exps 6 := addExps (varExp 6 1 2) (varExp 6 2 2)
    have h1 : addExps (pairExp 6 1 2) (pairExp 6 1 2) = eSq12 := by
      funext i; unfold eSq12 pairExp addExps varExp
      cases Nat.beq i.1 1 <;> cases Nat.beq i.1 2 <;> rfl
    have h2 : addExps (pairExp 6 1 2) (varExp 6 0 1) = tripleExp 6 0 1 2 := by
      funext i; unfold tripleExp pairExp addExps varExp
      cases Nat.beq i.1 0 <;> cases Nat.beq i.1 1 <;> cases Nat.beq i.1 2 <;> rfl
    have h3 : addExps (pairExp 6 1 2) (pairExp 6 3 4) = quadExp 6 1 2 3 4 := by
      funext i; unfold quadExp pairExp addExps varExp; rfl
    have h4 : addExps (pairExp 6 2 4) (pairExp 6 1 3) = quadExp 6 1 2 3 4 := by
      funext i; unfold quadExp pairExp addExps varExp
      cases Nat.beq i.1 1 <;> cases Nat.beq i.1 2 <;> cases Nat.beq i.1 3 <;> cases Nat.beq i.1 4 <;> rfl
    have h5 : addExps (pairExp 6 2 4) (varExp 6 5 1) = tripleExp 6 2 4 5 := by
      funext i; unfold tripleExp pairExp addExps varExp; rfl
    have h6 : addExps (varExp 6 2 1) (pairExp 6 4 5) = tripleExp 6 2 4 5 := by
      funext i; unfold tripleExp pairExp addExps varExp
      cases Nat.beq i.1 2 <;> cases Nat.beq i.1 4 <;> cases Nat.beq i.1 5 <;> rfl
    have h7 : addExps (varExp 6 2 1) (varExp 6 2 1) = varExp 6 2 2 := by
      funext i; unfold addExps varExp; cases Nat.beq i.1 2 <;> rfl
    have h8 : addExps (varExp 6 2 2) (varExp 6 1 2) = eSq12 := by
      funext i; unfold eSq12 addExps; exact Nat.add_comm _ _
    have h9 : addExps (varExp 6 2 2) (zeroExps 6) = varExp 6 2 2 := addExps_zero_right _
    have h10 : addExps (zeroExps 6) (varExp 6 2 2) = varExp 6 2 2 := addExps_zero_left _
    have h11 : addExps (zeroExps 6) (zeroExps 6) = zeroExps 6 := addExps_zero_left _
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    cases expsEq eSq12 m <;>
      cases expsEq (tripleExp 6 0 1 2) m <;>
      cases expsEq (quadExp 6 1 2 3 4) m <;>
      cases expsEq (tripleExp 6 2 4 5) m <;>
      cases expsEq (varExp 6 2 2) m <;>
      cases expsEq (zeroExps 6) m <;> rfl

theorem k4_tseitin_degree2_unprovable_vs_degree4_refuted_sharp_threshold :
    (∀ x : Fin 6 → Bool, ¬ satisfiesF2System k4F2System x) ∧
    (SoSRefutation 2 k4BalancedSplitAxioms → False) ∧
    Nonempty (SoSRefutation 4 k4BalancedSplitAxioms) := by
  refine ⟨?_, ?_, ⟨k4ExplicitDeg4Refutation⟩⟩
  · exact f2_parity_sum_refutes_odd_charge_tseitin.1 k4F2System k4F2System rfl
  · apply pseudoExpect_blocks_core 2 k4BalancedSplitAxioms k4CorrelatedDeg2Moments
    · decide
    · intro q hq2
      have hq1 : sosPolyDeg q ≤ 1 := by omega
      rw [poly_eq_on_deg1Basis6 q hq1]
      exact gram_ldlt_nonneg_core k4CorrelatedDeg2Moments deg1Basis6 4
        k4CorrelatedFactorL k4CorrelatedPivotsD (validGramLDLT_of_bool k4_deg2_ldlt_valid) _
    · intro m f hfIn hDeg
      have hSpinInv : ∀ idx : Nat, ∀ em : Exps 6,
          k4CorrelatedDeg2Moments (addExps em (varExp 6 idx 2)) = k4CorrelatedDeg2Moments em := by
        intro idx em
        unfold k4CorrelatedDeg2Moments parityMask6
        rw [isOddNat_add_varExp2, isOddNat_add_varExp2, isOddNat_add_varExp2,
            isOddNat_add_varExp2, isOddNat_add_varExp2, isOddNat_add_varExp2]
      have hDeg2Ax : ∀ (ax : SoSPoly 6),
          sosPolyDeg ax = 2 →
          evalFunctional k4CorrelatedDeg2Moments ax = 0 →
          sosPolyDeg m + sosPolyDeg ax ≤ 2 →
          evalFunctional k4CorrelatedDeg2Moments (sosPolyMul m ax) = 0 := by
        intro ax hAxD hAxZ hSum
        rw [hAxD] at hSum
        have hm0 : sosPolyDeg m = 0 := by omega
        exact deg0_mul_annihilates k4CorrelatedDeg2Moments ax hAxZ m hm0
      cases hfIn with
      | inl h0 => subst h0; exact spinSq_annihilates_of_parity_inv _ 0 (hSpinInv 0) m
      | inr h1 =>
        cases h1 with
        | inl h => subst h; exact spinSq_annihilates_of_parity_inv _ 1 (hSpinInv 1) m
        | inr h2 =>
          cases h2 with
          | inl h => subst h; exact spinSq_annihilates_of_parity_inv _ 2 (hSpinInv 2) m
          | inr h3 =>
            cases h3 with
            | inl h => subst h; exact spinSq_annihilates_of_parity_inv _ 3 (hSpinInv 3) m
            | inr h4 =>
              cases h4 with
              | inl h => subst h; exact spinSq_annihilates_of_parity_inv _ 4 (hSpinInv 4) m
              | inr h5 =>
                cases h5 with
                | inl h => subst h; exact spinSq_annihilates_of_parity_inv _ 5 (hSpinInv 5) m
                | inr h6 =>
                  cases h6 with
                  | inl h => subst h; exact hDeg2Ax _ rfl rfl hDeg
                  | inr h7 =>
                    cases h7 with
                    | inl h => subst h; exact hDeg2Ax _ rfl rfl hDeg
                    | inr h8 =>
                      cases h8 with
                      | inl h => subst h; exact hDeg2Ax _ rfl rfl hDeg
                      | inr h9 =>
                        cases h9 with
                        | inl h => subst h; exact hDeg2Ax _ rfl rfl hDeg
                        | inr h10 =>
                          cases h10 with
                          | inl h => subst h; exact hDeg2Ax _ rfl rfl hDeg
                          | inr h11 =>
                            cases h11 with
                            | inl h => subst h; exact hDeg2Ax _ rfl rfl hDeg
                            | inr h12 =>
                              cases h12 with
                              | inl h => subst h; exact hDeg2Ax _ rfl rfl hDeg
                              | inr h13 =>
                                cases h13 with
                                | inl h => subst h; exact hDeg2Ax _ rfl rfl hDeg
                                | inr h14 =>
                                  cases h14 with
                                  | inl h => subst h; exact hDeg2Ax _ rfl rfl hDeg
                                  | inr h15 =>
                                    cases h15 with
                                    | inl h => subst h; exact hDeg2Ax _ rfl rfl hDeg
                                    | inr h16 =>
                                      cases h16 with
                                      | inl h => subst h; exact hDeg2Ax _ rfl rfl hDeg
                                      | inr h17 =>
                                        cases h17 with
                                        | inl h => subst h; exact hDeg2Ax _ rfl rfl hDeg
                                        | inr hNil => exact False.elim hNil

-- ----------------------------------------------------------------------------
-- Theorem 13: All-Odd-Charge 4-Regular `K_5` Tseitin Degree-4 SoS Impossibility
-- (`66 -> 41` Facial-Reduced 1-Hot Signed Vertex-Star Isometry, Quartered WHNF!)
-- ----------------------------------------------------------------------------

private def f10_0 : Fin 10 := mkFinLit 0 9
private def f10_1 : Fin 10 := mkFinLit 1 8
private def f10_2 : Fin 10 := mkFinLit 2 7
private def f10_3 : Fin 10 := mkFinLit 3 6
private def f10_4 : Fin 10 := mkFinLit 4 5
private def f10_5 : Fin 10 := mkFinLit 5 4
private def f10_6 : Fin 10 := mkFinLit 6 3
private def f10_7 : Fin 10 := mkFinLit 7 2
private def f10_8 : Fin 10 := mkFinLit 8 1
private def f10_9 : Fin 10 := mkFinLit 9 0

private def parityMask10 (e : Exps 10) : Nat :=
  (match isOddNat (e f10_0) with | true => 1 | false => 0) +
  (match isOddNat (e f10_1) with | true => 2 | false => 0) +
  (match isOddNat (e f10_2) with | true => 4 | false => 0) +
  (match isOddNat (e f10_3) with | true => 8 | false => 0) +
  (match isOddNat (e f10_4) with | true => 16 | false => 0) +
  (match isOddNat (e f10_5) with | true => 32 | false => 0) +
  (match isOddNat (e f10_6) with | true => 64 | false => 0) +
  (match isOddNat (e f10_7) with | true => 128 | false => 0) +
  (match isOddNat (e f10_8) with | true => 256 | false => 0) +
  (match isOddNat (e f10_9) with | true => 512 | false => 0)

private def k5StarMomentByMask : Nat → Int
  | 0 => 1
  | 15 => -1
  | 113 => -1
  | 402 => -1
  | 676 => -1
  | 840 => -1
  | _ => 0

private def k5Deg4Moments (e : Exps 10) : Int :=
  k5StarMomentByMask (parityMask10 e)

private def k5SlotRaw : Nat → Nat
  | 0 => 0
  | 1 => 1 | 2 => 2 | 4 => 3 | 8 => 4 | 16 => 5
  | 32 => 6 | 64 => 7 | 128 => 8 | 256 => 9 | 512 => 10
  -- 15 complementary vertex-star pairs (slots 11..25)
  | 3 => 11   | 12 => 11
  | 5 => 12   | 10 => 12
  | 9 => 13   | 6 => 13
  | 17 => 14  | 96 => 14
  | 33 => 15  | 80 => 15
  | 65 => 16  | 48 => 16
  | 18 => 17  | 384 => 17
  | 130 => 18 | 272 => 18
  | 258 => 19 | 144 => 19
  | 36 => 20  | 640 => 20
  | 132 => 21 | 544 => 21
  | 516 => 22 | 160 => 22
  | 72 => 23  | 768 => 23
  | 264 => 24 | 576 => 24
  | 520 => 25 | 320 => 25
  -- 15 disjoint-edge matchings (slots 26..40)
  | 129 => 26 | 257 => 27 | 513 => 28
  | 34 => 29  | 66 => 30  | 514 => 31
  | 20 => 32  | 68 => 33  | 260 => 34
  | 24 => 35  | 40 => 36  | 136 => 37
  | 528 => 38 | 288 => 39 | 192 => 40
  | _ => 41

private def natBleLocal : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natBleLocal a b

private theorem natBleLocal_succ_lt : ∀ (a b : Nat), natBleLocal (a + 1) b = true → a < b
  | 0, 0, h => Bool.noConfusion h
  | 0, _ + 1, _ => Nat.zero_lt_succ _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_lt_succ (natBleLocal_succ_lt a b h)

private def k5Slot (m : Nat) : Nat :=
  let s := k5SlotRaw m
  match natBleLocal (s + 1) 42 with
  | true => s
  | false => 41

private def k5Sign : Nat → Int
  | 12 => -1  | 10 => -1  | 6 => -1
  | 96 => -1  | 80 => -1  | 48 => -1
  | 384 => -1 | 272 => -1 | 144 => -1
  | 640 => -1 | 544 => -1 | 160 => -1
  | 768 => -1 | 576 => -1 | 320 => -1
  | _ => 1

private theorem k5Slot_lt42 (m : Nat) : k5Slot m < 42 := by
  unfold k5Slot
  dsimp
  cases h : natBleLocal (k5SlotRaw m + 1) 42 with
  | true => exact natBleLocal_succ_lt (k5SlotRaw m) 42 h
  | false => exact Nat.lt_succ_self 41

-- 10-bit Boolean vector representation of weight <= 2 masks (`1 + 10 + 45 = 56` masks)
private def Bool10 := Fin 10 → Bool

private def parityVec10 (e : Exps 10) : Bool10 :=
  fun i => isOddNat (e i)

private def maskOfBool10 (b : Bool10) : Nat :=
  (match b f10_0 with | true => 1 | false => 0) +
  (match b f10_1 with | true => 2 | false => 0) +
  (match b f10_2 with | true => 4 | false => 0) +
  (match b f10_3 with | true => 8 | false => 0) +
  (match b f10_4 with | true => 16 | false => 0) +
  (match b f10_5 with | true => 32 | false => 0) +
  (match b f10_6 with | true => 64 | false => 0) +
  (match b f10_7 with | true => 128 | false => 0) +
  (match b f10_8 with | true => 256 | false => 0) +
  (match b f10_9 with | true => 512 | false => 0)

private def xorBool10 (a b : Bool10) : Bool10 :=
  fun i => boolXor (a i) (b i)

private def zeroBool10 : Bool10 :=
  fun _ => false

private def oneHotBool10 (idx : Nat) : Bool10 :=
  fun i => Nat.beq i.1 idx

private def twoHotBool10 (i1 i2 : Nat) : Bool10 :=
  fun i => boolXor (Nat.beq i.1 i1) (Nat.beq i.1 i2)

-- Quartered into 4 compact lists of 14 masks each (`14 × 56 = 784` ops per chunk, `< 5ms` WHNF!)
private def sigs56_Q1 : List Bool10 :=
  [ zeroBool10
  , oneHotBool10 0, oneHotBool10 1, oneHotBool10 2, oneHotBool10 3, oneHotBool10 4
  , oneHotBool10 5, oneHotBool10 6, oneHotBool10 7, oneHotBool10 8, oneHotBool10 9
  , twoHotBool10 0 1, twoHotBool10 0 2, twoHotBool10 0 3
  ]

private def sigs56_Q2 : List Bool10 :=
  [ twoHotBool10 0 4, twoHotBool10 0 5, twoHotBool10 0 6, twoHotBool10 0 7, twoHotBool10 0 8, twoHotBool10 0 9
  , twoHotBool10 1 2, twoHotBool10 1 3, twoHotBool10 1 4, twoHotBool10 1 5
  , twoHotBool10 1 6, twoHotBool10 1 7, twoHotBool10 1 8, twoHotBool10 1 9
  ]

private def sigs56_Q3 : List Bool10 :=
  [ twoHotBool10 2 3, twoHotBool10 2 4, twoHotBool10 2 5, twoHotBool10 2 6, twoHotBool10 2 7, twoHotBool10 2 8, twoHotBool10 2 9
  , twoHotBool10 3 4, twoHotBool10 3 5, twoHotBool10 3 6, twoHotBool10 3 7, twoHotBool10 3 8, twoHotBool10 3 9
  , twoHotBool10 4 5
  ]

private def sigs56_Q4 : List Bool10 :=
  [ twoHotBool10 4 6, twoHotBool10 4 7, twoHotBool10 4 8, twoHotBool10 4 9
  , twoHotBool10 5 6, twoHotBool10 5 7, twoHotBool10 5 8, twoHotBool10 5 9
  , twoHotBool10 6 7, twoHotBool10 6 8, twoHotBool10 6 9
  , twoHotBool10 7 8, twoHotBool10 7 9
  , twoHotBool10 8 9
  ]

private def sigs56All : List Bool10 :=
  sigs56_Q1 ++ sigs56_Q2 ++ sigs56_Q3 ++ sigs56_Q4

private def k5DotPred (a b : Bool10) : Bool :=
  let ma := maskOfBool10 a
  let mb := maskOfBool10 b
  decide (k5StarMomentByMask (maskOfBool10 (xorBool10 a b)) =
    match Nat.beq (k5Slot ma) (k5Slot mb) with
    | true => k5Sign ma * k5Sign mb
    | false => 0)

private theorem k5_dot_q1 : listAll (fun a => listAll (k5DotPred a) sigs56All) sigs56_Q1 = true := rfl
private theorem k5_dot_q2 : listAll (fun a => listAll (k5DotPred a) sigs56All) sigs56_Q2 = true := rfl
private theorem k5_dot_q3 : listAll (fun a => listAll (k5DotPred a) sigs56All) sigs56_Q3 = true := rfl
private theorem k5_dot_q4 : listAll (fun a => listAll (k5DotPred a) sigs56All) sigs56_Q4 = true := rfl

private def k5Splits15 : List (Nat × Nat × Nat × Nat) :=
  [ (0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)
  , (0, 4, 5, 6), (0, 5, 4, 6), (0, 6, 4, 5)
  , (1, 4, 7, 8), (1, 7, 4, 8), (1, 8, 4, 7)
  , (2, 5, 7, 9), (2, 7, 5, 9), (2, 9, 5, 7)
  , (3, 6, 8, 9), (3, 8, 6, 9), (3, 9, 6, 8)
  ]

private def k5SplitKillPred (b : Bool10) (sp : Nat × Nat × Nat × Nat) : Bool :=
  let m1 := maskOfBool10 (xorBool10 b (twoHotBool10 sp.1 sp.2.1))
  let m2 := maskOfBool10 (xorBool10 b (twoHotBool10 sp.2.2.1 sp.2.2.2))
  decide (k5StarMomentByMask m1 + k5StarMomentByMask m2 = 0)

private theorem k5_split_kill_q1 :
    listAll (fun b => listAll (k5SplitKillPred b) k5Splits15) sigs56_Q1 = true := rfl
private theorem k5_split_kill_q2 :
    listAll (fun b => listAll (k5SplitKillPred b) k5Splits15) sigs56_Q2 = true := rfl
private theorem k5_split_kill_q3 :
    listAll (fun b => listAll (k5SplitKillPred b) k5Splits15) sigs56_Q3 = true := rfl
private theorem k5_split_kill_q4 :
    listAll (fun b => listAll (k5SplitKillPred b) k5Splits15) sigs56_Q4 = true := rfl

-- Prove cleanly (without 1024-case blowup!) that every `e : Exps 10` with `expsDeg e ≤ 2`
-- has `InList (parityVec10 e) sigs56All`!
private theorem mem_oneHot10_in_sigs56 (i : Fin 10) : InList (oneHotBool10 i.1) sigs56All := by
  have hCheck : listAll (fun u : Fin 10 =>
      listAny (fun s => listAll (fun k : Fin 10 => Bool.beq (oneHotBool10 u.1 k) (s k)) (allFin 10))
        sigs56_Q1) (allFin 10) = true := rfl
  have hAny := listAll_elim hCheck i (mem_allFin i)
  rcases listAny_elim hAny with ⟨s, hsIn, hEqAll⟩
  have hFunEq : oneHotBool10 i.1 = s := by
    funext k
    have hk := listAll_elim hEqAll k (mem_allFin k)
    cases h1 : oneHotBool10 i.1 k <;> cases h2 : s k
    · rfl
    · rw [h1, h2] at hk; exact Bool.noConfusion hk
    · rw [h1, h2] at hk; exact Bool.noConfusion hk
    · rfl
  rw [hFunEq]
  exact inList_append_iff.mpr (Or.inl (inList_append_iff.mpr (Or.inl (inList_append_iff.mpr (Or.inl hsIn)))))

private theorem mem_twoHot10_in_sigs56 (i j : Fin 10) : InList (twoHotBool10 i.1 j.1) sigs56All := by
  have hCheck : listAll (fun u : Fin 10 =>
      listAll (fun w : Fin 10 =>
        listAny (fun s => listAll (fun k : Fin 10 => Bool.beq (twoHotBool10 u.1 w.1 k) (s k)) (allFin 10))
          sigs56All) (allFin 10)) (allFin 10) = true := rfl
  have h1 := listAll_elim hCheck i (mem_allFin i)
  have h2 := listAll_elim h1 j (mem_allFin j)
  rcases listAny_elim h2 with ⟨s, hsIn, hEqAll⟩
  have hFunEq : twoHotBool10 i.1 j.1 = s := by
    funext k
    have hk := listAll_elim hEqAll k (mem_allFin k)
    cases h1 : twoHotBool10 i.1 j.1 k <;> cases h2 : s k
    · rfl
    · rw [h1, h2] at hk; exact Bool.noConfusion hk
    · rw [h1, h2] at hk; exact Bool.noConfusion hk
    · rfl
  rw [hFunEq]
  exact hsIn

private theorem allFin_unique (N : Nat) : UniqueList (allFin N) := by
  induction N with
  | zero => trivial
  | succ N ih =>
    unfold allFin
    refine ⟨?_, ?_⟩
    · intro y hy heq
      rcases inList_map_elim hy with ⟨u, _, hu⟩
      have hval : (0 : Nat) = u.1 + 1 := Eq.trans (congrArg Fin.val heq) (congrArg Fin.val hu).symm
      exact Nat.noConfusion hval
    · have hMapU : ∀ (xs : List (Fin N)), UniqueList xs →
          UniqueList (listMap (fun i : Fin N => (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (N + 1))) xs) := by
        intro xs
        induction xs with
        | nil => intro _; trivial
        | cons a rs ihX =>
          intro hU
          rcases hU with ⟨hH, hT⟩
          refine ⟨?_, ihX hT⟩
          intro y hy heq
          rcases inList_map_elim hy with ⟨b, hb, hfb⟩
          have hab : a = b := Fin.ext (Nat.succ.inj (congrArg Fin.val (Eq.trans heq hfb.symm)))
          exact hH b hb hab
      exact hMapU (allFin N) ih

private theorem active_coords_le2_unique (e : Exps 10) :
    ∀ (xs : List (Fin 10)),
      UniqueList xs →
      sumNatList (listMap e xs) ≤ 2 →
      (∀ k, InList k xs → isOddNat (e k) = false) ∨
      (∃ u : Fin 10, InList u xs ∧ ∀ k, InList k xs → isOddNat (e k) = Nat.beq k.1 u.1) ∨
      (∃ u w : Fin 10, InList u xs ∧ InList w xs ∧
        ∀ k, InList k xs → isOddNat (e k) = boolXor (Nat.beq k.1 u.1) (Nat.beq k.1 w.1))
  | [], _, _ => Or.inl (fun _ h => False.elim h)
  | j :: rest, hU, hSum => by
    rcases hU with ⟨hNotIn, hUTail⟩
    dsimp [listMap, sumNatList] at hSum
    have hNeBeqFalse : ∀ {a b : Fin 10}, a ≠ b → Nat.beq a.1 b.1 = false := by
      intro a b hne
      cases h : Nat.beq a.1 b.1 with
      | false => rfl
      | true => exact False.elim (hne (Fin.ext (nat_beq_eq h)))
    cases hOddJ : isOddNat (e j) with
    | false =>
      have hRest : sumNatList (listMap e rest) ≤ 2 := by omega
      cases active_coords_le2_unique e rest hUTail hRest with
      | inl h0 =>
        left
        intro k hk
        cases hk with
        | inl hkj => subst hkj; exact hOddJ
        | inr hkr => exact h0 k hkr
      | inr h12 =>
        cases h12 with
        | inl h1 =>
          rcases h1 with ⟨u, huIn, hu⟩
          right; left
          refine ⟨u, Or.inr huIn, ?_⟩
          intro k hk
          cases hk with
          | inl hkj =>
            subst hkj
            rw [hOddJ, hNeBeqFalse (fun hju => hNotIn u huIn hju)]
          | inr hkr => exact hu k hkr
        | inr h2 =>
          rcases h2 with ⟨u, w, huIn, hwIn, huw⟩
          right; right
          refine ⟨u, w, Or.inr huIn, Or.inr hwIn, ?_⟩
          intro k hk
          cases hk with
          | inl hkj =>
            subst hkj
            rw [hOddJ,
                hNeBeqFalse (fun hju => hNotIn u huIn hju),
                hNeBeqFalse (fun hjw => hNotIn w hwIn hjw)]
            rfl
          | inr hkr => exact huw k hkr
    | true =>
      have hejPos : 1 ≤ e j := by
        cases h : e j with
        | zero => rw [h] at hOddJ; exact Bool.noConfusion hOddJ
        | succ _ => omega
      have hRestLe1 : sumNatList (listMap e rest) ≤ 1 := by omega
      have hRestLe2 : sumNatList (listMap e rest) ≤ 2 := by omega
      cases active_coords_le2_unique e rest hUTail hRestLe2 with
      | inl h0 =>
        right; left
        refine ⟨j, Or.inl rfl, ?_⟩
        intro k hk
        cases hk with
        | inl hkj => subst hkj; rw [hOddJ, nat_beq_refl]
        | inr hkr =>
          rw [h0 k hkr, hNeBeqFalse (fun hkj => hNotIn k hkr hkj.symm)]
      | inr h12 =>
        cases h12 with
        | inl h1 =>
          rcases h1 with ⟨u, huIn, hu⟩
          right; right
          refine ⟨j, u, Or.inl rfl, Or.inr huIn, ?_⟩
          intro k hk
          cases hk with
          | inl hkj =>
            subst hkj
            rw [hOddJ, nat_beq_refl, hNeBeqFalse (fun hju => hNotIn u huIn hju)]
            rfl
          | inr hkr =>
            rw [hu k hkr, hNeBeqFalse (fun hkj => hNotIn k hkr hkj.symm)]
            cases Nat.beq k.1 u.1 <;> rfl
        | inr h2 =>
          -- Impossible: if two distinct elements u ≠ w in rest had odd e(u) and odd e(w), sum >= 2 > 1!
          rcases h2 with ⟨u, w, huIn, hwIn, huw⟩
          cases hEqUW : Nat.beq u.1 w.1 with
          | true =>
            have huwEq : u = w := Fin.ext (nat_beq_eq hEqUW)
            subst huwEq
            -- xor (beq k u) (beq k u) is always false!
            right; left
            refine ⟨j, Or.inl rfl, ?_⟩
            intro k hk
            cases hk with
            | inl hkj => subst hkj; rw [hOddJ, nat_beq_refl]
            | inr hkr =>
              rw [huw k hkr, hNeBeqFalse (fun hkj => hNotIn k hkr hkj.symm)]
              cases Nat.beq k.1 u.1 <;> rfl
          | false =>
            have hOddU : isOddNat (e u) = true := by
              rw [huw u huIn, nat_beq_refl, hEqUW]
              rfl
            have hOddW : isOddNat (e w) = true := by
              have hWU : Nat.beq w.1 u.1 = false :=
                hNeBeqFalse (fun hwu => by rw [hwu, nat_beq_refl] at hEqUW; exact Bool.noConfusion hEqUW)
              rw [huw w hwIn, hWU, nat_beq_refl]
              rfl
            have huPos : 1 ≤ e u := by
              cases h : e u with | zero => rw [h] at hOddU; exact Bool.noConfusion hOddU | succ _ => omega
            have hwPos : 1 ≤ e w := by
              cases h : e w with | zero => rw [h] at hOddW; exact Bool.noConfusion hOddW | succ _ => omega
            have hTwoLe : ∀ (ys : List (Fin 10)),
                InList u ys → InList w ys → u ≠ w → 2 ≤ sumNatList (listMap e ys) := by
              intro ys
              induction ys with
              | nil => intro h _ _; exact False.elim h
              | cons y rs ihY =>
                intro huY hwY hNe
                dsimp [listMap, sumNatList]
                have hOneLe : ∀ (zs : List (Fin 10)) (z : Fin 10),
                    InList z zs → 1 ≤ e z → 1 ≤ sumNatList (listMap e zs) := by
                  intro zs z hzIn hz1
                  induction zs with
                  | nil => exact False.elim hzIn
                  | cons z0 zrs ihZ =>
                    dsimp [listMap, sumNatList]
                    cases hzIn with
                    | inl hEq => subst hEq; omega
                    | inr hInR => have hR := ihZ hInR; omega
                cases huY with
                | inl hyu =>
                  subst hyu
                  cases hwY with
                  | inl hyw => exact False.elim (hNe hyw.symm)
                  | inr hwR =>
                    have h1 := hOneLe rs w hwR hwPos
                    omega
                | inr huR =>
                  cases hwY with
                  | inl hyw =>
                    subst hyw
                    have h1 := hOneLe rs u huR huPos
                    omega
                  | inr hwR =>
                    have h2 := ihY huR hwR hNe
                    omega
            have hUWNe : u ≠ w := fun h => by rw [h, nat_beq_refl] at hEqUW; exact Bool.noConfusion hEqUW
            have hGe2 := hTwoLe rest huIn hwIn hUWNe
            exact False.elim (by omega)

private theorem parityVec10_mem_sigs56 {e : Exps 10} (hDeg : expsDeg e ≤ 2) :
    InList (parityVec10 e) sigs56All := by
  unfold expsDeg at hDeg
  cases active_coords_le2_unique e (allFin 10) (allFin_unique 10) hDeg with
  | inl h0 =>
    have hEq : parityVec10 e = zeroBool10 := by
      funext k
      exact h0 k (mem_allFin k)
    rw [hEq]
    exact inList_append_iff.mpr (Or.inl (inList_append_iff.mpr (Or.inl (inList_append_iff.mpr (Or.inl (Or.inl rfl))))))
  | inr h12 =>
    cases h12 with
    | inl h1 =>
      rcases h1 with ⟨u, _, hu⟩
      have hEq : parityVec10 e = oneHotBool10 u.1 := by
        funext k
        exact hu k (mem_allFin k)
      rw [hEq]
      exact mem_oneHot10_in_sigs56 u
    | inr h2 =>
      rcases h2 with ⟨u, w, _, _, huw⟩
      have hEq : parityVec10 e = twoHotBool10 u.1 w.1 := by
        funext k
        exact huw k (mem_allFin k)
      rw [hEq]
      exact mem_twoHot10_in_sigs56 u w

private theorem k5_dot_on_sigs56 {a b : Bool10}
    (ha : InList a sigs56All) (hb : InList b sigs56All) :
    k5DotPred a b = true := by
  unfold sigs56All at ha
  cases inList_append_iff.mp ha with
  | inl h123 =>
    cases inList_append_iff.mp h123 with
    | inl h12 =>
      cases inList_append_iff.mp h12 with
      | inl h1 => exact listAll_elim (listAll_elim k5_dot_q1 a h1) b hb
      | inr h2 => exact listAll_elim (listAll_elim k5_dot_q2 a h2) b hb
    | inr h3 => exact listAll_elim (listAll_elim k5_dot_q3 a h3) b hb
  | inr h4 => exact listAll_elim (listAll_elim k5_dot_q4 a h4) b hb

private theorem k5_split_kill_on_sigs56 {b : Bool10} {sp : Nat × Nat × Nat × Nat}
    (hb : InList b sigs56All) (hsp : InList sp k5Splits15) :
    k5SplitKillPred b sp = true := by
  unfold sigs56All at hb
  cases inList_append_iff.mp hb with
  | inl h123 =>
    cases inList_append_iff.mp h123 with
    | inl h12 =>
      cases inList_append_iff.mp h12 with
      | inl h1 => exact listAll_elim (listAll_elim k5_split_kill_q1 b h1) sp hsp
      | inr h2 => exact listAll_elim (listAll_elim k5_split_kill_q2 b h2) sp hsp
    | inr h3 => exact listAll_elim (listAll_elim k5_split_kill_q3 b h3) sp hsp
  | inr h4 => exact listAll_elim (listAll_elim k5_split_kill_q4 b h4) sp hsp

private theorem parityMask10_eq_maskOfBool10 (e : Exps 10) :
    parityMask10 e = maskOfBool10 (parityVec10 e) := rfl

private theorem parityVec10_addExps (e1 e2 : Exps 10) :
    parityVec10 (addExps e1 e2) = xorBool10 (parityVec10 e1) (parityVec10 e2) := by
  funext i
  unfold parityVec10 addExps xorBool10
  exact isOddNat_add (e1 i) (e2 i)

private theorem parityVec10_pairExp (i1 i2 : Nat) :
    parityVec10 (pairExp 10 i1 i2) = twoHotBool10 i1 i2 := by
  funext i
  unfold parityVec10 pairExp addExps varExp twoHotBool10
  rw [isOddNat_add]
  cases Nat.beq i.1 i1 <;> cases Nat.beq i.1 i2 <;> rfl

private theorem sosPolyDeg_mem_le {v : Nat} {P : SoSPoly v} {B : Nat}
    (hDeg : sosPolyDeg P ≤ B) : ∀ ec, InList ec P → expsDeg ec.1 ≤ B := by
  induction P with
  | nil => intro _ h; exact False.elim h
  | cons hd ts ih =>
    rcases hd with ⟨e, c⟩
    unfold sosPolyDeg at hDeg
    have he := Nat.le_trans (natMax_ge_left _ _) hDeg
    have hts := Nat.le_trans (natMax_ge_right _ _) hDeg
    intro ec hIn
    cases hIn with
    | inl hEq => subst hEq; exact he
    | inr hR => exact ih hts ec hR

private theorem k5_split_mul_annihilates (a b c d : Nat)
    (hsp : InList (a, b, c, d) k5Splits15) :
    ∀ (m : SoSPoly 10),
      sosPolyDeg m ≤ 2 →
      evalFunctional k5Deg4Moments (sosPolyMul m [(pairExp 10 a b, 1), (pairExp 10 c d, 1)]) = 0
  | [], _ => rfl
  | (em, cm) :: ts, hDeg => by
    unfold sosPolyDeg at hDeg
    have hemDeg : expsDeg em ≤ 2 := Nat.le_trans (natMax_ge_left _ _) hDeg
    have htsDeg : sosPolyDeg ts ≤ 2 := Nat.le_trans (natMax_ge_right _ _) hDeg
    dsimp [sosPolyMul, sosPolyMulTerm, evalFunctional]
    rw [k5_split_mul_annihilates a b c d hsp ts htsDeg, Int.mul_one, Int.add_zero]
    have hMem := parityVec10_mem_sigs56 hemDeg
    have hPred := of_decide_eq_true (k5_split_kill_on_sigs56 hMem hsp)
    unfold k5Deg4Moments
    rw [parityMask10_eq_maskOfBool10 (addExps em (pairExp 10 a b)),
        parityMask10_eq_maskOfBool10 (addExps em (pairExp 10 c d)),
        parityVec10_addExps, parityVec10_addExps,
        parityVec10_pairExp, parityVec10_pairExp,
        ← Int.mul_add, hPred, Int.mul_zero]

theorem k5_4regular_tseitin_f2_refuted_yet_degree4_sos_unprovable :
    (∀ x : Fin 10 → Bool, ¬ satisfiesF2System k5F2System x) ∧
    (SoSRefutation 2 k5FullDegree4AndSplitAxioms → False) ∧
    (SoSRefutation 4 k5FullDegree4AndSplitAxioms → False) := by
  have hNoDeg4 : SoSRefutation 4 k5FullDegree4AndSplitAxioms → False := by
    apply pseudoExpect_blocks_core 4 k5FullDegree4AndSplitAxioms k5Deg4Moments
    · decide
    · intro q hq4
      have hq2 : sosPolyDeg q ≤ 2 := by omega
      let ΦK5 : Exps 10 → Nat → Int := fun e a =>
        let m := parityMask10 e
        match Nat.beq a (k5Slot m) with
        | true => k5Sign m
        | false => 0
      apply feature_isometry_square_nonneg k5Deg4Moments ΦK5 42 q
      intro ec1 hIn1 ec2 hIn2
      have hD1 := sosPolyDeg_mem_le hq2 ec1 hIn1
      have hD2 := sosPolyDeg_mem_le hq2 ec2 hIn2
      have hM1 := parityVec10_mem_sigs56 hD1
      have hM2 := parityVec10_mem_sigs56 hD2
      dsimp [ΦK5]
      rw [sparse_slot_sumFinInt_eq 42
          (k5Slot (parityMask10 ec1.1)) (k5Slot (parityMask10 ec2.1))
          (k5Sign (parityMask10 ec1.1)) (k5Sign (parityMask10 ec2.1))
          (k5Slot_lt42 _)]
      have hDot := of_decide_eq_true (k5_dot_on_sigs56 hM1 hM2)
      unfold k5Deg4Moments
      rw [parityMask10_eq_maskOfBool10 (addExps ec1.1 ec2.1),
          parityVec10_addExps,
          parityMask10_eq_maskOfBool10 ec1.1,
          parityMask10_eq_maskOfBool10 ec2.1]
      exact hDot
    · intro m f hfIn hDeg
      have hSpinInv : ∀ idx : Nat, ∀ em : Exps 10,
          k5Deg4Moments (addExps em (varExp 10 idx 2)) = k5Deg4Moments em := by
        intro idx em
        unfold k5Deg4Moments parityMask10
        rw [isOddNat_add_varExp2, isOddNat_add_varExp2, isOddNat_add_varExp2,
            isOddNat_add_varExp2, isOddNat_add_varExp2, isOddNat_add_varExp2,
            isOddNat_add_varExp2, isOddNat_add_varExp2, isOddNat_add_varExp2,
            isOddNat_add_varExp2]
      have hQuadAx : ∀ (ax : SoSPoly 10),
          sosPolyDeg ax = 4 →
          evalFunctional k5Deg4Moments ax = 0 →
          sosPolyDeg m + sosPolyDeg ax ≤ 4 →
          evalFunctional k5Deg4Moments (sosPolyMul m ax) = 0 := by
        intro ax hAxD hAxZ hSum
        rw [hAxD] at hSum
        have hm0 : sosPolyDeg m = 0 := by omega
        exact deg0_mul_annihilates k5Deg4Moments ax hAxZ m hm0
      have hSplitAx : ∀ (a b c d : Nat),
          InList (a, b, c, d) k5Splits15 →
          sosPolyDeg m + sosPolyDeg [(pairExp 10 a b, (1 : Int)), (pairExp 10 c d, 1)] ≤ 4 →
          evalFunctional k5Deg4Moments (sosPolyMul m [(pairExp 10 a b, 1), (pairExp 10 c d, 1)]) = 0 := by
        intro a b c d hSp hSum
        have hf2 : sosPolyDeg [(pairExp 10 a b, (1 : Int)), (pairExp 10 c d, 1)] = 2 := by
          unfold sosPolyDeg expsDeg allFin listMap sumNatList pairExp addExps varExp
          -- wait: only true when a != b and c != d (all 15 splits have distinct indices!)
          -- even simpler: 2 <= sosPolyDeg ... or prove hm2 directly from hSp!
          cases hSp with
          | inl h => cases h; rfl
          | inr r1 => cases r1 with
            | inl h => cases h; rfl
            | inr r2 => cases r2 with
              | inl h => cases h; rfl
              | inr r3 => cases r3 with
                | inl h => cases h; rfl
                | inr r4 => cases r4 with
                  | inl h => cases h; rfl
                  | inr r5 => cases r5 with
                    | inl h => cases h; rfl
                    | inr r6 => cases r6 with
                      | inl h => cases h; rfl
                      | inr r7 => cases r7 with
                        | inl h => cases h; rfl
                        | inr r8 => cases r8 with
                          | inl h => cases h; rfl
                          | inr r9 => cases r9 with
                            | inl h => cases h; rfl
                            | inr r10 => cases r10 with
                              | inl h => cases h; rfl
                              | inr r11 => cases r11 with
                                | inl h => cases h; rfl
                                | inr r12 => cases r12 with
                                  | inl h => cases h; rfl
                                  | inr r13 => cases r13 with
                                    | inl h => cases h; rfl
                                    | inr r14 => cases r14 with
                                      | inl h => cases h; rfl
                                      | inr hNil => exact False.elim hNil
        rw [hf2] at hSum
        have hm2 : sosPolyDeg m ≤ 2 := by omega
        exact k5_split_mul_annihilates a b c d hSp m hm2
      -- Dispatch the 30 axioms of k5FullDegree4AndSplitAxioms (10 spin + 5 quad + 15 split)
      cases hfIn with
      | inl h => subst h; exact spinSq_annihilates_of_parity_inv _ 0 (hSpinInv 0) m
      | inr r1 => cases r1 with
        | inl h => subst h; exact spinSq_annihilates_of_parity_inv _ 1 (hSpinInv 1) m
        | inr r2 => cases r2 with
          | inl h => subst h; exact spinSq_annihilates_of_parity_inv _ 2 (hSpinInv 2) m
          | inr r3 => cases r3 with
            | inl h => subst h; exact spinSq_annihilates_of_parity_inv _ 3 (hSpinInv 3) m
            | inr r4 => cases r4 with
              | inl h => subst h; exact spinSq_annihilates_of_parity_inv _ 4 (hSpinInv 4) m
              | inr r5 => cases r5 with
                | inl h => subst h; exact spinSq_annihilates_of_parity_inv _ 5 (hSpinInv 5) m
                | inr r6 => cases r6 with
                  | inl h => subst h; exact spinSq_annihilates_of_parity_inv _ 6 (hSpinInv 6) m
                  | inr r7 => cases r7 with
                    | inl h => subst h; exact spinSq_annihilates_of_parity_inv _ 7 (hSpinInv 7) m
                    | inr r8 => cases r8 with
                      | inl h => subst h; exact spinSq_annihilates_of_parity_inv _ 8 (hSpinInv 8) m
                      | inr r9 => cases r9 with
                        | inl h => subst h; exact spinSq_annihilates_of_parity_inv _ 9 (hSpinInv 9) m
                        | inr r10 => cases r10 with
                          | inl h => subst h; exact hQuadAx _ rfl rfl hDeg
                          | inr r11 => cases r11 with
                            | inl h => subst h; exact hQuadAx _ rfl rfl hDeg
                            | inr r12 => cases r12 with
                              | inl h => subst h; exact hQuadAx _ rfl rfl hDeg
                              | inr r13 => cases r13 with
                                | inl h => subst h; exact hQuadAx _ rfl rfl hDeg
                                | inr r14 => cases r14 with
                                  | inl h => subst h; exact hQuadAx _ rfl rfl hDeg
                                  | inr r15 => cases r15 with
                                    | inl h => subst h; exact hSplitAx 0 1 2 3 (Or.inl rfl) hDeg
                                    | inr r16 => cases r16 with
                                      | inl h => subst h; exact hSplitAx 0 2 1 3 (Or.inr (Or.inl rfl)) hDeg
                                      | inr r17 => cases r17 with
                                        | inl h => subst h; exact hSplitAx 0 3 1 2 (Or.inr (Or.inr (Or.inl rfl))) hDeg
                                        | inr r18 => cases r18 with
                                          | inl h => subst h; exact hSplitAx 0 4 5 6 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hDeg
                                          | inr r19 => cases r19 with
                                            | inl h => subst h; exact hSplitAx 0 5 4 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hDeg
                                            | inr r20 => cases r20 with
                                              | inl h => subst h; exact hSplitAx 0 6 4 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hDeg
                                              | inr r21 => cases r21 with
                                                | inl h => subst h; exact hSplitAx 1 4 7 8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hDeg
                                                | inr r22 => cases r22 with
                                                  | inl h => subst h; exact hSplitAx 1 7 4 8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) hDeg
                                                  | inr r23 => cases r23 with
                                                    | inl h => subst h; exact hSplitAx 1 8 4 7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) hDeg
                                                    | inr r24 => cases r24 with
                                                      | inl h => subst h; exact hSplitAx 2 5 7 9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) hDeg
                                                      | inr r25 => cases r25 with
                                                        | inl h => subst h; exact hSplitAx 2 7 5 9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) hDeg
                                                        | inr r26 => cases r26 with
                                                          | inl h => subst h; exact hSplitAx 2 9 5 7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))) hDeg
                                                          | inr r27 => cases r27 with
                                                            | inl h => subst h; exact hSplitAx 3 6 8 9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))) hDeg
                                                            | inr r28 => cases r28 with
                                                              | inl h => subst h; exact hSplitAx 3 8 6 9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))) hDeg
                                                              | inr r29 => cases r29 with
                                                                | inl h => subst h; exact hSplitAx 3 9 6 8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))) hDeg
                                                                | inr hNil => exact False.elim hNil
  refine ⟨?_, ?_, hNoDeg4⟩
  · exact f2_parity_sum_refutes_odd_charge_tseitin.1 k5F2System k5F2System rfl
  · intro R2
    exact hNoDeg4 (lift_sos_refutation (by decide) R2)

-- ----------------------------------------------------------------------------
-- Theorem 14 & Theorem 15: `#n24b_2` Negative Pivot & `#n24b_3` Omitted Clause
-- ----------------------------------------------------------------------------

theorem k24b_2_negative_ldlt_pivot_rejected_and_breaks_square_positivity :
    validGramLDLTBool mutantNegPivotMoments3 deg1Basis3 3 mutantNegPivotFactorL3 mutantNegPivotPivotsD3 = false ∧
    ¬ ValidGramLDLT mutantNegPivotMoments3 deg1Basis3 3 mutantNegPivotFactorL3 mutantNegPivotPivotsD3 ∧
    evalFunctional mutantNegPivotMoments3
      (sosPolyMul [(varExp 3 0 1, 1), (varExp 3 1 1, 1), (varExp 3 2 1, 1)]
                  [(varExp 3 0 1, 1), (varExp 3 1 1, 1), (varExp 3 2 1, 1)]) = -3 := by
  refine ⟨rfl, ?_, rfl⟩
  intro hValid
  rcases hValid with ⟨_, hD, _⟩
  have h3 := hD (mkFinLit 3 0)
  change 0 ≤ (-15 : Int) at h3
  omega

private def c3ExplicitDeg2Refutation : SoSRefutation 2 c3Odd2XorFullAxioms where
  refScale := 3
  refScalePos := by decide
  squares := [(1, [(varExp 3 0 1, 1), (varExp 3 1 1, 1), (varExp 3 2 1, 1)])]
  squaresValid := by
    intro wq hIn
    cases hIn with
    | inl hEq =>
      subst hEq
      exact ⟨by decide, by decide⟩
    | inr hNil => exact False.elim hNil
  idealTerms :=
    [ ([(zeroExps 3, -1)], [(varExp 3 0 2, 1), (zeroExps 3, -1)])
    , ([(zeroExps 3, -1)], [(varExp 3 1 2, 1), (zeroExps 3, -1)])
    , ([(zeroExps 3, -1)], [(varExp 3 2 2, 1), (zeroExps 3, -1)])
    , ([(zeroExps 3, -2)], [(pairExp 3 0 1, 1), (zeroExps 3, 1)])
    , ([(zeroExps 3, -2)], [(pairExp 3 0 2, 1), (zeroExps 3, 1)])
    , ([(zeroExps 3, -2)], [(pairExp 3 1 2, 1), (zeroExps 3, 1)])
    ]
  idealValid := by
    intro mf hIn
    cases hIn with
    | inl h0 => subst h0; exact ⟨Or.inl rfl, by decide⟩
    | inr r1 => cases r1 with
      | inl h1 => subst h1; exact ⟨Or.inr (Or.inl rfl), by decide⟩
      | inr r2 => cases r2 with
        | inl h2 => subst h2; exact ⟨Or.inr (Or.inr (Or.inl rfl)), by decide⟩
        | inr r3 => cases r3 with
          | inl h3 => subst h3; exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide⟩
          | inr r4 => cases r4 with
            | inl h4 => subst h4; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by decide⟩
            | inr r5 => cases r5 with
              | inl h5 => subst h5; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by decide⟩
              | inr hNil => exact False.elim hNil
  refutationEq := by
    intro m
    dsimp [expandSquares, expandIdeal, sosPolyScale, sosPolyMul, sosPolyMulTerm, coeffAt]
    have hs00 : addExps (varExp 3 0 1) (varExp 3 0 1) = varExp 3 0 2 := by
      funext i; unfold addExps varExp; cases Nat.beq i.1 0 <;> rfl
    have hs11 : addExps (varExp 3 1 1) (varExp 3 1 1) = varExp 3 1 2 := by
      funext i; unfold addExps varExp; cases Nat.beq i.1 1 <;> rfl
    have hs22 : addExps (varExp 3 2 1) (varExp 3 2 1) = varExp 3 2 2 := by
      funext i; unfold addExps varExp; cases Nat.beq i.1 2 <;> rfl
    have hs10 : addExps (varExp 3 1 1) (varExp 3 0 1) = pairExp 3 0 1 :=
      addExps_comm (varExp 3 1 1) (varExp 3 0 1)
    have hs20 : addExps (varExp 3 2 1) (varExp 3 0 1) = pairExp 3 0 2 :=
      addExps_comm (varExp 3 2 1) (varExp 3 0 1)
    have hs21 : addExps (varExp 3 2 1) (varExp 3 1 1) = pairExp 3 1 2 :=
      addExps_comm (varExp 3 2 1) (varExp 3 1 1)
    have hz0 : addExps (zeroExps 3) (varExp 3 0 2) = varExp 3 0 2 := addExps_zero_left _
    have hz1 : addExps (zeroExps 3) (varExp 3 1 2) = varExp 3 1 2 := addExps_zero_left _
    have hz2 : addExps (zeroExps 3) (varExp 3 2 2) = varExp 3 2 2 := addExps_zero_left _
    have hzz : addExps (zeroExps 3) (zeroExps 3) = zeroExps 3 := addExps_zero_left _
    have hz01 : addExps (zeroExps 3) (pairExp 3 0 1) = pairExp 3 0 1 := addExps_zero_left _
    have hz02 : addExps (zeroExps 3) (pairExp 3 0 2) = pairExp 3 0 2 := addExps_zero_left _
    have hz12 : addExps (zeroExps 3) (pairExp 3 1 2) = pairExp 3 1 2 := addExps_zero_left _
    have hs01 : addExps (varExp 3 0 1) (varExp 3 1 1) = pairExp 3 0 1 := rfl
    have hs02 : addExps (varExp 3 0 1) (varExp 3 2 1) = pairExp 3 0 2 := rfl
    have hs12 : addExps (varExp 3 1 1) (varExp 3 2 1) = pairExp 3 1 2 := rfl
    rw [hs00, hs11, hs22, hs01, hs02, hs12, hs10, hs20, hs21, hz0, hz1, hz2, hzz, hz01, hz02, hz12]
    cases expsEq (zeroExps 3) m <;>
      cases expsEq (varExp 3 0 2) m <;>
      cases expsEq (varExp 3 1 2) m <;>
      cases expsEq (varExp 3 2 2) m <;>
      cases expsEq (pairExp 3 0 1) m <;>
      cases expsEq (pairExp 3 0 2) m <;>
      cases expsEq (pairExp 3 1 2) m <;> rfl

private def c3OmittedPoint : Fin 3 → Int :=
  fun i => match i.1 with | 0 => 1 | _ => -1

private def c3OmittedPointMoments (e : Exps 3) : Int :=
  evalExpsAt e c3OmittedPoint

private theorem prodIntList_mul_zip {α : Type} (f g : α → Int) :
    ∀ (xs : List α),
      prodIntList (listMap (fun a => f a * g a) xs) =
        prodIntList (listMap f xs) * prodIntList (listMap g xs)
  | [] => rfl
  | a :: rs => by
    dsimp [listMap, prodIntList]
    rw [prodIntList_mul_zip f g rs]
    let FA := prodIntList (listMap f rs)
    let GA := prodIntList (listMap g rs)
    change (f a * g a) * (FA * GA) = (f a * FA) * (g a * GA)
    rw [Int.mul_assoc (f a) (g a) (FA * GA),
        ← Int.mul_assoc (g a) FA GA,
        Int.mul_comm (g a) FA,
        Int.mul_assoc FA (g a) GA,
        ← Int.mul_assoc (f a) FA (g a * GA)]

private theorem int_pow_add_eq (z : Int) : ∀ (a b : Nat), z ^ (a + b) = z ^ a * z ^ b
  | a, 0 => by rw [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | a, b + 1 => by
    have hEq : a + (b + 1) = (a + b) + 1 := by omega
    rw [hEq, Int.pow_succ, Int.pow_succ, int_pow_add_eq z a b, Int.mul_assoc]

private theorem evalExpsAt_addExps {v : Nat} (e1 e2 : Exps v) (pt : Fin v → Int) :
    evalExpsAt (addExps e1 e2) pt = evalExpsAt e1 pt * evalExpsAt e2 pt := by
  unfold evalExpsAt addExps
  have hFun :
      (fun i : Fin v => (pt i) ^ (e1 i + e2 i)) =
      (fun i : Fin v => (pt i) ^ (e1 i) * (pt i) ^ (e2 i)) := by
    funext i
    exact int_pow_add_eq (pt i) (e1 i) (e2 i)
  rw [hFun, prodIntList_mul_zip]

private theorem evalFunctional_point_eq {v : Nat} (pt : Fin v → Int) :
    ∀ (P : SoSPoly v), evalFunctional (fun e => evalExpsAt e pt) P = evalSoSPolyAt P pt
  | [] => rfl
  | (e, c) :: ts => by
    dsimp [evalFunctional, evalSoSPolyAt]
    rw [evalFunctional_point_eq pt ts]

private theorem evalSoSPolyAt_append {v : Nat} (pt : Fin v → Int) :
    ∀ (P Q : SoSPoly v), evalSoSPolyAt (P ++ Q) pt = evalSoSPolyAt P pt + evalSoSPolyAt Q pt
  | [], _ => by dsimp [evalSoSPolyAt]; rw [Int.zero_add]
  | (e, c) :: ts, Q => by
    dsimp [evalSoSPolyAt]
    rw [evalSoSPolyAt_append pt ts Q, Int.add_assoc]

private theorem evalSoSPolyAt_mul {v : Nat} (pt : Fin v → Int) :
    ∀ (P Q : SoSPoly v), evalSoSPolyAt (sosPolyMul P Q) pt = evalSoSPolyAt P pt * evalSoSPolyAt Q pt
  | [], _ => by dsimp [sosPolyMul, evalSoSPolyAt]; rw [Int.zero_mul]
  | (e1, c1) :: ts, Q => by
    dsimp [sosPolyMul]
    rw [evalSoSPolyAt_append, evalSoSPolyAt_mul pt ts Q]
    have hTerm : ∀ (R : SoSPoly v),
        evalSoSPolyAt (sosPolyMulTerm e1 c1 R) pt = (c1 * evalExpsAt e1 pt) * evalSoSPolyAt R pt := by
      intro R
      induction R with
      | nil => dsimp [sosPolyMulTerm, evalSoSPolyAt]; rw [Int.mul_zero]
      | cons hd rs ih =>
        rcases hd with ⟨e2, c2⟩
        dsimp [sosPolyMulTerm, evalSoSPolyAt]
        rw [ih, evalExpsAt_addExps, Int.mul_add]
        have hM : (c1 * c2) * (evalExpsAt e1 pt * evalExpsAt e2 pt) =
            (c1 * evalExpsAt e1 pt) * (c2 * evalExpsAt e2 pt) := by
          rw [Int.mul_assoc c1 c2 _,
              ← Int.mul_assoc c2 (evalExpsAt e1 pt) _,
              Int.mul_comm c2 (evalExpsAt e1 pt),
              Int.mul_assoc (evalExpsAt e1 pt) c2 _,
              ← Int.mul_assoc c1 (evalExpsAt e1 pt) _]
        rw [hM]
    rw [hTerm Q]
    dsimp [evalSoSPolyAt]
    rw [Int.add_mul]

theorem k24b_3_omitted_parity_multiplier_admits_spurious_pseudoexpectation_caught_by_full_ideal :
    Nonempty (SoSRefutation 2 c3Odd2XorFullAxioms) ∧
    (SoSRefutation 2 c3Odd2XorOmittedThirdAxioms → False) ∧
    ∃ μ : Exps 3 → Int,
      0 < evalFunctional μ [(zeroExps 3, 1)] ∧
      annihilatesAllAxiomsBool μ c3Odd2XorOmittedThirdAxioms = true ∧
      annihilatesAllAxiomsBool μ c3Odd2XorFullAxioms = false := by
  refine ⟨⟨c3ExplicitDeg2Refutation⟩, ?_, ⟨c3OmittedPointMoments, by decide, rfl, rfl⟩⟩
  apply pseudoExpect_blocks_core 2 c3Odd2XorOmittedThirdAxioms c3OmittedPointMoments
  · decide
  · intro q _
    unfold c3OmittedPointMoments
    rw [evalFunctional_point_eq, evalSoSPolyAt_mul]
    exact int_mul_self_nonneg _
  · intro m f hfIn _
    unfold c3OmittedPointMoments
    rw [evalFunctional_point_eq, evalSoSPolyAt_mul]
    have hfZero : evalSoSPolyAt f c3OmittedPoint = 0 := by
      cases hfIn with
      | inl h0 => subst h0; rfl
      | inr r1 => cases r1 with
        | inl h1 => subst h1; rfl
        | inr r2 => cases r2 with
          | inl h2 => subst h2; rfl
          | inr r3 => cases r3 with
            | inl h3 => subst h3; rfl
            | inr r4 => cases r4 with
              | inl h4 => subst h4; rfl
              | inr hNil => exact False.elim hNil
    rw [hfZero, Int.mul_zero]

end SplitSoSInterpolationAndTseitinLDLT
