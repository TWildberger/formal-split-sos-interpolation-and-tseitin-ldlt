/-
  Challenge.lean — Track W24B (`w24b_formal_split_sos_interpolation_and_tseitin_ldlt`)
  Palomar v0.4 Choice-Free Pure-`Init` Lean v4.36.0 Specification (15 Theorems):
    1. Pillar A (`SplitSoSInterpolation` & `QuotientBridge.B5` Resource Preservation):
       - Shared straight-line `LetDAG` circuits vs. unshared `ArithTree` expansions,
       - Constructive `SplitSoSRefutation` over partitioned variables `(x, y, z)`,
       - Private-`x` invariance (`split_sos_branch_x_invariance`),
       - Resource-preserving real/threshold interpolant extraction with `dagOps I ≤ splitDAGOps π`
         (`split_sos_feasible_real_interpolant_sound_and_b5_size_bounded`),
       - Positive-orthant monotone interpolant extraction (`monotone_z_split_sos_interpolant_monotone`)
         and contrapositive `QuotientBridge.B5` monotone lower-bound transfer
         (`monotone_lower_bound_implies_split_sos_dag_lower_bound`),
       - Exponential `let`-DAG sharing compression (`b5_let_dag_sharing_preserves_semantics_and_compresses_tree_ops`),
       - Concrete inhabited Split-SoS Clique-Cover / Disjointness monotone interpolant witness
         (`concrete_split_sos_clique_coloring_disjointness_witness`),
       - `#n24b_1` / `K24B_1` constructive mixed-difference cross-coupling obstruction proving why
         `(x_0 - y_0)^2` breaks direct split localization (`k24b_coupled_xy_square_breaks_direct_split_evaluator`).
    2. Pillar B (`TseitinLDLT` Grigoriev–Schoenebeck Pseudo-Expectation Separations):
       - Universal 1-line `F_2` parity refutation soundness (`f2_parity_sum_refutes_odd_charge_tseitin`),
       - Denominator-cleared integer `LDL^T` moment-matrix & degree-`d` SoS pseudo-expectation
         refutation impossibility (`gram_ldlt_and_pseudoexpectation_block_sos_refutation`),
       - `QuotientBridge.B5` Gram facial-reduction lifting with strict matrix-footprint compression
         (`b5_facial_reduced_ldlt_lifts_to_full_basis_with_strict_entry_savings`),
       - Sharp `F_2` vs. Degree-2 SoS vs. Degree-4 SoS trichotomy on 4-variable coupled 4-XOR
         (`xor4_coupled_4xor_f2_vs_degree2_sos_separation_and_degree4_rescue`),
       - Sharp Degree-2 (unprovable via `7×7` `LDL^T`) vs. Degree-4 (refuted) threshold on `K_4`
         odd-charge 3-regular Tseitin (`k4_tseitin_degree2_unprovable_vs_degree4_refuted_sharp_threshold`),
       - All-odd-charge 4-regular `K_5` Tseitin: 1-line `F_2` refutation vs. Degree-4 SoS
         impossibility (`SoSRefutation 4 k5BalancedSplitAxioms → False`) via the 41-feature
         vertex-star isometric functional (`k5_4regular_tseitin_f2_refuted_yet_degree4_sos_unprovable`),
       - `#n24b_2` / `K24B_2` negative `LDL^T` pivot rejection (`k24b_2_negative_ldlt_pivot_rejected_and_breaks_square_positivity`),
       - `#n24b_3` / `K24B_3` omitted parity multiplier detection (`k24b_3_omitted_parity_multiplier_admits_spurious_pseudoexpectation_caught_by_full_ideal`).
-/
module

prelude
public import Init.Data.Fin.Basic
public import Init.Data.List.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Int.Pow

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

/-- Unshared syntactic expression tree used to quantify `QuotientBridge.B5` `let`-DAG sharing. -/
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

/-- `k`-step repeated-squaring `LetDAG`: `k + 1` shared gates vs. `2^k - 1` unshared tree ops. -/
def sharedSquareChain (k : Nat) : LetDAG (Fin 1) where
  gates := .input ⟨0, Nat.zero_lt_succ 0⟩ :: buildSquareChainGates k 0
  outIdx := k

/-- Semantics of a split Sum-of-Squares + ideal branch `∑ w_a p_a^2 + ∑ m_i F_i`. -/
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

/-- Constructive Split-Gram Sum-of-Squares (`SplitSoS`) refutation of partitioned polynomial
    systems `axiomsA(x, z)` and `axiomsB(y, z)` backed by `QuotientBridge.B5` shared `LetDAG`s. -/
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

/-- 1-to-1 gate specialization `x := 0` with syntactic zero-wire propagation so private `-x_i^2`
    cancellations fold cleanly to `.const 0` without adding a single gate. -/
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

/-- 2-bit abstract domain `(isMonotone, isNonnegative)` certifying monotonicity on `0 ≤ z ≤ z'`. -/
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

-- Concrete 2-Slot Clique-Boundary vs. Coloring-Exclusion Split-SoS Witness (`nx=1, ny=2, nz=2`)
-- `A_0(x_0, z) = z_0 + z_1 - 1 - x_0^2 = 0` (active edge exists on `{0, 1}^2`),
-- `B_0..B_3(y, z)`: `y_0 - 1 = 0, y_0 z_0 = 0, y_1 - 1 = 0, y_1 z_1 = 0` (`z_0 = z_1 = 0`).

def f1_0 : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩
def f2_0 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
def f2_1 : Fin 2 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩

def cliqueCoverAxiomA0 : LetDAG (SplitVar 1 2) where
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
    ]
  outIdx := 8

def cliqueCoverAxiomsA : List (LetDAG (SplitVar 1 2)) :=
  [cliqueCoverAxiomA0]

def coloringExclAxiomB0 : LetDAG (SplitVar 2 2) :=
  { gates := [.input (.priv f2_0), .const (-1), .add 0 1], outIdx := 2 } -- y_0 - 1

def coloringExclAxiomB1 : LetDAG (SplitVar 2 2) :=
  { gates := [.input (.priv f2_0), .input (.shared f2_0), .mul 0 1], outIdx := 2 } -- y_0 * z_0

def coloringExclAxiomB2 : LetDAG (SplitVar 2 2) :=
  { gates := [.input (.priv f2_1), .const (-1), .add 0 1], outIdx := 2 } -- y_1 - 1

def coloringExclAxiomB3 : LetDAG (SplitVar 2 2) :=
  { gates := [.input (.priv f2_1), .input (.shared f2_1), .mul 0 1], outIdx := 2 } -- y_1 * z_1

def coloringExclAxiomsB : List (LetDAG (SplitVar 2 2)) :=
  [coloringExclAxiomB0, coloringExclAxiomB1, coloringExclAxiomB2, coloringExclAxiomB3]

/-- Second mixed partial difference `Δ_{x_0} Δ_{y_0} H` along index `0` of `x` and `y`. -/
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

-- Multivariate Polynomials & Denominator-Cleared `LDL^T` SoS Infrastructure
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

-- Monomial helpers for arbitrary `v`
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

-- ----------------------------------------------------------------------------
-- Concrete Benchmark Systems Synthesized in Deliverable 1
-- ----------------------------------------------------------------------------

def mkFinLit : (k rem : Nat) → Fin (rem + k + 1)
  | 0, rem => ⟨0, Nat.zero_lt_succ rem⟩
  | k + 1, rem =>
    let prev := mkFinLit k rem
    ⟨prev.1 + 1, Nat.succ_lt_succ prev.2⟩

-- 1. 4-Variable Coupled 4-XOR System (`s0*s1*s2*s3 + 1 = 0, s0*s1 - 1 = 0, s2*s3 - 1 = 0`)
--    exhibiting `5×5 -> 3×3` `QuotientBridge.B5` Gram facial reduction, Degree-2 SoS lower bound,
--    and Degree-4 SoS refutation!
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

-- 2. `K_4` Odd-Total-Charge 3-Regular Tseitin (`6` edges, `4` degree-3 vertices, charges `[1,1,1,0]`):
--    Edges: `0:(0,1), 1:(0,2), 2:(0,3), 3:(1,2), 4:(1,3), 5:(2,3)`.
--    Includes all `6` spin squares + all `12` balanced quadratic splits (`3` per vertex).
def k4F2System : F2ParitySystem 6 :=
  [ { vars := [mkFinLit 0 5, mkFinLit 1 4, mkFinLit 2 3], rhsOdd := true }
  , { vars := [mkFinLit 0 5, mkFinLit 3 2, mkFinLit 4 1], rhsOdd := true }
  , { vars := [mkFinLit 1 4, mkFinLit 3 2, mkFinLit 5 0], rhsOdd := true }
  , { vars := [mkFinLit 2 3, mkFinLit 4 1, mkFinLit 5 0], rhsOdd := false }
  ]

def k4BalancedSplitAxioms : List (SoSPoly 6) :=
  spinSqAxioms 6 ++
  [ -- Vertex 0 (`{0,1,2}`, odd: `s_a s_b + s_c = 0`)
    [(pairExp 6 0 1, 1), (varExp 6 2 1, 1)]
  , [(pairExp 6 0 2, 1), (varExp 6 1 1, 1)]
  , [(pairExp 6 1 2, 1), (varExp 6 0 1, 1)]
    -- Vertex 1 (`{0,3,4}`, odd)
  , [(pairExp 6 0 3, 1), (varExp 6 4 1, 1)]
  , [(pairExp 6 0 4, 1), (varExp 6 3 1, 1)]
  , [(pairExp 6 3 4, 1), (varExp 6 0 1, 1)]
    -- Vertex 2 (`{1,3,5}`, odd)
  , [(pairExp 6 1 3, 1), (varExp 6 5 1, 1)]
  , [(pairExp 6 1 5, 1), (varExp 6 3 1, 1)]
  , [(pairExp 6 3 5, 1), (varExp 6 1 1, 1)]
    -- Vertex 3 (`{2,4,5}`, even: `s_a s_b - s_c = 0`)
  , [(pairExp 6 2 4, 1), (varExp 6 5 1, -1)]
  , [(pairExp 6 2 5, 1), (varExp 6 4 1, -1)]
  , [(pairExp 6 4 5, 1), (varExp 6 2 1, -1)]
  ]

-- 3. All-Odd-Charge 4-Regular `K_5` Tseitin (`10` edges, `5` degree-4 odd-charge vertices):
--    Vertex stars: `v0={0,1,2,3}`, `v1={0,4,5,6}`, `v2={1,4,7,8}`, `v3={2,5,7,9}`, `v4={3,6,8,9}`.
--    Includes all `10` spin squares + all `5` degree-4 vertex products `s_a s_b s_c s_d + 1 = 0`
--    + all `15` quadratic `2+2` balanced splits `s_a s_b + s_c s_d = 0`!
def k5F2System : F2ParitySystem 10 :=
  [ { vars := [mkFinLit 0 9, mkFinLit 1 8, mkFinLit 2 7, mkFinLit 3 6], rhsOdd := true }
  , { vars := [mkFinLit 0 9, mkFinLit 4 5, mkFinLit 5 4, mkFinLit 6 3], rhsOdd := true }
  , { vars := [mkFinLit 1 8, mkFinLit 4 5, mkFinLit 7 2, mkFinLit 8 1], rhsOdd := true }
  , { vars := [mkFinLit 2 7, mkFinLit 5 4, mkFinLit 7 2, mkFinLit 9 0], rhsOdd := true }
  , { vars := [mkFinLit 3 6, mkFinLit 6 3, mkFinLit 8 1, mkFinLit 9 0], rhsOdd := true }
  ]

def k5FullDegree4AndSplitAxioms : List (SoSPoly 10) :=
  spinSqAxioms 10 ++
  [ -- 5 raw degree-4 vertex parity equations `s_a s_b s_c s_d + 1 = 0`
    [(quadExp 10 0 1 2 3, 1), (zeroExps 10, 1)]
  , [(quadExp 10 0 4 5 6, 1), (zeroExps 10, 1)]
  , [(quadExp 10 1 4 7 8, 1), (zeroExps 10, 1)]
  , [(quadExp 10 2 5 7 9, 1), (zeroExps 10, 1)]
  , [(quadExp 10 3 6 8 9, 1), (zeroExps 10, 1)]
    -- 15 balanced quadratic 2+2 splits `s_a s_b + s_c s_d = 0` (3 per vertex)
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

-- 4. `#n24b_2` & `#n24b_3` Kill-Test Systems (`3`-spin negative-pivot mutant & `C_3` omitted clause)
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
-- PART III: Fifteen Public Theorems (`Challenge.lean` <-> `Solution.lean`)
-- ============================================================================

/-- Theorem 1 (`W24B.SplitSoS.split_sos_branch_x_invariance`):
    In any `SplitSoSRefutation` over partitioned variables `(x, y, z)`, the `(x, z)`-branch
    value is independent of `x` (`P_A(0, z) = P_A(x, z)`), and the `(y, z)`-branch value is
    independent of `y` (`P_B(0, z) = P_B(y, z)`). -/
theorem split_sos_branch_x_invariance {nx ny nz : Nat}
    {axiomsA : List (LetDAG (SplitVar nx nz))}
    {axiomsB : List (LetDAG (SplitVar ny nz))}
    (π : SplitSoSRefutation nx ny nz axiomsA axiomsB)
    (x : Fin nx → Int) (y : Fin ny → Int) (z : Fin nz → Int) :
    evalLetDAG π.branchADAG (evalSplitVar (zeroVec nx) z) =
      evalLetDAG π.branchADAG (evalSplitVar x z) ∧
    evalLetDAG π.branchBDAG (evalSplitVar (zeroVec ny) z) =
      evalLetDAG π.branchBDAG (evalSplitVar y z) := by
  sorry

/-- Theorem 2 (`W24B.SplitSoS.split_sos_feasible_real_interpolant_sound_and_b5_size_bounded`):
    Resource-preserving Split-SoS feasible real/threshold interpolation (`QuotientBridge.B5`):
    `I := extractSplitInterpolantDAG π` satisfies `dagOps I ≤ splitDAGOps π`, evaluates to
    `≥ 0` (`evalThresholdSep I z = true`) on every `A`-satisfiable `z`, evaluates to
    `≤ -π.refScale < 0` (`evalThresholdSep I z = false`) on every `B`-satisfiable `z`, and
    certifies `¬ (SatSplitSystem axiomsA z ∧ SatSplitSystem axiomsB z)`. -/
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
  sorry

/-- Theorem 3 (`W24B.SplitSoS.monotone_z_split_sos_interpolant_monotone`):
    Whenever `validMonotoneDAG D = true`, `D` is pointwise monotone on the nonnegative orthant
    (`0 ≤ z ≤ z' → evalLetDAG D z ≤ evalLetDAG D z'`), and its threshold separator
    `evalThresholdSep D` is monotone on `{0, 1}^{nz}`. -/
theorem monotone_z_split_sos_interpolant_monotone {nz : Nat}
    (D : LetDAG (Fin nz)) (hMono : validMonotoneDAG D = true) :
    (∀ z z' : Fin nz → Int,
      PointwiseNonneg z → PointwiseLe z z' → evalLetDAG D z ≤ evalLetDAG D z') ∧
    MonotoneOnCube D := by
  sorry

/-- Theorem 4 (`W24B.B5.monotone_lower_bound_implies_split_sos_dag_lower_bound`):
    `QuotientBridge.B5` contrapositive compression/lower-bound duality: if every monotone
    `LetDAG` separating `Sat_A` from `Sat_B` on `{0, 1}^{nz}` requires at least `L_mono` gates,
    then every monotone-extractable `SplitSoSRefutation π` satisfies `L_mono ≤ splitDAGOps π`. -/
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
  sorry

/-- Theorem 5 (`W24B.B5.b5_let_dag_sharing_preserves_semantics_and_compresses_tree_ops`):
    Unfolding a `LetDAG` to an unshared `ArithTree` preserves exact evaluation on all inputs,
    while `sharedSquareChain k` uses `k + 1` shared `LetDAG` gates vs. `2^k - 1` unshared tree
    operations (`arithTreeOps + 1 = 2^k`). -/
theorem b5_let_dag_sharing_preserves_semantics_and_compresses_tree_ops :
    (∀ {V : Type} (D : LetDAG V) (inp : V → Int),
      evalArithTree inp (unfoldDAGToTree D) = evalLetDAG D inp) ∧
    (∀ k : Nat,
      wellFormedDAG (sharedSquareChain k) = true ∧
      dagOps (sharedSquareChain k) = k + 1 ∧
      arithTreeOps (unfoldDAGToTree (sharedSquareChain k)) + 1 = 2 ^ k) := by
  sorry

/-- Theorem 6 (`W24B.SplitSoS.concrete_split_sos_clique_coloring_disjointness_witness`):
    Exhibits an explicit `SplitSoSRefutation` with non-trivial square `x_0^2` refuting
    `cliqueCoverAxiomsA` vs. `coloringExclAxiomsB`, whose extracted interpolant passes
    `validMonotoneDAG = true`, strictly compresses `dagOps I < splitDAGOps π`, and separates
    every non-zero `{0, 1}^2` edge vector from `(0, 0)`. -/
theorem concrete_split_sos_clique_coloring_disjointness_witness :
    ∃ π : SplitSoSRefutation 1 2 2 cliqueCoverAxiomsA coloringExclAxiomsB,
      validMonotoneDAG (extractSplitInterpolantDAG π) = true ∧
      dagOps (extractSplitInterpolantDAG π) < splitDAGOps π ∧
      SatSplitSystem coloringExclAxiomsB (boolVecToInt (fun _ => false)) ∧
      SatSplitSystem cliqueCoverAxiomsA (boolVecToInt (fun i => Nat.beq i.1 0)) ∧
      SatSplitSystem cliqueCoverAxiomsA (boolVecToInt (fun _ => true)) := by
  sorry

/-- Theorem 7 (`#n24b_1` / `K24B_1` Cross-Term Obstruction Breaking Direct Split Localization):
    Every split decomposition `F(x, z) + G(y, z)` has vanishing mixed second difference
    `Δ_{x_0} Δ_{y_0} (F + G) = 0`, whereas `(x_0 - y_0)^2` has `Δ_{x_0} Δ_{y_0} = -2 ≠ 0`;
    consequently `(x_0 - y_0)^2` admits NO split decomposition `F(x, z) + G(y, z)` over `ℤ`. -/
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
  sorry

/-- Theorem 8 (`W24B.TseitinLDLT.f2_parity_sum_refutes_odd_charge_tseitin`):
    Universal 1-line `F_2` linear parity refutation soundness (`validF2LinearRefutationBool sys w = true`
    implies `¬ satisfiesF2System sys x`), simultaneously certifying 1-line `F_2` refutations of
    `xor4F2System`, `k4F2System`, and 4-regular `k5F2System`. -/
theorem f2_parity_sum_refutes_odd_charge_tseitin :
    (∀ {v : Nat} (sys : F2ParitySystem v) (w : List (ParityEq v)),
      validF2LinearRefutationBool sys w = true →
      ∀ x : Fin v → Bool, ¬ satisfiesF2System sys x) ∧
    validF2LinearRefutationBool xor4F2System xor4F2System = true ∧
    validF2LinearRefutationBool k4F2System k4F2System = true ∧
    validF2LinearRefutationBool k5F2System k5F2System = true := by
  sorry

/-- Theorem 9 (`W24B.TseitinLDLT.gram_ldlt_and_pseudoexpectation_block_sos_refutation`):
    Denominator-cleared integer `LDL^T` moment-matrix square nonnegativity paired with choice-free
    degree-`d` Sum-of-Squares refutation impossibility. -/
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
       SoSRefutation d axioms → False) := by
  sorry

/-- Theorem 10 (`W24B.B5.b5_facial_reduced_ldlt_lifts_to_full_basis_with_strict_entry_savings`):
    `QuotientBridge.B5` Gram facial reduction: whenever `μ(raw_i + raw_j)` factors through an
    `rFace × rFace` projection `P` (`rFace < rRaw`) whose reduced moment matrix satisfies
    `ValidGramLDLT`, every polynomial on `rawBasis` has `0 ≤ E~[q^2]` at strictly smaller
    `rFace * rFace < rRaw * rRaw` certificate matrix size. -/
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
  sorry

/-- Theorem 11 (`W24B.TseitinLDLT.xor4_coupled_4xor_f2_vs_degree2_sos_separation_and_degree4_rescue`):
    On `xor4Coupled4XorAxioms` (`s0*s1*s2*s3 + 1 = 0, s0*s1 - 1 = 0, s2*s3 - 1 = 0, s_e^2 - 1 = 0`):
    strictly unsatisfiable over `ℤ^4`, admits NO degree-2 `SoSRefutation` (via `5×5 -> 3×3`
    facial-reduced `LDL^T`), and IS refuted at degree 4 (`Nonempty (SoSRefutation 4 ...)`). -/
theorem xor4_coupled_4xor_f2_vs_degree2_sos_separation_and_degree4_rescue :
    (∀ z : Fin 4 → Int, ¬ (∀ f, InList f xor4Coupled4XorAxioms → evalSoSPolyAt f z = 0)) ∧
    (SoSRefutation 2 xor4Coupled4XorAxioms → False) ∧
    Nonempty (SoSRefutation 4 xor4Coupled4XorAxioms) := by
  sorry

/-- Theorem 12 (`W24B.TseitinLDLT.k4_tseitin_degree2_unprovable_vs_degree4_refuted_sharp_threshold`):
    Exact sharp Sum-of-Squares degree threshold on `K_4` odd-total-charge 3-regular Tseitin
    (`k4BalancedSplitAxioms`, all 12 quadratic vertex splits + 6 spin squares):
    NO degree-2 `SoSRefutation` exists (certified via `7×7` correlated `LDL^T` with `sCong = 4`,
    `D = [16, 1, 16, 16, 16, 16, 15]`), whereas an explicit degree-4 `SoSRefutation` refutes `K_4`. -/
theorem k4_tseitin_degree2_unprovable_vs_degree4_refuted_sharp_threshold :
    (∀ x : Fin 6 → Bool, ¬ satisfiesF2System k4F2System x) ∧
    (SoSRefutation 2 k4BalancedSplitAxioms → False) ∧
    Nonempty (SoSRefutation 4 k4BalancedSplitAxioms) := by
  sorry

/-- Theorem 13 (`W24B.TseitinLDLT.k5_4regular_tseitin_f2_refuted_yet_degree4_sos_unprovable`):
    All-odd-charge 4-regular `K_5` Tseitin (`10` edges, `5` degree-4 odd-charge vertices,
    `k5FullDegree4AndSplitAxioms` containing all `10` spin squares, all `5` degree-4 vertex
    equations, and all `15` balanced `2+2` quadratic splits):
    refuted in 1 linear step over `F_2`, YET admits NO degree-4 (nor degree-2) Sum-of-Squares
    refutation (`SoSRefutation 4 k5FullDegree4AndSplitAxioms → False`)! -/
theorem k5_4regular_tseitin_f2_refuted_yet_degree4_sos_unprovable :
    (∀ x : Fin 10 → Bool, ¬ satisfiesF2System k5F2System x) ∧
    (SoSRefutation 2 k5FullDegree4AndSplitAxioms → False) ∧
    (SoSRefutation 4 k5FullDegree4AndSplitAxioms → False) := by
  sorry

/-- Theorem 14 (`#n24b_2` / `K24B_2` Negative `LDL^T` Pivot Rejection):
    The negative-pivot factor `mutantNegPivotPivotsD3` (`D_3 = -15 < 0`) is rejected by both
    `validGramLDLTBool` and `ValidGramLDLT`, and assigns negative value `-3 < 0` to
    `(s_0 + s_1 + s_2)^2`. -/
theorem k24b_2_negative_ldlt_pivot_rejected_and_breaks_square_positivity :
    validGramLDLTBool mutantNegPivotMoments3 deg1Basis3 3 mutantNegPivotFactorL3 mutantNegPivotPivotsD3 = false ∧
    ¬ ValidGramLDLT mutantNegPivotMoments3 deg1Basis3 3 mutantNegPivotFactorL3 mutantNegPivotPivotsD3 ∧
    evalFunctional mutantNegPivotMoments3
      (sosPolyMul [(varExp 3 0 1, 1), (varExp 3 1 1, 1), (varExp 3 2 1, 1)]
                  [(varExp 3 0 1, 1), (varExp 3 1 1, 1), (varExp 3 2 1, 1)]) = -3 := by
  sorry

/-- Theorem 15 (`#n24b_3` / `K24B_3` Omitted Parity Multiplier Detection):
    Full odd-charge 2-XOR triangle `c3Odd2XorFullAxioms` is refuted at degree 2
    (`Nonempty (SoSRefutation 2 c3Odd2XorFullAxioms)`), whereas omitting the 3rd parity clause
    (`c3Odd2XorOmittedThirdAxioms`) admits a valid `LDL^T` degree-2 pseudo-expectation that is
    caught immediately by `annihilatesAllAxiomsBool μ c3Odd2XorFullAxioms = false`. -/
theorem k24b_3_omitted_parity_multiplier_admits_spurious_pseudoexpectation_caught_by_full_ideal :
    Nonempty (SoSRefutation 2 c3Odd2XorFullAxioms) ∧
    (SoSRefutation 2 c3Odd2XorOmittedThirdAxioms → False) ∧
    ∃ μ : Exps 3 → Int,
      0 < evalFunctional μ [(zeroExps 3, 1)] ∧
      annihilatesAllAxiomsBool μ c3Odd2XorOmittedThirdAxioms = true ∧
      annihilatesAllAxiomsBool μ c3Odd2XorFullAxioms = false := by
  sorry

end SplitSoSInterpolationAndTseitinLDLT
