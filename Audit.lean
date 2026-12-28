/-
  Audit.lean — Compile-Time Axiom, `0 Nat.sub`, `ciC.type == ciS.type`, and Definition-Body
  Parity Audit for Track W24B (`w24b_formal_split_sos_interpolation_and_tseitin_ldlt`).
-/
module

import all Solution
public meta import Lean

@[expose] public section

open Lean

def expectedTheorems : List Name :=
  [ `SplitSoSInterpolationAndTseitinLDLT.split_sos_branch_x_invariance
  , `SplitSoSInterpolationAndTseitinLDLT.split_sos_feasible_real_interpolant_sound_and_b5_size_bounded
  , `SplitSoSInterpolationAndTseitinLDLT.monotone_z_split_sos_interpolant_monotone
  , `SplitSoSInterpolationAndTseitinLDLT.monotone_lower_bound_implies_split_sos_dag_lower_bound
  , `SplitSoSInterpolationAndTseitinLDLT.b5_let_dag_sharing_preserves_semantics_and_compresses_tree_ops
  , `SplitSoSInterpolationAndTseitinLDLT.concrete_split_sos_clique_coloring_disjointness_witness
  , `SplitSoSInterpolationAndTseitinLDLT.k24b_coupled_xy_square_breaks_direct_split_evaluator
  , `SplitSoSInterpolationAndTseitinLDLT.f2_parity_sum_refutes_odd_charge_tseitin
  , `SplitSoSInterpolationAndTseitinLDLT.gram_ldlt_and_pseudoexpectation_block_sos_refutation
  , `SplitSoSInterpolationAndTseitinLDLT.b5_facial_reduced_ldlt_lifts_to_full_basis_with_strict_entry_savings
  , `SplitSoSInterpolationAndTseitinLDLT.xor4_coupled_4xor_f2_vs_degree2_sos_separation_and_degree4_rescue
  , `SplitSoSInterpolationAndTseitinLDLT.k4_tseitin_degree2_unprovable_vs_degree4_refuted_sharp_threshold
  , `SplitSoSInterpolationAndTseitinLDLT.k5_4regular_tseitin_f2_refuted_yet_degree4_sos_unprovable
  , `SplitSoSInterpolationAndTseitinLDLT.k24b_2_negative_ldlt_pivot_rejected_and_breaks_square_positivity
  , `SplitSoSInterpolationAndTseitinLDLT.k24b_3_omitted_parity_multiplier_admits_spurious_pseudoexpectation_caught_by_full_ideal
  ]

def permittedAxioms : List Name :=
  [`propext, `Quot.sound]

meta def exprContainsForbiddenConst (e : Expr) : Bool :=
  let forbidden1 := Name.mkStr2 "Nat" "sub"
  let forbidden2 := Name.mkStr2 "Nat" "instSub"
  let forbidden3 := Name.mkStr2 "Lean" "ofReduceBool"
  let forbidden4 := Name.mkStr2 "Classical" "choice"
  e.foldConsts false fun nm acc =>
    acc || nm == forbidden1 || nm == forbidden2 || nm == forbidden3 || nm == forbidden4

#eval show MetaM Unit from do
  let envS := (← getEnv).setExporting false
  let some solModIdx := envS.getModuleIdx? `Solution
    | throwError "Missing module index for Solution"

  let envCRaw ← importModules #[{ module := `Challenge }] {}
  let envC := envCRaw.setExporting false
  let some chalModIdx := envC.getModuleIdx? `Challenge
    | throwError "Missing module index for Challenge"

  let mut observedAxioms : List Name := []
  for thm in expectedTheorems do
    let some ciS := envS.find? thm
      | throwError s!"Missing theorem in Solution: {thm}"
    let some ciC := envC.find? thm
      | throwError s!"Missing theorem in Challenge: {thm}"
    if !(ciC.type == ciS.type) then
      throwError s!"Kernel type mismatch on {thm}:\nChallenge: {ciC.type}\nSolution:  {ciS.type}"
    let axs ← collectAxioms thm
    for ax in axs do
      if !permittedAxioms.contains ax then
        throwError s!"Forbidden axiom {ax} in {thm}"
      if !observedAxioms.contains ax then
        observedAxioms := observedAxioms ++ [ax]
    match ciS with
    | .thmInfo _ => pure ()
    | _ => throwError s!"{thm} is not a theorem"

  let mut checkedChallengeDefs : Nat := 0
  for (nm, ciC) in envC.constants.toList do
    if envC.getModuleIdxFor? nm == some chalModIdx && !expectedTheorems.contains nm then
      checkedChallengeDefs := checkedChallengeDefs + 1
      let some ciS := envS.find? nm
        | throwError s!"Missing Challenge declaration in Solution: {nm}"
      if ciC.levelParams == ciS.levelParams then
        if !(ciC.type == ciS.type) then
          throwError s!"Kernel type mismatch on Challenge declaration {nm}"
        if !(ciC.value? (allowOpaque := true) == ciS.value? (allowOpaque := true)) then
          throwError s!"Kernel definition-body mismatch on Challenge declaration {nm}"
      else
        let macroScopedMatch :=
          ciC.levelParams.length == ciS.levelParams.length &&
          (ciC.levelParams.zip ciS.levelParams).all fun (pC, pS) =>
            pC.hasMacroScopes && pS.hasMacroScopes && pC.eraseMacroScopes == pS.eraseMacroScopes
        if !macroScopedMatch then
          throwError s!"LevelParams mismatch on {nm}"
        let lvlsS := ciS.levelParams.map Level.param
        if !(ciC.instantiateTypeLevelParams lvlsS == ciS.type) then
          throwError s!"Kernel type mismatch after universe alignment on {nm}"
        let valCAligned := (ciC.value? (allowOpaque := true)).map fun v =>
          v.instantiateLevelParams ciC.levelParams lvlsS
        if !(valCAligned == ciS.value? (allowOpaque := true)) then
          throwError s!"Kernel definition-body mismatch after universe alignment on {nm}"

  let mut checkedConsts : Nat := 0
  for (cname, ci) in envS.constants.toList do
    if envS.getModuleIdxFor? cname == some solModIdx then
      checkedConsts := checkedConsts + 1
      if exprContainsForbiddenConst ci.type then
        throwError s!"Forbidden Nat.sub/ofReduceBool/choice in type of {cname}"
      if let some val := ci.value? (allowOpaque := true) then
        if exprContainsForbiddenConst val then
          throwError s!"Forbidden Nat.sub/ofReduceBool/choice in value of {cname}"

  IO.println s!"[AUDIT PASS] All {expectedTheorems.length} SplitSoSInterpolationAndTseitinLDLT theorems verified over choice-free pure Init Lean 4.36.0 (axioms={observedAxioms}, 0 sorry, 0 Classical.choice, 0 native_decide, 0 Nat.sub across {checkedConsts} Solution constants, {checkedChallengeDefs} Challenge definitions body-verified, ciC.type==ciS.type)."
