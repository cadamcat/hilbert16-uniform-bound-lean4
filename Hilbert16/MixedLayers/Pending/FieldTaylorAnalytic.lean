import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Analytic parameter dependence of the field's Taylor coefficients
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Filter
open scoped Topology

private def mixedDirectionalJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (directions : List E) (f : E → ℂ) : E → ℂ :=
  match directions with
  | [] => f
  | d :: rest => fun x => fderiv ℂ (mixedDirectionalJet rest f) x d

private theorem mixedDirectionalJet_analytic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} (hU : IsOpen U) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (directions : List E) :
    AnalyticOnNhd ℂ (mixedDirectionalJet directions f) U := by
  induction directions with
  | nil => exact hf
  | cons d rest ih =>
      exact (ContinuousLinearMap.apply ℂ ℂ d).comp_analyticOnNhd
        (ih.fderiv_of_isOpen hU)

private theorem mixedDirectionalJet_fst_slice
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Set (E × F)}
    (hU : IsOpen U) {f : E × F → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (directions : List E) :
    ∀ x y, (x, y) ∈ U →
      mixedDirectionalJet directions (fun z => f (z, y)) x =
        mixedDirectionalJet (directions.map fun d => (d, 0)) f (x, y) := by
  induction directions with
  | nil => intro x y hxy; rfl
  | cons d rest ih =>
      intro x y hxy
      let V : Set E := {z | (z, y) ∈ U}
      have hV : IsOpen V := hU.preimage (continuous_id.prodMk continuous_const)
      have hfun : EqOn (mixedDirectionalJet rest (fun z => f (z, y)))
          (fun z => mixedDirectionalJet (rest.map fun e => (e, 0)) f (z, y)) V := by
        intro z hz
        exact ih z y hz
      have hderivEq :
          fderiv ℂ (fun z => mixedDirectionalJet rest (fun z => f (z, y)) z) x =
            fderiv ℂ (fun z => mixedDirectionalJet (rest.map fun e => (e, 0)) f (z, y)) x := by
        calc
          _ = fderivWithin ℂ (fun z => mixedDirectionalJet rest (fun z => f (z, y)) z) V x :=
            (fderivWithin_of_isOpen hV hxy).symm
          _ = fderivWithin ℂ (fun z => mixedDirectionalJet (rest.map fun e => (e, 0)) f
              (z, y)) V x := fderivWithin_congr hfun (ih x y hxy)
          _ = _ := fderivWithin_of_isOpen hV hxy
      have hJetAnalytic := mixedDirectionalJet_analytic hU hf (rest.map fun e => (e, 0))
      have hJetDiff : DifferentiableAt ℂ (mixedDirectionalJet (rest.map fun e => (e, 0)) f)
          (x, y) := (hJetAnalytic (x, y) hxy).differentiableAt
      have hmapDiff : DifferentiableAt ℂ (fun z : E => (z, y)) x :=
        (hasFDerivAt_prodMk_left x y).differentiableAt
      have hmapFDeriv : fderiv ℂ (fun z : E => (z, y)) x =
          ContinuousLinearMap.inl ℂ E F := (hasFDerivAt_prodMk_left x y).fderiv
      calc
        _ = fderiv ℂ (fun z => mixedDirectionalJet (rest.map fun e => (e, 0)) f (z, y)) x d :=
          congrArg (fun D => D d) hderivEq
        _ = fderiv ℂ (mixedDirectionalJet (rest.map fun e => (e, 0)) f) (x, y) (d, 0) := by
          change fderiv ℂ (mixedDirectionalJet (rest.map fun e => (e, 0)) f ∘
            (fun z : E => (z, y))) x d = _
          rw [fderiv_comp x hJetDiff hmapDiff, hmapFDeriv]
          simp [ContinuousLinearMap.comp_apply]

private theorem mixedDirectionalJet_snd_slice
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Set (E × F)}
    (hU : IsOpen U) {f : E × F → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (directions : List F) :
    ∀ x y, (x, y) ∈ U →
      mixedDirectionalJet directions (fun z => f (x, z)) y =
        mixedDirectionalJet (directions.map fun d => (0, d)) f (x, y) := by
  induction directions with
  | nil => intro x y hxy; rfl
  | cons d rest ih =>
      intro x y hxy
      let V : Set F := {z | (x, z) ∈ U}
      have hV : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
      have hfun : EqOn (mixedDirectionalJet rest (fun z => f (x, z)))
          (fun z => mixedDirectionalJet (rest.map fun e => (0, e)) f (x, z)) V := by
        intro z hz
        exact ih x z hz
      have hderivEq :
          fderiv ℂ (fun z => mixedDirectionalJet rest (fun z => f (x, z)) z) y =
            fderiv ℂ (fun z => mixedDirectionalJet (rest.map fun e => (0, e)) f (x, z)) y := by
        calc
          _ = fderivWithin ℂ (fun z => mixedDirectionalJet rest (fun z => f (x, z)) z) V y :=
            (fderivWithin_of_isOpen hV hxy).symm
          _ = fderivWithin ℂ (fun z => mixedDirectionalJet (rest.map fun e => (0, e)) f
              (x, z)) V y := fderivWithin_congr hfun (ih x y hxy)
          _ = _ := fderivWithin_of_isOpen hV hxy
      have hJetAnalytic := mixedDirectionalJet_analytic hU hf (rest.map fun e => (0, e))
      have hJetDiff : DifferentiableAt ℂ (mixedDirectionalJet (rest.map fun e => (0, e)) f)
          (x, y) := (hJetAnalytic (x, y) hxy).differentiableAt
      have hmapDiff : DifferentiableAt ℂ (fun z : F => (x, z)) y :=
        (hasFDerivAt_prodMk_right x y).differentiableAt
      have hmapFDeriv : fderiv ℂ (fun z : F => (x, z)) y =
          ContinuousLinearMap.inr ℂ E F := (hasFDerivAt_prodMk_right x y).fderiv
      calc
        _ = fderiv ℂ (fun z => mixedDirectionalJet (rest.map fun e => (0, e)) f (x, z)) y d :=
          congrArg (fun D => D d) hderivEq
        _ = fderiv ℂ (mixedDirectionalJet (rest.map fun e => (0, e)) f) (x, y) (0, d) := by
          change fderiv ℂ (mixedDirectionalJet (rest.map fun e => (0, e)) f ∘
            (fun z : F => (x, z))) y d = _
          rw [fderiv_comp y hJetDiff hmapDiff, hmapFDeriv]
          simp [ContinuousLinearMap.comp_apply]

private theorem mixedDirectionalJet_append {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (directions₁ directions₂ : List E) (f : E → ℂ) :
    mixedDirectionalJet directions₁ (mixedDirectionalJet directions₂ f) =
      mixedDirectionalJet (directions₁ ++ directions₂) f := by
  induction directions₁ with
  | nil => rfl
  | cons d rest ih =>
      funext x
      simp [mixedDirectionalJet, ih]

private theorem mixedIteratedDeriv_joint {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] {U : Set (ℂ × P)} (hU : IsOpen U)
    {f : ℂ × P → ℂ} (hf : AnalyticOnNhd ℂ f U) (n : ℕ) :
    ∀ v η, (v, η) ∈ U →
      iteratedDeriv n (fun z => f (z, η)) v =
        mixedDirectionalJet (List.replicate n ((1 : ℂ), (0 : P))) f (v, η) := by
  induction n with
  | zero => intro v η hv; simp [mixedDirectionalJet]
  | succ n ih =>
      intro v η hv
      rw [iteratedDeriv_succ]
      let V : Set ℂ := {z | (z, η) ∈ U}
      have hV : IsOpen V := hU.preimage (continuous_id.prodMk continuous_const)
      have hnear : (fun z => iteratedDeriv n (fun w => f (w, η)) z) =ᶠ[𝓝 v]
          fun z => mixedDirectionalJet (List.replicate n ((1 : ℂ), (0 : P))) f (z, η) := by
        filter_upwards [hV.mem_nhds hv] with z hz
        exact ih z η hz
      rw [hnear.deriv_eq]
      have hJetAnalytic := mixedDirectionalJet_analytic hU hf
        (List.replicate n ((1 : ℂ), (0 : P)))
      have hcurve : HasFDerivAt (fun z : ℂ => (z, η))
          (ContinuousLinearMap.inl ℂ ℂ P) v := hasFDerivAt_prodMk_left v η
      have hcomp := (hJetAnalytic (v, η) hv).differentiableAt.hasFDerivAt.comp v hcurve
      have hslice : deriv (fun z => mixedDirectionalJet
          (List.replicate n ((1 : ℂ), (0 : P))) f (z, η)) v =
            fderiv ℂ (mixedDirectionalJet (List.replicate n ((1 : ℂ), (0 : P))) f)
              (v, η) (1, 0) := by
        have hderiv := hcomp.hasDerivAt.deriv
        simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using hderiv
      rw [hslice]
      simp [mixedDirectionalJet, List.replicate_succ]

private theorem mixedIteratedDeriv_eqOn_ball {f g : ℂ → ℂ} {x : ℂ} {r : ℝ}
    (hfg : Set.EqOn f g (Metric.ball x r)) :
    ∀ n y, y ∈ Metric.ball x r → iteratedDeriv n f y = iteratedDeriv n g y := by
  intro n
  induction n with
  | zero =>
      intro y hy
      simp only [iteratedDeriv_zero]
      exact hfg hy
  | succ n ih =>
      intro y hy
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hnear : iteratedDeriv n f =ᶠ[𝓝 y] iteratedDeriv n g := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        exact ih z hz
      exact hnear.deriv_eq

private theorem mixedDeriv_div_const (f : ℂ → ℂ) (c x : ℂ) :
    deriv (fun z => f z / c) x = deriv f x / c := by
  change fderiv ℂ (fun z => f z / c) x (1 : ℂ) = _
  rw [div_eq_mul_inv]
  change fderiv ℂ (fun z => f z * c⁻¹) x (1 : ℂ) = _
  have hmul : (fun z => f z * c⁻¹) = fun z => c⁻¹ • f z := by
    funext z
    simp [mul_comm]
  rw [hmul]
  change fderiv ℂ (c⁻¹ • f) x (1 : ℂ) = _
  rw [fderiv_const_smul_field (c := c⁻¹)]
  simp [smul_eq_mul, mul_comm]

private theorem mixedIteratedDeriv_div_const (n : ℕ) (f : ℂ → ℂ) (c : ℂ) :
    iteratedDeriv n (fun x => f x / c) = fun x => iteratedDeriv n f x / c := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
      funext x
      rw [iteratedDeriv_succ, iteratedDeriv_succ, ih, mixedDeriv_div_const]

private theorem complexProfileJet_eq_mixedDirectionalJet {n : ℕ}
    (word : List (Fin n)) (f : ComplexSpace n → ℂ) :
    complexProfileJet word f =
      mixedDirectionalJet (word.map fun i => Pi.single i (1 : ℂ)) f := by
  induction word with
  | nil => rfl
  | cons i rest ih =>
      funext x
      simp only [complexProfileJet, List.map_cons, mixedDirectionalJet]
      rw [ih]

private theorem mixedAppend_empty {n : ℕ} (x : ComplexSpace n) :
    Fin.append x (0 : ComplexSpace 0) = x := by
  have hz : (0 : ComplexSpace 0) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  rw [hz, Fin.append_elim0]
  funext i
  simp

private theorem mixedAppend_empty_apply {n : ℕ} (x : ComplexSpace n) (i : Fin n) :
    Fin.append x (0 : ComplexSpace 0) i = x i := by
  rw [mixedAppend_empty]

/- Proof sketch. On the open set where `‖E‖, ‖H‖ < S.profileRadius`, `‖v‖ < S.stateRadius`
and `‖η - center‖ < S.parameterRadius` (in the damped model `S.stateCenter = 0`,
`S.damped_center h`), the map
`(E, H, v, η) ↦ S.field.value (Fin.append (Fin.append (Fin.append E H) (fun _ => v)) η)` is
analytic (`S.field.analytic` composed with a continuous linear map, `S.larger_room`). A
profile jet `complexProfileJet` is an iterated `fderiv` applied to constant directions, hence
analytic on that open set (`AnalyticOnNhd.fderiv`; compare the private lemmas of
`Pending/TreeWeightAnalytic.lean`). Evaluated at zero profiles it is an analytic function of
`(v, η)`; `iteratedDeriv j` in `v` at `v = 0` of a jointly analytic function is analytic in
`η` (iterate `fderiv` in the state direction, then evaluate). Divide by `∏ (κ i)!`. -/
/-- In the damped model the state Taylor coefficients of every field row
depend analytically on the ordinary parameters. -/
theorem mixedChartField_taylor_analytic (S : MixedSpec) (h : S.damped = true)
    (κ : MixedFastIndex S) (j : ℕ) :
    AnalyticOnNhd ℂ (fun η => iteratedDeriv j (mixedChartField S η κ) 0)
      {η | ‖η - complexify S.parameterCenter‖ < S.parameterRadius} := by
  let m := S.left.count + S.right.count
  let word : List (Fin m) := (List.finRange m).flatMap fun i => List.replicate (κ i) i
  let profileDirs : List (ComplexSpace m) := word.map fun i => Pi.single i (1 : ℂ)
  let liftedProfileDirs : List (ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension)) :=
    profileDirs.map fun d => (d, 0)
  let stateDirs : List (ℂ × ComplexSpace S.ordinaryDimension) :=
    List.replicate j ((1 : ℂ), (0 : ComplexSpace S.ordinaryDimension))
  let liftedStateDirs : List (ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension)) :=
    stateDirs.map fun d => (0, d)
  let jointDirs := liftedStateDirs ++ liftedProfileDirs
  let U : Set (ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension)) :=
    {z | ‖(fun i => z.1 (Fin.castAdd S.right.count i))‖ < S.profileRadius ∧
      ‖(fun i => z.1 (Fin.natAdd S.left.count i))‖ < S.profileRadius ∧
      ‖z.2.1‖ < S.stateRadius ∧
      ‖z.2.2 - complexify S.parameterCenter‖ < S.parameterRadius}
  let K : ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension) →
      ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
    fun z => Fin.append
      (Fin.append
        (Fin.append
          (fun i => z.1 (Fin.castAdd S.right.count i))
          (fun i => z.1 (Fin.natAdd S.left.count i)))
        (fun _ : Fin 1 => z.2.1)) z.2.2
  let G : ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension) → ℂ :=
    fun z => S.field.value (K z)
  let denominator : ℂ := ∏ i : Fin m, ((κ i).factorial : ℂ)
  let parameterRoom : Set (ComplexSpace S.ordinaryDimension) :=
    {η | ‖η - complexify S.parameterCenter‖ < S.parameterRadius}
  have hleftContinuous : Continuous
      (fun z : ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension) =>
        fun i : Fin S.left.count => z.1 (Fin.castAdd S.right.count i)) := by
    fun_prop
  have hrightContinuous : Continuous
      (fun z : ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension) =>
        fun i : Fin S.right.count => z.1 (Fin.natAdd S.left.count i)) := by
    fun_prop
  have hstateContinuous : Continuous
      (fun z : ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension) => z.2.1) := by
    fun_prop
  have hparameterContinuous : Continuous
      (fun z : ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension) => z.2.2) := by
    fun_prop
  have hU : IsOpen U := by
    have hleft : IsOpen {z : ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension) |
        ‖(fun i => z.1 (Fin.castAdd S.right.count i))‖ < S.profileRadius} :=
      isOpen_lt (continuous_norm.comp hleftContinuous) continuous_const
    have hright : IsOpen {z : ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension) |
        ‖(fun i => z.1 (Fin.natAdd S.left.count i))‖ < S.profileRadius} :=
      isOpen_lt (continuous_norm.comp hrightContinuous) continuous_const
    have hstate : IsOpen {z : ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension) |
        ‖z.2.1‖ < S.stateRadius} :=
      isOpen_lt (continuous_norm.comp hstateContinuous) continuous_const
    have hparameter : IsOpen {z : ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension) |
        ‖z.2.2 - complexify S.parameterCenter‖ < S.parameterRadius} :=
      isOpen_lt (continuous_norm.comp (hparameterContinuous.sub continuous_const))
        continuous_const
    change IsOpen
      ({z : ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension) |
        ‖(fun i => z.1 (Fin.castAdd S.right.count i))‖ < S.profileRadius} ∩
      ({z : ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension) |
        ‖(fun i => z.1 (Fin.natAdd S.left.count i))‖ < S.profileRadius} ∩
        ({z : ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension) |
          ‖z.2.1‖ < S.stateRadius} ∩
          {z : ComplexSpace m × (ℂ × ComplexSpace S.ordinaryDimension) |
            ‖z.2.2 - complexify S.parameterCenter‖ < S.parameterRadius})))
    exact hleft.inter (hright.inter (hstate.inter hparameter))
  have hK : AnalyticOnNhd ℂ K U := by
    intro z hz
    refine AnalyticAt.pi fun i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) a
      · refine Fin.addCases (fun a => ?_) (fun b => ?_) a
        · apply ((((ContinuousLinearMap.proj (i := Fin.castAdd S.right.count a) :
            ComplexSpace m →L[ℂ] ℂ).comp
              (ContinuousLinearMap.fst ℂ (ComplexSpace m)
                (ℂ × ComplexSpace S.ordinaryDimension))).analyticAt z).congr)
          filter_upwards [] with y
          simp [Fin.append_left, ContinuousLinearMap.comp_apply]
        · apply ((((ContinuousLinearMap.proj (i := Fin.natAdd S.left.count b) :
            ComplexSpace m →L[ℂ] ℂ).comp
              (ContinuousLinearMap.fst ℂ (ComplexSpace m)
                (ℂ × ComplexSpace S.ordinaryDimension))).analyticAt z).congr)
          filter_upwards [] with y
          simp [Fin.append_left, ContinuousLinearMap.comp_apply]
      · apply (((ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
          (ContinuousLinearMap.snd ℂ (ComplexSpace m)
            (ℂ × ComplexSpace S.ordinaryDimension))).analyticAt z).congr
        filter_upwards [] with y
        simp [Fin.append_left, ContinuousLinearMap.comp_apply]
    · apply ((((ContinuousLinearMap.proj (i := b) :
        ComplexSpace S.ordinaryDimension →L[ℂ] ℂ).comp
          ((ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
            (ContinuousLinearMap.snd ℂ (ComplexSpace m)
              (ℂ × ComplexSpace S.ordinaryDimension)))).analyticAt z).congr)
      filter_upwards [] with y
      simp [Fin.append_right, ContinuousLinearMap.comp_apply]
  have hMaps : MapsTo K U S.field.domain := by
    intro z hz
    rcases hz with ⟨hleft, hright, hstate, hparameter⟩
    have hcenter := S.damped_center h
    change K z ∈ S.field.domain
    exact S.larger_room
      (fun i => z.1 (Fin.castAdd S.right.count i))
      (fun i => z.1 (Fin.natAdd S.left.count i)) z.2.1 z.2.2 hleft hright
      (by simpa [hcenter] using hstate) hparameter
  have hG : AnalyticOnNhd ℂ G U := by
    change AnalyticOnNhd ℂ (fun z => S.field.value (K z)) U
    exact S.field.analytic.comp hK hMaps
  have hJointJet : AnalyticOnNhd ℂ (mixedDirectionalJet jointDirs G) U :=
    mixedDirectionalJet_analytic hU hG jointDirs
  have hParameterRoom : IsOpen parameterRoom := by
    exact isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hZeroMap : AnalyticOnNhd ℂ
      (fun η : ComplexSpace S.ordinaryDimension =>
        ((0 : ComplexSpace m), ((0 : ℂ), η))) parameterRoom := by
    intro η hη
    exact ((ContinuousLinearMap.inr ℂ (ComplexSpace m)
        (ℂ × ComplexSpace S.ordinaryDimension)).comp
      (ContinuousLinearMap.inr ℂ ℂ (ComplexSpace S.ordinaryDimension))).analyticAt η
  have hZeroMaps : MapsTo
      (fun η : ComplexSpace S.ordinaryDimension =>
        ((0 : ComplexSpace m), ((0 : ℂ), η))) parameterRoom U := by
    intro η hη
    rcases hη with hη
    refine ⟨?_, ?_, ?_, hη⟩
    · rw [show (fun i : Fin S.left.count =>
          (0 : ComplexSpace m) (Fin.castAdd S.right.count i)) =
          (0 : ComplexSpace S.left.count) by
          funext i
          simp]
      simpa using S.profileRadius_positive
    · rw [show (fun i : Fin S.right.count =>
          (0 : ComplexSpace m) (Fin.natAdd S.left.count i)) =
          (0 : ComplexSpace S.right.count) by
          funext i
          simp]
      simpa using S.profileRadius_positive
    · change ‖(0 : ℂ)‖ < S.stateRadius
      simpa using S.stateRadius_positive
  have hFinal := hJointJet.comp hZeroMap hZeroMaps
  have hFinalDiv := hFinal.div_const (c := denominator)
  have hProfileJet : AnalyticOnNhd ℂ (mixedDirectionalJet liftedProfileDirs G) U :=
    mixedDirectionalJet_analytic hU hG liftedProfileDirs
  have hCoeff : ∀ η v, ‖v‖ < S.stateRadius →
      ‖η - complexify S.parameterCenter‖ < S.parameterRadius →
      mixedChartField S η κ v =
        mixedDirectionalJet liftedProfileDirs G (0, (v, η)) / denominator := by
    intro η v hv hη
    have hpoint : ((0 : ComplexSpace m), (v, η)) ∈ U := by
      refine ⟨?_, ?_, hv, hη⟩
      · rw [show (fun i : Fin S.left.count =>
            (0 : ComplexSpace m) (Fin.castAdd S.right.count i)) =
            (0 : ComplexSpace S.left.count) by
            funext i
            simp]
        simpa using S.profileRadius_positive
      · rw [show (fun i : Fin S.right.count =>
            (0 : ComplexSpace m) (Fin.natAdd S.left.count i)) =
            (0 : ComplexSpace S.right.count) by
            funext i
            simp]
        simpa using S.profileRadius_positive
    have hRepresentation : mixedChartField S η κ v =
        complexProfileJet word (fun E => G (E, (v, η))) 0 / denominator := by
      let raw : ComplexSpace m → ℂ := fun E => S.field.value
        (Fin.append (Fin.append (Fin.append
          (fun i => E (Fin.castAdd S.right.count i))
          (fun i => E (Fin.natAdd S.left.count i)))
          (fun _ : Fin 1 => v)) η)
      have hraw (E : ComplexSpace m) : raw E = G (E, (v, η)) := rfl
      have hfun : (fun X : ComplexSpace m =>
          raw (Fin.append (m := m) (n := 0) X (0 : ComplexSpace 0))) =
          (fun X : ComplexSpace m => G (X, (v, η))) := by
        funext X
        rw [mixedAppend_empty]
      change complexProfileJet word
        (fun X : ComplexSpace m =>
          raw (Fin.append (m := m) (n := 0) X (0 : ComplexSpace 0))
        ) 0 / denominator = complexProfileJet word (fun E => G (E, (v, η))) 0 / denominator
      rw [hfun]
    rw [hRepresentation, complexProfileJet_eq_mixedDirectionalJet]
    exact congrArg (fun x : ℂ => x / denominator)
      (mixedDirectionalJet_fst_slice hU hG profileDirs 0 (v, η) hpoint)
  have hRestrictedJet : AnalyticOnNhd ℂ
      (fun q : ℂ × ComplexSpace S.ordinaryDimension =>
        mixedDirectionalJet liftedProfileDirs G (0, q))
      {q | ((0 : ComplexSpace m), q) ∈ U} := by
    have hEmbedding : AnalyticOnNhd ℂ
        (fun q : ℂ × ComplexSpace S.ordinaryDimension => ((0 : ComplexSpace m), q))
        {q | ((0 : ComplexSpace m), q) ∈ U} := by
      intro q hq
      exact (ContinuousLinearMap.inr ℂ (ComplexSpace m)
        (ℂ × ComplexSpace S.ordinaryDimension)).analyticAt q
    have hEmbeddingMaps : MapsTo
        (fun q : ℂ × ComplexSpace S.ordinaryDimension => ((0 : ComplexSpace m), q))
        {q | ((0 : ComplexSpace m), q) ∈ U} U := by
      intro q hq
      exact hq
    exact hProfileJet.comp hEmbedding hEmbeddingMaps
  have hRestrictedOpen : IsOpen
      {q : ℂ × ComplexSpace S.ordinaryDimension |
        ((0 : ComplexSpace m), q) ∈ U} := by
    exact hU.preimage (continuous_const.prodMk continuous_id)
  apply hFinalDiv.congr hParameterRoom
  intro η hη
  change mixedDirectionalJet jointDirs G (0, ((0 : ℂ), η)) / denominator =
    iteratedDeriv j (mixedChartField S η κ) 0
  have hCoeffBall : Set.EqOn (mixedChartField S η κ)
      (fun v => mixedDirectionalJet liftedProfileDirs G (0, (v, η)) / denominator)
      (Metric.ball (0 : ℂ) S.stateRadius) := by
    intro v hv
    exact hCoeff η v (by simpa [Metric.mem_ball] using hv) hη
  have hiter := mixedIteratedDeriv_eqOn_ball hCoeffBall j
    (0 : ℂ) (by simp [Metric.mem_ball, S.stateRadius_positive])
  rw [hiter, mixedIteratedDeriv_div_const j
    (fun v => mixedDirectionalJet liftedProfileDirs G (0, (v, η))) denominator]
  change mixedDirectionalJet jointDirs G (0, ((0 : ℂ), η)) / denominator =
    (iteratedDeriv j (fun v => mixedDirectionalJet liftedProfileDirs G (0, (v, η))) 0) /
      denominator
  have hpoint : ((0 : ComplexSpace m), ((0 : ℂ), η)) ∈ U := by
    refine ⟨?_, ?_, ?_, hη⟩
    · rw [show (fun i : Fin S.left.count =>
          (0 : ComplexSpace m) (Fin.castAdd S.right.count i)) =
          (0 : ComplexSpace S.left.count) by
          funext i
          simp]
      simpa using S.profileRadius_positive
    · rw [show (fun i : Fin S.right.count =>
          (0 : ComplexSpace m) (Fin.natAdd S.left.count i)) =
          (0 : ComplexSpace S.right.count) by
          funext i
          simp]
      simpa using S.profileRadius_positive
    · simpa using S.stateRadius_positive
  have hstate := mixedIteratedDeriv_joint hRestrictedOpen hRestrictedJet j
    (0 : ℂ) η (by simpa using hpoint)
  have hslice := mixedDirectionalJet_snd_slice hU hProfileJet stateDirs
    (0 : ComplexSpace m) ((0 : ℂ), η) hpoint
  rw [hstate, hslice, mixedDirectionalJet_append]

end Hilbert16.MixedLayers
