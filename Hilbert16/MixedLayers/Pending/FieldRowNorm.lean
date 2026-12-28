import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFieldBound
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ExpWeightSum
/-!
# Norms of the state rows of the reduced field
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Set
open scoped ENNReal NNReal

private def fieldRowJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (directions : List E) (f : E → ℂ) : E → ℂ :=
  match directions with
  | [] => f
  | d :: rest => fun x => fderiv ℂ (fieldRowJet rest f) x d

private theorem fieldRowJet_analytic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} (hU : IsOpen U) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (directions : List E) :
    AnalyticOnNhd ℂ (fieldRowJet directions f) U := by
  induction directions with
  | nil => exact hf
  | cons d rest ih =>
      exact (ContinuousLinearMap.apply ℂ ℂ d).comp_analyticOnNhd
        (ih.fderiv_of_isOpen hU)

private theorem fieldRowJet_fst_slice
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Set (E × F)}
    (hU : IsOpen U) {f : E × F → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (directions : List E) :
    ∀ x y, (x, y) ∈ U →
      fieldRowJet directions (fun z => f (z, y)) x =
        fieldRowJet (directions.map fun d => (d, 0)) f (x, y) := by
  induction directions with
  | nil => intro x y hxy; rfl
  | cons d rest ih =>
      intro x y hxy
      let V : Set E := {z | (z, y) ∈ U}
      have hV : IsOpen V := hU.preimage (continuous_id.prodMk continuous_const)
      have hfun : EqOn (fieldRowJet rest (fun z => f (z, y)))
          (fun z => fieldRowJet (rest.map fun e => (e, 0)) f (z, y)) V := by
        intro z hz
        exact ih z y hz
      have hderivEq :
          fderiv ℂ (fun z => fieldRowJet rest (fun z => f (z, y)) z) x =
            fderiv ℂ (fun z => fieldRowJet (rest.map fun e => (e, 0)) f (z, y)) x := by
        calc
          _ = fderivWithin ℂ (fun z => fieldRowJet rest (fun z => f (z, y)) z) V x :=
            (fderivWithin_of_isOpen hV hxy).symm
          _ = fderivWithin ℂ (fun z => fieldRowJet (rest.map fun e => (e, 0)) f
              (z, y)) V x := fderivWithin_congr hfun (ih x y hxy)
          _ = _ := fderivWithin_of_isOpen hV hxy
      have hjet := fieldRowJet_analytic hU hf (rest.map fun e => (e, 0))
      have hjetDiff : DifferentiableAt ℂ (fieldRowJet (rest.map fun e => (e, 0)) f)
          (x, y) := (hjet (x, y) hxy).differentiableAt
      have hmapDiff : DifferentiableAt ℂ (fun z : E => (z, y)) x :=
        (hasFDerivAt_prodMk_left x y).differentiableAt
      have hmapFDeriv : fderiv ℂ (fun z : E => (z, y)) x =
          ContinuousLinearMap.inl ℂ E F := (hasFDerivAt_prodMk_left x y).fderiv
      calc
        _ = fderiv ℂ (fun z => fieldRowJet (rest.map fun e => (e, 0)) f (z, y)) x d :=
          congrArg (fun D => D d) hderivEq
        _ = fderiv ℂ (fieldRowJet (rest.map fun e => (e, 0)) f) (x, y) (d, 0) := by
          change fderiv ℂ (fieldRowJet (rest.map fun e => (e, 0)) f ∘
            (fun z : E => (z, y))) x d = _
          rw [fderiv_comp x hjetDiff hmapDiff, hmapFDeriv]
          simp [ContinuousLinearMap.comp_apply]

private theorem complexProfileJet_eq_fieldRowJet {n : ℕ}
    (word : List (Fin n)) (f : ComplexSpace n → ℂ) :
    complexProfileJet word f =
      fieldRowJet (word.map fun i => Pi.single i (1 : ℂ)) f := by
  induction word with
  | nil => rfl
  | cons i rest ih =>
      funext x
      simp only [complexProfileJet, List.map_cons, fieldRowJet]
      rw [ih]

private def fieldRowArgument (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension)
    (x : ComplexSpace (S.left.count + S.right.count) × ℂ) :
    ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append x.1 (fun _ : Fin 1 => x.2)) η

private theorem fieldRowArgument_analyticAt (S : MixedSpec)
    (η : ComplexSpace S.ordinaryDimension)
    (x₀ : ComplexSpace (S.left.count + S.right.count) × ℂ) :
    AnalyticAt ℂ (fieldRowArgument S η) x₀ := by
  let n := S.left.count + S.right.count
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · have hcoord :
          AnalyticAt ℂ (fun x : ComplexSpace n × ℂ => x.1 k) x₀ :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k).comp
          (ContinuousLinearMap.fst ℂ (ComplexSpace n) ℂ)).analyticAt x₀
      simpa [fieldRowArgument, Fin.append_left, Fin.append_right] using hcoord
    · have hcoord : AnalyticAt ℂ (fun x : ComplexSpace n × ℂ => x.2) x₀ :=
        (ContinuousLinearMap.snd ℂ (ComplexSpace n) ℂ).analyticAt x₀
      simpa [fieldRowArgument, Fin.append_left, Fin.append_right] using hcoord
  · simpa [fieldRowArgument, Fin.append_right] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexSpace n × ℂ => η j) x₀)

private theorem mixedChartField_state_analytic_local (S : MixedSpec)
    (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) (κ : MixedFastIndex S) :
    AnalyticOnNhd ℂ (mixedChartField S η κ) (Metric.ball 0 S.stateRadius) := by
  let n := S.left.count + S.right.count
  let leftPart : ComplexSpace n × ℂ → ComplexSpace S.left.count :=
    fun x i => x.1 (Fin.castAdd S.right.count i)
  let rightPart : ComplexSpace n × ℂ → ComplexSpace S.right.count :=
    fun x i => x.1 (Fin.natAdd S.left.count i)
  let U : Set (ComplexSpace n × ℂ) :=
    {x | ‖leftPart x‖ < S.profileRadius ∧ ‖rightPart x‖ < S.profileRadius ∧
      ‖x.2‖ < S.stateRadius}
  have hleftC : Continuous leftPart := by fun_prop
  have hrightC : Continuous rightPart := by fun_prop
  have hstateC : Continuous (fun x : ComplexSpace n × ℂ => x.2) := by fun_prop
  have hU : IsOpen U := by
    have hleft : IsOpen {x | ‖leftPart x‖ < S.profileRadius} :=
      isOpen_lt (continuous_norm.comp hleftC) continuous_const
    have hright : IsOpen {x | ‖rightPart x‖ < S.profileRadius} :=
      isOpen_lt (continuous_norm.comp hrightC) continuous_const
    have hstate : IsOpen {x : ComplexSpace n × ℂ | ‖x.2‖ < S.stateRadius} :=
      isOpen_lt (continuous_norm.comp hstateC) continuous_const
    have hsets : U = {x | ‖leftPart x‖ < S.profileRadius} ∩
        ({x | ‖rightPart x‖ < S.profileRadius} ∩ {x | ‖x.2‖ < S.stateRadius}) := by
      ext x
      simp [U]
    rw [hsets]
    exact hleft.inter (hright.inter hstate)
  have hcenter : (S.stateCenter : ℂ) = 0 := by rw [S.damped_center h]; simp
  have hArg : ∀ x ∈ U, fieldRowArgument S η x ∈ S.field.domain := by
    intro x hx
    have happend : Fin.append (leftPart x) (rightPart x) = x.1 := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [leftPart]
      · simp [rightPart]
    have hstate : ‖x.2 - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      rw [hcenter, sub_zero]
      exact hx.2.2
    have hroom := S.larger_room (leftPart x) (rightPart x) x.2 η hx.1 hx.2.1 hstate hη
    simpa [fieldRowArgument, happend] using hroom
  let F : ComplexSpace n × ℂ → ℂ := fun x => S.field.value (fieldRowArgument S η x)
  have hF : AnalyticOnNhd ℂ F U :=
    S.field.analytic.comp (fun x _ => fieldRowArgument_analyticAt S η x) hArg
  let word : List (Fin n) := (List.finRange n).flatMap fun i => List.replicate (κ i) i
  let directions : List (ComplexSpace n) := word.map fun i => Pi.single i (1 : ℂ)
  let liftedDirections : List (ComplexSpace n × ℂ) :=
    directions.map fun d => (d, 0)
  have hjet : AnalyticOnNhd ℂ (fieldRowJet liftedDirections F) U :=
    fieldRowJet_analytic hU hF liftedDirections
  have hinc : AnalyticOnNhd ℂ (fun z : ℂ => ((0 : ComplexSpace n), z))
      (Metric.ball 0 S.stateRadius) := by
    intro z hz
    fun_prop
  have hincMap : Set.MapsTo (fun z : ℂ => ((0 : ComplexSpace n), z))
      (Metric.ball 0 S.stateRadius) U := by
    intro z hz
    refine ⟨?_, ?_⟩
    · change ‖leftPart ((0 : ComplexSpace n), z)‖ < S.profileRadius
      rw [show leftPart ((0 : ComplexSpace n), z) = 0 by ext i; simp [leftPart]]
      simpa using S.profileRadius_positive
    · refine ⟨?_, ?_⟩
      · change ‖rightPart ((0 : ComplexSpace n), z)‖ < S.profileRadius
        rw [show rightPart ((0 : ComplexSpace n), z) = 0 by ext i; simp [rightPart]]
        simpa using S.profileRadius_positive
      · have hz' : ‖z‖ < S.stateRadius := by
          simpa [Metric.mem_ball, dist_zero_right] using hz
        change ‖z‖ < S.stateRadius
        exact hz'
  have hjetComp : AnalyticOnNhd ℂ
      (fun z : ℂ => fieldRowJet liftedDirections F (0, z))
      (Metric.ball 0 S.stateRadius) := hjet.comp hinc hincMap
  let denominator : ℂ := ∏ i : Fin n, ((κ i).factorial : ℂ)
  have hvalue (z : ℂ) (hz : z ∈ Metric.ball 0 S.stateRadius) :
      mixedChartField S η κ z = fieldRowJet liftedDirections F (0, z) / denominator := by
    have hzU : ((0 : ComplexSpace n), z) ∈ U := hincMap hz
    have hslice := fieldRowJet_fst_slice hU hF directions (0 : ComplexSpace n) z hzU
    have hzero0 : (0 : ComplexSpace 0) = Fin.elim0 := Subsingleton.elim _ _
    rw [mixedChartField, profileTaylorCoefficient]
    simp [hzero0, Fin.append_elim0, Function.comp_def]
    have hprofile :
        (fun X : ComplexSpace n =>
          S.field.value
            (Fin.append
              (Fin.append
                (Fin.append
                  (fun i : Fin S.left.count => X (Fin.castAdd S.right.count i))
                  (fun i : Fin S.right.count => X (Fin.natAdd S.left.count i)))
                (fun _ : Fin 1 => z))
              η)) =
        (fun X => F (X, z)) := by
      funext X
      have hsplit :
          Fin.append (fun i : Fin S.left.count => X (Fin.castAdd S.right.count i))
            (fun i : Fin S.right.count => X (Fin.natAdd S.left.count i)) = X := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      simp [F, fieldRowArgument, hsplit]
    rw [hprofile, complexProfileJet_eq_fieldRowJet]
    simpa [directions, liftedDirections, F, fieldRowArgument, word, denominator] using
      congrArg (fun a : ℂ => a / denominator) hslice
  have hEqOn : EqOn (fun z : ℂ => fieldRowJet liftedDirections F (0, z) / denominator)
      (mixedChartField S η κ) (Metric.ball 0 S.stateRadius) := by
    intro z hz
    exact (hvalue z hz).symm
  exact (hjetComp.div_const).congr (Metric.isOpen_ball) hEqOn

private theorem fastTaylor_norm_le_local (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) (κ : MixedFastIndex S)
    (j : ℕ) :
    ‖fastTaylor S η κ j‖ ≤ S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree κ *
      (2 / S.stateRadius) ^ j := by
  have hB := S.field.bound_positive
  have hR := S.profileRadius_positive
  have hRs := S.stateRadius_positive
  by_cases hκ : κ = 0
  · have hz : fastField S η κ = fun _ => 0 := by simp [fastField, hκ]
    rw [fastTaylor, hz]
    have h0 : iteratedDeriv j (fun _ : ℂ => (0 : ℂ)) 0 = 0 := by
      cases j with
      | zero => simp
      | succ j => simp [iteratedDeriv_const]
    rw [h0, zero_div, norm_zero]
    positivity
  have hfield : fastField S η κ = mixedChartField S η κ := by simp [fastField, hκ]
  rw [fastTaylor, hfield, norm_div]
  have hcenter : (S.stateCenter : ℂ) = 0 := by rw [S.damped_center h]; simp
  set C := S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree κ with hC
  have hr : 0 < S.stateRadius / 2 := by positivity
  have han := mixedChartField_state_analytic_local S h hη κ
  have hdiff : DifferentiableOn ℂ (mixedChartField S η κ)
      (closure (Metric.ball (0 : ℂ) (S.stateRadius / 2))) := by
    rw [closure_ball _ hr.ne']
    intro z hz
    refine (han z ?_).differentiableAt.differentiableWithinAt
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) (S.stateRadius / 2),
      ‖mixedChartField S η κ z‖ ≤ C := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    apply mixedChartField_norm_le S hη
    rw [hcenter, sub_zero, hz]
    linarith
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    hdiff.diffContOnCl hsphere
  have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [Complex.norm_natCast, div_le_iff₀ hfac]
  calc
    _ ≤ (j.factorial : ℝ) * C / (S.stateRadius / 2) ^ j := hcauchy
    _ = C * (2 / S.stateRadius) ^ j * (j.factorial : ℝ) := by
      rw [div_pow, div_pow]
      field_simp

private def finConsEquiv (n : ℕ) : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv := by
    rintro ⟨a, b⟩
    simp
  right_inv := by
    intro f
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp

private theorem tsum_piDegree (r : ℝ≥0∞) :
    ∀ n : ℕ, (∑' f : Fin n → ℕ, r ^ (∑ i, f i)) = ((1 - r)⁻¹) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (∑' f : Fin (n + 1) → ℕ, r ^ (∑ i, f i)) =
            ∑' p : ℕ × (Fin n → ℕ), r ^ (p.1 + ∑ i, p.2 i) := by
              rw [← (finConsEquiv n).tsum_eq (fun f : Fin (n + 1) → ℕ => r ^ (∑ i, f i))]
              refine tsum_congr fun p => ?_
              simp [finConsEquiv, Fin.sum_univ_succ]
        _ = ∑' p : ℕ × (Fin n → ℕ), r ^ p.1 * r ^ (∑ i, p.2 i) := by
              refine tsum_congr fun p => ?_
              rw [pow_add]
        _ = ∑' k : ℕ, ∑' f : Fin n → ℕ, r ^ k * r ^ (∑ i, f i) := by
              rw [ENNReal.tsum_prod']
        _ = ∑' k : ℕ, r ^ k * (∑' f : Fin n → ℕ, r ^ (∑ i, f i)) := by
              refine tsum_congr fun k => ?_
              rw [ENNReal.tsum_mul_left]
        _ = ∑' k : ℕ, r ^ k * ((1 - r)⁻¹) ^ n := by rw [ih]
        _ = ((1 - r)⁻¹) ^ (n + 1) := by
              rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, pow_succ]
              ring

private theorem tsum_expWeight_local {n : ℕ} (w : ℝ≥0) :
    ∑' d : Fin n →₀ ℕ, expWeight w d = ((1 - (w : ℝ≥0∞))⁻¹) ^ n := by
  rw [← Finsupp.equivFunOnFinite.symm.tsum_eq
    (fun d : Fin n →₀ ℕ => expWeight w d)]
  change (∑' f : Fin n → ℕ, (w : ℝ≥0∞) ^ (∑ i, f i)) = _
  exact tsum_piDegree (w : ℝ≥0∞) n

/- Proof sketch. `PowerSeries.coeff m (fieldSer S η) = ser (fun κ => fastTaylor S η κ m)`
(`fieldSer`, `taylorSeries`, `PowerSeries.coeff_mk`; `fastTaylor` is literally the same
quotient). For an exponent `d`: if `d = 0` the coefficient is `fastTaylor S η 0 m = 0`
(`fastField` has a zero row at `κ = 0`, `iteratedDeriv` of the zero function); otherwise
`fastTaylor_norm_le` (FastFieldBound.lean) gives
`‖coeff‖ * w ^ |d| ≤ B (2/R_s)^m (2/R_p)^|d| w^|d| = B (2/R_s)^m q^|d|` (`hq`, `mul_pow`).
So each indicator term is at most `B' σ^m * (if d = 0 then 0 else q ^ |d|)` in `ℝ≥0∞`
(`ENNReal.ofReal`/`Real.toNNReal` coercions, `ENNReal.coe_le_coe`). Sum:
`∑' d, (if d = 0 then 0 else q ^ |d|) = ∑' d, expWeight q d - 1` (`ENNReal.tsum_eq_add_tsum_ite 0`,
`expWeight q 0 = 1`, `ENNReal.add_sub_cancel_left`), and `tsum_expWeight`
(Pending/ExpWeightSum.lean) with `hq1`. Factor out the constant (`ENNReal.tsum_mul_left`). -/
/-- The weighted norm of a state row of the reduced field is small with the fast weight. -/
theorem snorm_fieldSer_le (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    (T : Set (MixedFastIndex S)) (w q : ℝ≥0) (hq : (q : ℝ) = 2 * w / S.profileRadius)
    (hq1 : q < 1) (m : ℕ) :
    snorm T w (PowerSeries.coeff m (fieldSer S η)) ≤
      (S.field.bound.toNNReal : ℝ≥0∞) * ((2 / S.stateRadius).toNNReal : ℝ≥0∞) ^ m *
        (((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1) := by
  classical
  let n := S.left.count + S.right.count
  let ρp : ℝ≥0 := (2 / S.profileRadius).toNNReal
  let ρs : ℝ≥0 := (2 / S.stateRadius).toNNReal
  let B : ℝ≥0∞ := (S.field.bound.toNNReal : ℝ≥0∞)
  let σ : ℝ≥0∞ := (ρs : ℝ≥0∞)
  let C : ℝ≥0∞ := B * σ ^ m

  have hρp : (ρp : ℝ) = 2 / S.profileRadius := by
    exact Real.coe_toNNReal _ (div_nonneg (by norm_num) S.profileRadius_positive.le)
  have hρs : (ρs : ℝ) = 2 / S.stateRadius := by
    exact Real.coe_toNNReal _ (div_nonneg (by norm_num) S.stateRadius_positive.le)
  have hρpw : ρp * w = q := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, hρp]
    calc
      (2 / S.profileRadius) * (w : ℝ) = 2 * (w : ℝ) / S.profileRadius := by ring
      _ = (q : ℝ) := hq.symm

  have hcoeff (d : Fin n →₀ ℕ) :
      MvPowerSeries.coeff d (PowerSeries.coeff m (fieldSer S η)) =
        fastTaylor S η (⇑d) m := by
    have hd : Finsupp.equivFunOnFinite.symm (⇑d) = d :=
      Finsupp.equivFunOnFinite.symm_apply_apply d
    rw [← hd]
    change cf (PowerSeries.coeff m (fieldSer S η)) (⇑d) = _
    rw [fieldSer, taylorSeries, PowerSeries.coeff_mk, cf_ser]
    rfl

  have hcoeffBound (d : Fin n →₀ ℕ) :
      ‖fastTaylor S η (⇑d) m‖₊ ≤ S.field.bound.toNNReal * ρs ^ m * ρp ^ additiveFastDegree ⇑d := by
    have hTaylor := fastTaylor_norm_le_local S h hη (⇑d) m
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm]
    rw [Real.coe_toNNReal _ S.field.bound_positive.le, hρs, hρp]
    calc
      ‖fastTaylor S η (⇑d) m‖ ≤
          S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree ⇑d *
            (2 / S.stateRadius) ^ m := hTaylor
      _ = S.field.bound * (2 / S.stateRadius) ^ m *
          (2 / S.profileRadius) ^ additiveFastDegree ⇑d := by ring

  have hρpwENN : (ρp : ℝ≥0∞) * (w : ℝ≥0∞) = (q : ℝ≥0∞) := by
    exact_mod_cast hρpw

  have hfastTaylorZero : fastTaylor S η (0 : MixedFastIndex S) m = 0 := by
    cases m with
    | zero => simp [fastTaylor, fastField]
    | succ m => simp [fastTaylor, fastField, iteratedDeriv_const]

  have hterm (d : Fin n →₀ ℕ) :
      (‖fastTaylor S η (⇑d) m‖₊ : ℝ≥0∞) * expWeight w d ≤
        C * (q : ℝ≥0∞) ^ additiveFastDegree ⇑d := by
    have hcoef := ENNReal.coe_le_coe.mpr (hcoeffBound d)
    calc
      (‖fastTaylor S η (⇑d) m‖₊ : ℝ≥0∞) * expWeight w d ≤
          ((S.field.bound.toNNReal * ρs ^ m * ρp ^ additiveFastDegree ⇑d : ℝ≥0) : ℝ≥0∞) *
            (w : ℝ≥0∞) ^ additiveFastDegree ⇑d := by
              exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = C * (q : ℝ≥0∞) ^ additiveFastDegree ⇑d := by
          simp only [expWeight, ENNReal.coe_mul, ENNReal.coe_pow]
          calc
            _ = ((S.field.bound.toNNReal : ℝ≥0∞) * (ρs : ℝ≥0∞) ^ m) *
                ((ρp : ℝ≥0∞) ^ additiveFastDegree ⇑d *
                  (w : ℝ≥0∞) ^ additiveFastDegree ⇑d) := by ac_rfl
            _ = ((S.field.bound.toNNReal : ℝ≥0∞) * (ρs : ℝ≥0∞) ^ m) *
                (((ρp : ℝ≥0∞) * (w : ℝ≥0∞)) ^ additiveFastDegree ⇑d) := by
                  rw [← mul_pow]
            _ = C * (q : ℝ≥0∞) ^ additiveFastDegree ⇑d := by
                  rw [hρpwENN]

  have hsumBound :
      (∑' d : Fin n →₀ ℕ,
        {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
          (fun d => (‖fastTaylor S η (⇑d) m‖₊ : ℝ≥0∞) * expWeight w d) d) ≤
        C * ∑' d : Fin n →₀ ℕ,
          (if d = 0 then 0 else (q : ℝ≥0∞) ^ additiveFastDegree ⇑d) := by
    calc
      _ ≤ ∑' d : Fin n →₀ ℕ,
          C * (if d = 0 then 0 else (q : ℝ≥0∞) ^ additiveFastDegree ⇑d) := by
            refine ENNReal.tsum_le_tsum fun d => ?_
            by_cases hdT : ⇑d ∈ T
            · have hdTs : d ∈ {d : Fin n →₀ ℕ | ⇑d ∈ T} := hdT
              rw [Set.indicator_of_mem hdTs]
              by_cases hd : d = 0
              · subst d
                simp [hfastTaylorZero]
              · simpa [hd] using hterm d
            · have hdTs : d ∉ {d : Fin n →₀ ℕ | ⇑d ∈ T} := by simpa using hdT
              rw [Set.indicator_of_notMem hdTs]
              exact bot_le
      _ = C * ∑' d : Fin n →₀ ℕ,
          (if d = 0 then 0 else (q : ℝ≥0∞) ^ additiveFastDegree ⇑d) := by
            rw [ENNReal.tsum_mul_left]

  have hexp :
      ∑' d : Fin n →₀ ℕ, expWeight q d =
        ((1 - (q : ℝ≥0∞))⁻¹) ^ n := by
    simpa [expWeight, additiveFastDegree] using (tsum_expWeight_local (n := n) q)

  have hsplit :=
    ENNReal.tsum_eq_add_tsum_ite (f := fun d : Fin n →₀ ℕ => expWeight q d)
      (0 : Fin n →₀ ℕ)
  have hclassEq :
      ∑' d : Fin n →₀ ℕ,
          @ite (ℝ≥0∞) (d = 0) (Classical.propDecidable _) 0 (expWeight q d) =
        ∑' d : Fin n →₀ ℕ,
          (if d = 0 then 0 else (q : ℝ≥0∞) ^ additiveFastDegree ⇑d) := by
    refine tsum_congr (fun d : Fin n →₀ ℕ => ?_)
    by_cases hd : d = 0 <;> simp [hd, expWeight, additiveFastDegree]
  have hsplit' :
      1 + ∑' d : Fin n →₀ ℕ,
          (if d = 0 then 0 else (q : ℝ≥0∞) ^ additiveFastDegree ⇑d) =
        ((1 - (q : ℝ≥0∞))⁻¹) ^ n := by
    have hsplitA :
        1 + ∑' d : Fin n →₀ ℕ,
            (if d = 0 then 0 else (q : ℝ≥0∞) ^ additiveFastDegree ⇑d) =
          ∑' d : Fin n →₀ ℕ, expWeight q d := by
      calc
        _ = expWeight q 0 +
              ∑' d : Fin n →₀ ℕ,
                @ite (ℝ≥0∞) (d = 0) (Classical.propDecidable _) 0 (expWeight q d) := by
          rw [show expWeight q 0 = 1 by simp [expWeight, additiveFastDegree], hclassEq.symm]
        _ = _ := hsplit.symm
    exact hsplitA.trans hexp
  have hsplit'' :
      (∑' d : Fin n →₀ ℕ,
          (if d = 0 then 0 else (q : ℝ≥0∞) ^ additiveFastDegree ⇑d)) + 1 =
        ((1 - (q : ℝ≥0∞))⁻¹) ^ n := by
    simpa [add_comm] using hsplit'
  have hexcl :
      ∑' d : Fin n →₀ ℕ,
          (if d = 0 then 0 else (q : ℝ≥0∞) ^ additiveFastDegree ⇑d) =
        ((1 - (q : ℝ≥0∞))⁻¹) ^ n - 1 := by
    exact ENNReal.eq_sub_of_add_eq (by simp) hsplit''

  have hsnorm :
      snorm T w (PowerSeries.coeff m (fieldSer S η)) =
        ∑' d : Fin n →₀ ℕ,
          {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
            (fun d => (‖fastTaylor S η (⇑d) m‖₊ : ℝ≥0∞) * expWeight w d) d := by
    have hfun :
        (fun d : Fin n →₀ ℕ =>
          (‖MvPowerSeries.coeff d (PowerSeries.coeff m (fieldSer S η))‖₊ : ℝ≥0∞) *
            expWeight w d) =
        (fun d : Fin n →₀ ℕ =>
          (‖fastTaylor S η (⇑d) m‖₊ : ℝ≥0∞) * expWeight w d) := by
      funext d
      rw [hcoeff d]
    unfold snorm
    dsimp [n]
    rw [hfun]
  rw [hsnorm]
  calc
    _ ≤ C * (((1 - (q : ℝ≥0∞))⁻¹) ^ n - 1) := by
      rw [← hexcl]
      exact hsumBound
    _ = (S.field.bound.toNNReal : ℝ≥0∞) *
          ((2 / S.stateRadius).toNNReal : ℝ≥0∞) ^ m *
          (((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1) := by
      simp [C, B, σ, ρs, n]

end Hilbert16.MixedLayers
