import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SelectedOldAngularEstimates
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Absorption of free-path factors in the retained angular buffer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

private theorem scale_over_polynomial (p : ℕ) {weight : ℝ} (nonnegative : 0 ≤ weight) :
    ∃ U : ℝ, ∀ x ≥ U, weight * x ≤ Real.exp x / (1 + x) ^ p := by
  have limit := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (p + 1)).const_mul
    (weight * (2 : ℝ) ^ p)
  have eventuallySmall : ∀ᶠ x : ℝ in atTop,
      weight * (2 : ℝ) ^ p * (x ^ (p + 1) * Real.exp (-x)) ≤ 1 := by
    exact limit.eventually (Iic_mem_nhds (by simp : weight * (2 : ℝ) ^ p * 0 < 1))
  obtain ⟨U, late⟩ := eventually_atTop.mp (eventuallySmall.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨U, fun x hx => ?_⟩
  obtain ⟨small, large⟩ := late x hx
  have px : 0 ≤ x := zero_le_one.trans large
  have hp : (1 + x) ^ p ≤ (2 * x) ^ p := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have factor : (weight * x) * (1 + x) ^ p * Real.exp (-x) ≤ 1 := by
    calc
      _ ≤ (weight * x) * (2 * x) ^ p * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_nonneg nonnegative px))
          (Real.exp_nonneg _)
      _ = weight * (2 : ℝ) ^ p * (x ^ (p + 1) * Real.exp (-x)) := by
        rw [mul_pow, pow_succ]
        ring
      _ ≤ 1 := small
  apply (le_div_iff₀ (pow_pos (by positivity : 0 < 1 + x) _)).2
  calc
    (weight * x) * (1 + x) ^ p =
        ((weight * x) * (1 + x) ^ p * Real.exp (-x)) * Real.exp x := by
      rw [mul_assoc ((weight * x) * (1 + x) ^ p), Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _), mul_one]
    _ ≤ Real.exp x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right factor (Real.exp_nonneg x)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Retained scales on the actual angular room dominate any fixed
multiple of a later reference logarithm at one common numerical
threshold. Source: `02-flags.tex:636–697`, `04-calculus.tex:588–605`. -/
private theorem retainedBuffer_dominates_log_numerical (tests : ControlledPacketTests F b R ι)
    (r l : Fin m) (ordered : r ≤ l) {weight : ℝ} (nonnegative : 0 ≤ weight) :
    ∃ far : RateThreshold m, CommonFar tests far ∧
      ∀ i sign j z, j ≤ r → z ∈ ((tests.test i).geometry.room sign j).domain →
        far.Ready (tests.test i).path z.re →
        weight * (tests.test i).path.referenceLog l z.re ≤
          (((tests.test i).geometry.determination sign j).scale r z).re := by
  classical
  obtain ⟨U, late⟩ := scale_over_polynomial tests.bufferBound nonnegative
  let gap : RateExpression m := .add (.logarithm r) (.mul (.constant (-1)) (.logarithm l))
  let far : RateThreshold m :=
    ⟨(.logarithm r, U) :: if r < l then [(gap, 0)] else []⟩
  refine ⟨far, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with same | tail
    · subst e
      exact Or.inl ⟨r, rfl⟩
    · by_cases h : r < l
      · have same : e = (gap, 0) := by simpa [h] using tail
        subst e
        exact Or.inr (Or.inr (Or.inl ⟨r, l, h, rfl⟩))
      · simp [h] at tail
  · intro i sign j z prior hz ready
    let T := tests.test i
    let x := T.path.referenceLog r z.re
    have threshold : U ≤ x := ready (.logarithm r, U) (by simp [far])
    have logOrder : T.path.referenceLog l z.re ≤ x := by
      rcases lt_or_eq_of_le ordered with strict | same
      · have difference := ready (gap, 0) (by simp [far, strict])
        change 0 ≤ x + -1 * T.path.referenceLog l z.re at difference
        linarith
      · simp [x, same]
    have positive : 1 < x := T.geometry.reference_positive sign j r z.re hz.1
    have power : (1 + x) ^ T.geometry.bufferPower ≤ (1 + x) ^ tests.bufferBound :=
      pow_le_pow_right₀ (by linarith) (tests.buffer_bound i)
    calc
      _ ≤ weight * x := mul_le_mul_of_nonneg_left logOrder nonnegative
      _ ≤ Real.exp x / (1 + x) ^ tests.bufferBound := late x threshold
      _ ≤ Real.exp x / (1 + x) ^ T.geometry.bufferPower :=
        div_le_div_of_nonneg_left (Real.exp_nonneg x) (pow_pos (by linarith) _) power
      _ ≤ _ := T.geometry.retained_buffer sign j r z prior hz

/-- The domination threshold uses comparisons already named by the controlled family.
Source: 02-flags.tex:636–697, 04-calculus.tex:588–605. -/
theorem retainedBuffer_dominates_log (tests : ControlledPacketTests F b R ι)
    (r l : Fin m) (ordered : r ≤ l) {weight : ℝ} (nonnegative : 0 ≤ weight) :
    ∃ far : RateThreshold m,
      (∀ e ∈ far.comparisons, ∃ d ∈ tests.threshold.comparisons, e.1 = d.1) ∧
      ∀ i sign j z, j ≤ r → z ∈ ((tests.test i).geometry.room sign j).domain →
        far.Ready (tests.test i).path z.re →
        weight * (tests.test i).path.referenceLog l z.re ≤
          (((tests.test i).geometry.determination sign j).scale r z).re := by
  obtain ⟨far, numerical, bound⟩ := retainedBuffer_dominates_log_numerical tests r l ordered nonnegative
  exact ⟨far, fun e he => (numerical e he).mem_threshold tests, bound⟩

/-- The angular weight of any later free input is absorbed by the
original earlier scale, at any fixed accuracy and precision.
Source: `04-calculus.tex:588–605,856–869`. -/
theorem retainedBuffer_absorbs_exp_numerical (tests : ControlledPacketTests F b R ι)
    (r l : Fin m) (ordered : r ≤ l) (weight : ℝ) {precision accuracy : ℝ}
    (precise : 0 < precision) (accurate : 0 < accuracy) :
    ∃ far : RateThreshold m, CommonFar tests far ∧
      ∀ i sign j z, j ≤ r → z ∈ ((tests.test i).geometry.room sign j).domain →
        far.Ready (tests.test i).path z.re →
        Real.exp (weight * (tests.test i).path.referenceLog l z.re) *
          Real.exp (-precision * (((tests.test i).geometry.determination sign j).scale r z).re) ≤
          accuracy := by
  let factor := (max weight 0 + 1) / precision
  have positive : 0 ≤ factor := by
    exact div_nonneg (add_nonneg (le_max_right _ _) zero_le_one) precise.le
  obtain ⟨old, expressions, dominates⟩ :=
    retainedBuffer_dominates_log_numerical tests r l ordered positive
  let far : RateThreshold m := ⟨(.logarithm l, -Real.log accuracy) :: old.comparisons⟩
  refine ⟨far, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with same | tail
    · subst e
      exact Or.inl ⟨l, rfl⟩
    · exact expressions e tail
  · intro i sign j z prior hz ready
    let T := tests.test i
    let t := T.path.referenceLog l z.re
    let Z := ((T.geometry.determination sign j).scale r z).re
    have oldReady : old.Ready T.path z.re := fun e he =>
      ready e (by exact List.mem_cons_of_mem _ he)
    have bound : factor * t ≤ Z := dominates i sign j z prior hz oldReady
    have increase : (max weight 0 + 1) * t ≤ precision * Z := by
      have h := mul_le_mul_of_nonneg_right bound precise.le
      calc
        (max weight 0 + 1) * t = (factor * t) * precision := by
          have cancel : factor * precision = max weight 0 + 1 := div_mul_cancel₀ _ precise.ne'
          rw [← cancel]
          ring
        _ ≤ Z * precision := h
        _ = precision * Z := mul_comm _ _
    have current : -Real.log accuracy ≤ t := ready (.logarithm l, -Real.log accuracy) (by simp [far])
    have logPositive : 0 ≤ t := (zero_lt_one.trans (T.geometry.reference_positive sign j l z.re hz.1)).le
    have weighted : (weight + 1) * t ≤ (max weight 0 + 1) * t :=
      mul_le_mul_of_nonneg_right (add_le_add (le_max_left _ _) le_rfl) logPositive
    calc
      _ = Real.exp (weight * t + -precision * Z) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Real.log accuracy) := Real.exp_le_exp.mpr (by linarith)
      _ = accuracy := Real.exp_log accurate

/-- The same absorption threshold uses comparisons already named by
the controlled family. Source: 04-calculus.tex:46–77,588–605,856–869. -/
theorem retainedBuffer_absorbs_exp (tests : ControlledPacketTests F b R ι)
    (r l : Fin m) (ordered : r ≤ l) (weight : ℝ) {precision accuracy : ℝ}
    (precise : 0 < precision) (accurate : 0 < accuracy) :
    ∃ far : RateThreshold m,
      (∀ e ∈ far.comparisons, ∃ d ∈ tests.threshold.comparisons, e.1 = d.1) ∧
      ∀ i sign j z, j ≤ r → z ∈ ((tests.test i).geometry.room sign j).domain →
        far.Ready (tests.test i).path z.re →
        Real.exp (weight * (tests.test i).path.referenceLog l z.re) *
          Real.exp (-precision * (((tests.test i).geometry.determination sign j).scale r z).re) ≤
          accuracy := by
  obtain ⟨far, numerical, bound⟩ := retainedBuffer_absorbs_exp_numerical tests r l ordered weight precise accurate
  exact ⟨far, fun e he => (numerical e he).mem_threshold tests, bound⟩

#print axioms retainedBuffer_absorbs_exp_numerical
#print axioms retainedBuffer_dominates_log
#print axioms retainedBuffer_absorbs_exp

end Hilbert16.CleanRoom
