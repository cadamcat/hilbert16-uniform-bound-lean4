import Mathlib.Analysis.Complex.Schwarz
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Forests
/-!
# The field is small when its fast profiles are small
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. If `m ≥ S.profileRadius` the bound is `≥ S.field.bound ≥ ‖value‖`
(`S.field.bounded`, the point is in the domain by `S.larger_room`). If `m = 0` (or all fast
coordinates vanish) the value is `0` by `S.fast_vanishing`. Otherwise `0 < m < R`; put
`φ λ = value` at the point with every fast coordinate `E j`, `H j` replaced by `λ E j`, `λ H j`.
For `‖λ‖ < R / m` the scaled point is in the room (sup norm: slow coordinates `≤ ‖E‖ < R`, fast
ones `≤ ‖λ‖ m < R`), so `φ` is differentiable on `ball 0 (R / m)` (composition with an affine
map), maps into `closedBall 0 B`, and `φ 0 = 0` by `S.fast_vanishing`. The Schwarz lemma
(`Complex.norm_le_div_mul_norm_of_mapsTo_ball` / `Complex.dist_le_div_mul_dist_of_mapsTo_ball`)
gives `‖φ 1‖ ≤ B / (R / m) * 1`, and `φ 1` is the original value. -/
/-- Schwarz bound: the field is at most its bound times the largest fast profile over the
profile radius. -/
theorem mixedField_norm_le (S : MixedSpec) (E : ComplexSpace S.left.count)
    (H : ComplexSpace S.right.count) (u : ℂ) (η : ComplexSpace S.ordinaryDimension)
    (hE : ‖E‖ < S.profileRadius) (hH : ‖H‖ < S.profileRadius)
    (hu : ‖u - (S.stateCenter : ℂ)‖ < S.stateRadius)
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {m : ℝ} (hm : 0 ≤ m)
    (hmE : ∀ j ∈ S.left.fast, ‖E j‖ ≤ m) (hmH : ∀ j ∈ S.right.fast, ‖H j‖ ≤ m) :
    ‖S.field.value (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => u)) η)‖ ≤
      S.field.bound * m / S.profileRadius := by
  classical
  have hR := S.profileRadius_positive
  have hB := S.field.bound_positive
  set pt : ComplexSpace S.left.count → ComplexSpace S.right.count →
      ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
    fun E' H' => Fin.append (Fin.append (Fin.append E' H') (fun _ : Fin 1 => u)) η with hpt
  have hroom : ∀ E' H', ‖E'‖ < S.profileRadius → ‖H'‖ < S.profileRadius →
      pt E' H' ∈ S.field.domain := fun E' H' h1 h2 => S.larger_room E' H' u η h1 h2 hu hη
  change ‖S.field.value (pt E H)‖ ≤ _
  rcases hm.eq_or_lt with hm0 | hmpos
  · -- all fast coordinates vanish
    subst hm0
    have hv := S.fast_vanishing E H u η hE hH hu hη
      (fun j hj => norm_le_zero_iff.mp (hmE j hj)) (fun j hj => norm_le_zero_iff.mp (hmH j hj))
    change S.field.value (pt E H) = 0 at hv
    rw [hv]
    simp
  rcases le_or_gt S.profileRadius m with hmR | hmR
  · calc
      ‖S.field.value (pt E H)‖ ≤ S.field.bound := S.field.bounded _ (hroom E H hE hH)
      _ ≤ S.field.bound * m / S.profileRadius := by
        rw [le_div_iff₀ hR]
        nlinarith
  -- Schwarz lemma along the fast coordinates
  set Ef : ComplexSpace S.left.count := fun j => if j ∈ S.left.fast then E j else 0 with hEf
  set Hf : ComplexSpace S.right.count := fun j => if j ∈ S.right.fast then H j else 0 with hHf
  set D : ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
    Fin.append (Fin.append (Fin.append Ef Hf) (fun _ : Fin 1 => (0 : ℂ))) 0 with hD
  have hline : ∀ c : ℂ, pt (E + c • Ef) (H + c • Hf) = pt E H + c • D := by
    intro c
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
        · simp [hpt, hD, Fin.append_left]
        · simp [hpt, hD, Fin.append_left, Fin.append_right]
      · simp [hpt, hD, Fin.append_left, Fin.append_right]
    · simp [hpt, hD, Fin.append_right]
  set ρ : ℝ := S.profileRadius / m with hρ
  have hρpos : 0 < ρ := div_pos hR hmpos
  have hcoordE : ∀ c : ℂ, ‖c + 1‖ < ρ → ‖E + c • Ef‖ < S.profileRadius := by
    intro c hc
    rw [pi_norm_lt_iff hR]
    intro j
    by_cases hj : j ∈ S.left.fast
    · have hval : (E + c • Ef) j = (c + 1) * E j := by
        simp [hEf, hj]; ring
      rw [hval, norm_mul]
      have h1 : ‖c + 1‖ * m < S.profileRadius := (lt_div_iff₀ hmpos).mp hc
      calc
        ‖c + 1‖ * ‖E j‖ ≤ ‖c + 1‖ * m := mul_le_mul_of_nonneg_left (hmE j hj) (norm_nonneg _)
        _ < S.profileRadius := h1
    · have hval : (E + c • Ef) j = E j := by simp [hEf, hj]
      rw [hval]
      exact lt_of_le_of_lt (norm_le_pi_norm E j) hE
  have hcoordH : ∀ c : ℂ, ‖c + 1‖ < ρ → ‖H + c • Hf‖ < S.profileRadius := by
    intro c hc
    rw [pi_norm_lt_iff hR]
    intro j
    by_cases hj : j ∈ S.right.fast
    · have hval : (H + c • Hf) j = (c + 1) * H j := by
        simp [hHf, hj]; ring
      rw [hval, norm_mul]
      have h1 : ‖c + 1‖ * m < S.profileRadius := (lt_div_iff₀ hmpos).mp hc
      calc
        ‖c + 1‖ * ‖H j‖ ≤ ‖c + 1‖ * m := mul_le_mul_of_nonneg_left (hmH j hj) (norm_nonneg _)
        _ < S.profileRadius := h1
    · have hval : (H + c • Hf) j = H j := by simp [hHf, hj]
      rw [hval]
      exact lt_of_le_of_lt (norm_le_pi_norm H j) hH
  let φ : ℂ → ℂ := fun w => S.field.value (pt E H + (w - 1) • D)
  have hdom : ∀ w ∈ Metric.ball (0 : ℂ) ρ, pt E H + (w - 1) • D ∈ S.field.domain := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw' : ‖(w - 1) + 1‖ < ρ := by simpa using hw
    rw [← hline]
    exact hroom _ _ (hcoordE _ hw') (hcoordH _ hw')
  have hφ0 : φ 0 = 0 := by
    have hw : ‖((0 : ℂ) - 1) + 1‖ < ρ := by simpa using hρpos
    have hv := S.fast_vanishing (E + ((0 : ℂ) - 1) • Ef) (H + ((0 : ℂ) - 1) • Hf) u η
      (hcoordE _ hw) (hcoordH _ hw) hu hη
      (fun j hj => by simp [hEf, hj]) (fun j hj => by simp [hHf, hj])
    change S.field.value (pt _ _) = 0 at hv
    rw [hline] at hv
    exact hv
  have hdiff : DifferentiableOn ℂ φ (Metric.ball 0 ρ) := by
    intro w hw
    have hat : DifferentiableAt ℂ S.field.value (pt E H + (w - 1) • D) :=
      (S.field.analytic _ (hdom w hw)).differentiableAt
    have hin : DifferentiableAt ℂ (fun w : ℂ => pt E H + (w - 1) • D) w :=
      ((differentiableAt_id.sub_const 1).smul_const D).const_add _
    exact (hat.comp w hin).differentiableWithinAt
  have hmaps : MapsTo φ (Metric.ball 0 ρ) (Metric.closedBall (φ 0) S.field.bound) := by
    intro w hw
    rw [hφ0, Metric.mem_closedBall, dist_zero_right]
    exact S.field.bounded _ (hdom w hw)
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right, norm_one, hρ, lt_div_iff₀ hmpos, one_mul]
    exact hmR
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1
  rw [hφ0, dist_zero_right, dist_zero_right, norm_one, mul_one] at hsch
  have hφ1 : φ 1 = S.field.value (pt E H) := by simp [φ]
  rw [hφ1] at hsch
  calc
    _ ≤ S.field.bound / ρ := hsch
    _ = S.field.bound * m / S.profileRadius := by
      rw [hρ]
      field_simp

end Hilbert16.MixedLayers
