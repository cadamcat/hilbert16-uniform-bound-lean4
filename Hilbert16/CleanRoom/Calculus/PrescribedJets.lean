import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.HolomorphicDetermination
import Hilbert16.ExactZeroCharts.PacketRequestWitness
import Hilbert16.ImplicitRoots.InterpolationScheme
/-! # Holomorphic backgrounds with prescribed finite real jets

Bounded finite real jets at one real point are the jets of a holomorphic function on a fixed strip.
The function is real on the real line and its bound depends on the bound of the jets only. The
ordinary interpolation gives it, after the jets are scaled into its range.
Source: `04-calculus.tex:46–57,675–687,695–786`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m : ℕ}

theorem realJet_const_mul_complex (a : ℕ) (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    realJet a (fun u => c * f u) t = c * realJet a f t := by
  simp only [realJet, ← iteratedDeriv_eq_iterate]
  exact iteratedDeriv_const_mul_field c f

/-- Bounded real jets of a finite order at one point are attained by a function which is holomorphic
on the strip and real on the real line, with one bound.
Source: `04-calculus.tex:695–786`. -/
theorem exists_prescribedJets (J : ℕ) {W M : ℝ} (width : 0 < W) (positive : 0 < M) :
    ∃ size : ℝ, 0 < size ∧ ∀ (t₀ : ℝ) (c : ℕ → Fin m → ℝ), (∀ a ≤ J, ∀ l, |c a l| ≤ M) →
      ∃ g : ℂ → ComplexSpace m, AnalyticOnNhd ℂ g (interpolationStrip W) ∧
        (∀ z ∈ interpolationStrip W, ∀ l, ‖g z l‖ ≤ size) ∧ (∀ (t : ℝ) l, (g t l).im = 0) ∧
        ∀ a ≤ J, ∀ l, realJet a (fun t : ℝ => g t l) t₀ = (c a l : ℂ) := by
  let Q : OrdinaryInterpolationRequest m (0 : Space m) := {
    room := (ExactZeroCharts.packet_request_nonempty m m 0 (0 : Space m)).some.ordinary
    lowerOrder := J
    matchOrder := J + 3
    errorOrder := J + 3
    derivativeOrder := 0
    error_margin := by omega
    matched_remainder := by omega
    width := W
    width_positive := width
    backstep := 0
    backstep_nonnegative := le_rfl
    targetError := 0
    targetError_nonnegative := le_rfl }
  obtain ⟨S⟩ := Packages.ordinary_fixed_jet_interpolation_proof Q
  obtain ⟨δ, δpos, near⟩ := Metric.isOpen_iff.mp Q.room.smaller_open _ Q.room.contains_germ
  let D := S.scale + (J + 4) + 1
  have Dpos : 0 < D := by
    have := S.scale_positive
    dsimp only [D]
    positivity
  let r := min (δ / 2) (S.radius / (2 * D))
  have rpos : 0 < r := lt_min (half_pos δpos) (div_pos S.radius_positive (by positivity))
  let s := r / M
  have spos : 0 < s := div_pos rpos positive
  refine ⟨S.constant / s, div_pos S.constant_positive spos, fun t₀ c bounded => ?_⟩
  let jet : ℕ → Space m := fun a l => if a ≤ J then s * c a l else 0
  have small (a : ℕ) : ‖jet a‖ ≤ r := by
    refine (pi_norm_le_iff_of_nonneg rpos.le).mpr fun l => ?_
    dsimp only [jet]
    split_ifs with low
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos spos]
      calc s * |c a l| ≤ s * M := mul_le_mul_of_nonneg_left (bounded a low l) spos.le
        _ = r := div_mul_cancel₀ r positive.ne'
    · simpa using rpos.le
  let h := S.radius / 4
  have hpos : 0 < h := div_pos S.radius_positive (by norm_num)
  let datum : OrdinaryInterpolationDatum Q := {
    anchor := t₀
    height := h
    height_ne := hpos.ne'
    jet := jet
    value_room := by
      apply near
      rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt ?_ (half_lt_self δpos)
      refine (pi_norm_le_iff_of_nonneg (half_pos δpos).le).mpr fun l => ?_
      have entry := (norm_le_pi_norm (jet 0) l).trans ((small 0).trans (min_le_left _ _))
      simpa using entry
    target := fun j => ∑ a ∈ Finset.range (Q.matchOrder + 1),
      (Complex.I * (h : ℂ)) ^ a / (a.factorial : ℂ) * (jet a j : ℂ)
    target_error := by
      rw [sub_self, norm_zero]
      exact mul_nonneg le_rfl (pow_nonneg (abs_nonneg _) _) }
  have amplitude : interpolationAmplitude datum S.scale < S.radius := by
    have sum : interpolationJetSize datum ≤ (J + 4) * r := by
      unfold interpolationJetSize
      calc
        _ ≤ ∑ _ ∈ Finset.range (Q.matchOrder + 1), r := by
          refine Finset.sum_le_sum fun a _ => ?_
          split_ifs
          · exact rpos.le
          · exact small a
        _ = (J + 4) * r := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have : ((Q.matchOrder + 1 : ℕ) : ℝ) = J + 4 := by
            change (((J + 3) + 1 : ℕ) : ℝ) = J + 4
            push_cast
            ring
          rw [this]
    have offset : S.scale * ‖datum.jet 0 - (0 : Space m)‖ ≤ S.scale * r := by
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (small 0) S.scale_positive.le
    have height : (1 + Q.targetError) * |datum.height| ^ (Q.errorOrder - Q.lowerOrder - 2) = S.radius / 4 := by
      have exponent : Q.errorOrder - Q.lowerOrder - 2 = 1 := by
        change J + 3 - J - 2 = 1
        omega
      rw [exponent, pow_one]
      change (1 + 0) * |h| = S.radius / 4
      rw [abs_of_pos hpos, add_zero, one_mul]
    have total : D * r ≤ S.radius / 2 := by
      calc D * r ≤ D * (S.radius / (2 * D)) := mul_le_mul_of_nonneg_left (min_le_right _ _) Dpos.le
        _ = S.radius / 2 := by field_simp
    have split : D * r = S.scale * r + (J + 4) * r + r := by dsimp only [D]; ring
    unfold interpolationAmplitude
    rw [height]
    linarith only [sum, offset, total, split, rpos, S.radius_positive]
  let X := S.interpolate datum S.scale S.scale_positive le_rfl
    (by change |h| < S.radius; rw [abs_of_pos hpos]; linarith only [hpos, show h = S.radius / 4 from rfl]) amplitude
  have onStrip (t : ℝ) : (t : ℂ) ∈ X.test.domain := by
    rw [X.domain]
    exact real_mem_interpolationStrip width t
  have reads (t : ℝ) (l : Fin m) : X.test.value t l = (X.test.real_reference t l : ℂ) :=
    congrFun (X.test.real_agreement t (onStrip t)) l
  refine ⟨fun z l => ((s⁻¹ : ℝ) : ℂ) * X.test.value z l, ?_, ?_, ?_, ?_⟩
  · intro z hz
    refine analyticAt_pi_iff.mpr fun l => analyticAt_const.mul ?_
    exact analyticAt_pi_iff.mp (X.test.holomorphic z (X.domain ▸ hz)) l
  · intro z hz l
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr spos), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ l).trans (X.value_bound z hz)) (inv_pos.mpr spos).le
  · intro t l
    simp only [reads, ← Complex.ofReal_mul, Complex.ofReal_im]
  · intro a low l
    simp only [reads]
    rw [realJet_const_mul_complex, X.lower_jets a low l]
    change ((s⁻¹ : ℝ) : ℂ) * ((jet a l : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul]
    congr 1
    dsimp only [jet]
    rw [if_pos low, ← mul_assoc, inv_mul_cancel₀ spos.ne', one_mul]

#print axioms exists_prescribedJets

end Hilbert16.CleanRoom
