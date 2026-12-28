import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassageSector
import Hilbert16.AdditiveA.Pending.InnerRoom
import Hilbert16.AdditiveA.Pending.InverseAction
import Hilbert16.AdditiveA.Pending.InverseActionDeriv
import Hilbert16.AdditiveA.Pending.LogDivSector
import Hilbert16.AdditiveA.Pending.PassageSectorWide
import Hilbert16.AdditiveA.Pending.PolygonObstacle
import Hilbert16.AdditiveA.Pending.PrincipalLog
import Hilbert16.AdditiveA.Pending.SegmentGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The passage path of the damped additive passage

The passage is followed along the inverse image under the complex action of
the straight segment between the input and output action values (the inner
and outer clocks, in the damped order). The real part of the action is
monotone along it, so the homogeneous propagator has modulus at most one.
The path stays in the lateral polygon of every pair of fitting frozen moduli,
on the side of the negative ray where the lateral logarithm is principal: its
deviation from the action segment is a factor `1 / (1 + δ s e^{-s})`,
`s = log (w / q)`, whose rotation is of the order of the angle of the segment
point plus the cone angle.

Source: `06-additive.tex:129–170`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

/-- The complex inverse action. -/
def inverseAction : ℂ × ℂ × ℂ → ℂ := Classical.choose exists_inverse_action

theorem inverseAction_spec : AnalyticOnNhd ℂ inverseAction inverseActionRoom ∧
    ∀ p ∈ inverseActionRoom, inverseAction p + p.2.1 * p.1 * Complex.log (inverseAction p / p.1) =
        p.2.2 ∧
      ‖inverseAction p - p.2.2‖ ≤ 16 * ‖p.2.1‖ * ‖p.2.2‖ ∧
      ∀ W' : ℂ, ‖W' - p.2.2‖ ≤ ‖p.2.2‖ / 4 →
        W' + p.2.1 * p.1 * Complex.log (W' / p.1) = p.2.2 → W' = inverseAction p :=
  Classical.choose_spec exists_inverse_action

/-- The action parameter of the damped order: increasing from the inner clock
for the damping sign `-1`, decreasing from the outer clock otherwise. -/
def actionParameter (S : AdditiveASpec) (τ : ℝ) : ℝ := if S.sign = -1 then τ else 1 - τ

/-- The action segment between the clocks, traversed in the damped order. -/
def actionSegment (S : AdditiveASpec) (q Q : ℂ) (τ : ℝ) : ℂ :=
  q + (actionParameter S τ : ℂ) * (Q - q)

/-- The passage path: the inverse action along the action segment. -/
def passagePath (S : AdditiveASpec) (q δ Q : ℂ) (τ : ℝ) : ℂ :=
  inverseAction (q, δ, actionSegment S q Q τ)

/-- The derivative of the passage path. -/
def passagePathDeriv (S : AdditiveASpec) (q δ Q : ℂ) (τ : ℝ) : ℂ :=
  (actionSegment S q Q 1 - actionSegment S q Q 0) / (1 + δ * q / passagePath S q δ Q τ)

/-- The passage path at the start of the damped order. -/
theorem passagePath_zero {q δ Q : ℂ} (h0 : (q, δ, q) ∈ inverseActionRoom)
    (h1 : (q, δ, Q) ∈ inverseActionRoom) :
    passagePath S q δ Q 0 = passageIn S q (inverseAction (q, δ, Q)) := by
  unfold passagePath actionSegment actionParameter passageIn
  by_cases hs : S.sign = -1
  · simp only [hs, if_true, Complex.ofReal_zero, zero_mul, add_zero]
    have hq : q ≠ 0 := by
      rintro rfl
      simp [inverseActionRoom] at h0
    refine ((inverseAction_spec.2 _ h0).2.2 q (by simp; positivity) ?_).symm
    simp [div_self hq]
  · simp only [hs, if_false, sub_zero, Complex.ofReal_one, one_mul, add_sub_cancel]

/-- The passage path at the end of the damped order. -/
theorem passagePath_one {q δ Q : ℂ} (h0 : (q, δ, q) ∈ inverseActionRoom) :
    passagePath S q δ Q 1 = passageOut S q (inverseAction (q, δ, Q)) := by
  unfold passagePath actionSegment actionParameter passageOut
  by_cases hs : S.sign = -1
  · simp only [hs, if_true, Complex.ofReal_one, one_mul, add_sub_cancel]
  · simp only [hs, if_false, sub_self, Complex.ofReal_zero, zero_mul, add_zero]
    have hq : q ≠ 0 := by
      rintro rfl
      simp [inverseActionRoom] at h0
    refine ((inverseAction_spec.2 _ h0).2.2 q (by simp; positivity) ?_).symm
    simp [div_self hq]

/-- A clock pair of a clock room with a small correction lies in the room of the
inverse action. -/
theorem clockRoom_mem_inverseActionRoom {θ s ε : ℝ} (hθ : 1 ≤ θ) (hs : 0 ≤ s) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 8) {upper : Bool} {q Q δ : ℂ} (h : (q, Q) ∈ additiveWideClockRoom θ s ε upper)
    (hδ : ‖δ‖ < 1 / 64) : (q, δ, Q) ∈ inverseActionRoom := by
  have hseg := (clockRoom_segment hθ hs hε0 hε h (τ := 1) ⟨zero_le_one, le_refl 1⟩).2.2.2
  have hA : q + ((1 : ℝ) : ℂ) * (Q - q) = Q := by push_cast; ring
  rw [hA] at hseg
  have hq : 0 < ‖q‖ := lt_of_lt_of_le (lt_of_lt_of_le one_pos hθ) ((le_of_lt h.1).trans
    (Complex.re_le_norm q))
  have hQ : 3 * ‖q‖ < ‖Q‖ := h.2.1
  have hQq : 0 < ‖Q‖ * ‖q‖ := mul_pos (by linarith) hq
  refine ⟨hδ, by linarith, ?_⟩
  show -(‖Q‖ * ‖q‖ / 2) < (Q * starRingEnd ℂ q).re
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Geometry of the passage path for fitting frozen moduli: its action segment
lies in the room of the inverse action; the path lies in the lateral polygon,
on the principal side of the negative ray, with modulus comparable to the
convex combination of the clock moduli; the logarithm of its ratio to the inner
clock is the difference of principal logarithms.
Source: `06-additive.tex:129–170,193–213`. -/
theorem passagePath_geometry (L : AdditiveALateralLinearization S) {θ s ε κ : ℝ} (hθ : 1 ≤ θ)
    (hs : 0 ≤ s) (hε0 : 0 < ε) (hε : ε ≤ L.geometry.tilt / 64)
    (hκ : κ ≤ L.geometry.tilt / 1000) {upper : Bool} {q Q δ : ℂ}
    (hroom : (q, Q) ∈ additiveWideClockRoom θ s ε upper) (hδ : ‖δ‖ < 1 / 1024) (hδim : |δ.im| < κ)
    (hδt : ‖δ‖ ≤ L.geometry.tilt / 1000)
    {q' R : ℝ} (hgood : GoodModuli L q Q q' R) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (q, δ, actionSegment S q Q τ) ∈ inverseActionRoom ∧
      passagePath S q δ Q τ ∈ additivePolygon L.geometry.factor L.geometry.slope
        L.geometry.obstacle L.geometry.tilt q' R upper ∧
      (0 < (passagePath S q δ Q τ).re ∨
        0 < (if upper then (passagePath S q δ Q τ).im else -(passagePath S q δ Q τ).im)) ∧
      (‖q‖ + actionParameter S τ * ‖Q - q‖) / 5 ≤ ‖passagePath S q δ Q τ‖ ∧
      ‖passagePath S q δ Q τ‖ ≤ 2 * (‖q‖ + actionParameter S τ * ‖Q - q‖) ∧
      Complex.log (passagePath S q δ Q τ / q) =
        Complex.log (passagePath S q δ Q τ) - Complex.log q := by
  have ht := L.geometry.tilt_positive
  have ht8 := L.geometry.tilt_small
  have hε8 : ε ≤ 1 / 8 := by linarith
  have hτ' : actionParameter S τ ∈ Icc (0 : ℝ) 1 := by
    unfold actionParameter
    split_ifs <;> exact ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.1, hτ.2]⟩
  set τ' := actionParameter S τ with hτ'def
  obtain ⟨hAnorm, hAre, hAσ, hAqre⟩ := clockRoom_segment hθ hs hε0 hε8 hroom hτ'
  set A := actionSegment S q Q τ with hAdef
  have hAeq : A = q + (τ' : ℂ) * (Q - q) := rfl
  rw [← hAeq] at hAnorm hAre hAσ hAqre
  have hqre : 0 < q.re := lt_of_lt_of_le (lt_of_lt_of_le one_pos hθ) (le_of_lt hroom.1)
  have hqn : 0 < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
  have hQ3 : 3 * ‖q‖ < ‖Q‖ := hroom.2.1
  have hM : ‖q‖ ≤ (1 - τ') * ‖q‖ + τ' * ‖Q‖ := by
    have : τ' * ‖q‖ ≤ τ' * ‖Q‖ := mul_le_mul_of_nonneg_left (by linarith) hτ'.1
    linarith
  have hAn : 3 / 5 * ‖q‖ ≤ ‖A‖ := by linarith
  have hAn0 : 0 < ‖A‖ := by linarith
  have hδ64 : ‖δ‖ < 1 / 64 := by linarith
  have hroomA : (q, δ, A) ∈ inverseActionRoom := by
    refine ⟨hδ64, by linarith, ?_⟩
    show -(‖A‖ * ‖q‖ / 2) < (A * starRingEnd ℂ q).re
    have h1 : ε * (‖A‖ * ‖q‖) ≤ 1 / 8 * (‖A‖ * ‖q‖) :=
      mul_le_mul_of_nonneg_right hε8 (by positivity)
    have h2 : 0 < ‖A‖ * ‖q‖ := mul_pos hAn0 hqn
    linarith
  refine ⟨hroomA, ?_⟩
  obtain ⟨heq, hnear16, -⟩ := inverseAction_spec.2 _ hroomA
  set w := passagePath S q δ Q τ with hw
  have hwdef : w = inverseAction (q, δ, A) := rfl
  rw [← hwdef] at heq hnear16
  have hnear : ‖w - A‖ ≤ ‖A‖ / 64 := by
    have : 16 * ‖δ‖ * ‖A‖ ≤ 16 * (1 / 1024) * ‖A‖ := by
      have := mul_le_mul_of_nonneg_right hδ.le hAn0.le
      linarith
    linarith
  have hqσ : -(ε * q.re) < sideIm upper q := hroom.2.2.2.1
  have hAσ' : -(ε * A.re) < sideIm upper A := hAσ
  obtain ⟨hobs, hside⟩ := passage_sector ht ht8 hε0 hε hκ upper hqre hqσ hAre hAσ' hAn hδ
    hδim hδt heq hnear
  -- modulus window
  set N := ‖q‖ + τ' * ‖Q - q‖ with hN
  have hAN : ‖A‖ ≤ N := by
    rw [hAeq]
    calc ‖q + (τ' : ℂ) * (Q - q)‖ ≤ ‖q‖ + ‖(τ' : ℂ) * (Q - q)‖ := norm_add_le _ _
      _ = N := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ'.1]
  have hNM : N ≤ 5 / 3 * ((1 - τ') * ‖q‖ + τ' * ‖Q‖) := by
    have h1 : ‖Q - q‖ ≤ ‖Q‖ + ‖q‖ := norm_sub_le _ _
    have h2 : τ' * ‖Q - q‖ ≤ τ' * (‖Q‖ + ‖q‖) := mul_le_mul_of_nonneg_left h1 hτ'.1
    have h3 : τ' * (3 * ‖q‖) ≤ τ' * ‖Q‖ := mul_le_mul_of_nonneg_left hQ3.le hτ'.1
    have h4 : 0 ≤ (1 - τ') * ‖q‖ := mul_nonneg (by linarith [hτ'.2]) (norm_nonneg _)
    linarith
  have hwn_low : 63 / 64 * ‖A‖ ≤ ‖w‖ := by
    have := norm_sub_norm_le A w
    rw [norm_sub_rev] at this
    linarith
  have hwn_up : ‖w‖ ≤ 65 / 64 * ‖A‖ := by
    have := norm_le_norm_add_norm_sub' w A
    linarith
  have hlow : N / 5 ≤ ‖w‖ := by linarith
  have hup : ‖w‖ ≤ 2 * N := by
    have : 0 ≤ N := le_trans (norm_nonneg _) hAN
    linarith
  -- polygon membership
  obtain ⟨hq', hqq'1, hqq'2, hQR1, hQR2⟩ := hgood
  have hq'pos : 0 < q' := lt_of_le_of_lt (le_max_left _ _) hq' |>.trans' one_pos
  have hR : 0 < R := by
    have := norm_nonneg Q
    linarith
  have hw2R : ‖w‖ ≤ 2 * R := by
    have h1 : ‖Q - q‖ ≤ ‖Q‖ + ‖q‖ := norm_sub_le _ _
    have h2 : τ' * ‖Q - q‖ ≤ 1 * ‖Q - q‖ := mul_le_mul_of_nonneg_right hτ'.2 (norm_nonneg _)
    linarith
  have hobs' : L.geometry.obstacle * q' - L.geometry.tilt * |w.re| <
      (if upper then w.im else -w.im) := by
    have h1 : L.geometry.obstacle * q' ≤ L.geometry.tilt / 4 * q' :=
      mul_le_mul_of_nonneg_right L.geometry.obstacle_small.le hq'pos.le
    have h2 : L.geometry.tilt / 4 * q' ≤ L.geometry.tilt / 4 * (5 / 4 * ‖q‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 5 / 16 * L.geometry.tilt * ‖q‖ < sideIm upper w + L.geometry.tilt * |w.re| := hobs
    show _ < sideIm upper w
    linarith
  refine ⟨mem_additivePolygon_of_obstacle L.geometry.factor_large L.geometry.slope_large hR hw2R
    hobs', ?_, hlow, hup, ?_⟩
  · rcases hside with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  · have hqσ' : -q.re < (if upper then q.im else -q.im) := by
      have : ε * q.re ≤ 1 / 8 * q.re := mul_le_mul_of_nonneg_right hε8 hqre.le
      show -q.re < sideIm upper q
      linarith
    exact log_div_eq_sub_of_sector hqre hqσ' hside

end Hilbert16.AdditiveA
