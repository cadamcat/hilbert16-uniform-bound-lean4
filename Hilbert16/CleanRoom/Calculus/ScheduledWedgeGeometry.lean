import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerBarrierAngle
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.Pending.InnerBarrierMaximum
import Hilbert16.Separation.Pending.InnerGoodSlab
/-! # The two-sided good-contour domain at the first band

On each closed half of the domain the logarithm has enough
angular margin for one positive tilt. The same tilt works for
the two signs on the whole half-strip of a fixed path.
Source: `02-flags.tex:581–630`, `03-separation.tex:435–481`,
`04-calculus.tex:540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j : Fin m} {z : ℂ}

theorem firstBelowGood (first : j.val = 0) (past : G.commonStart < z.re)
    (height : 0 ≤ signedHeight s z) (below : signedHeight s z ≤ (G.room s j).good z.re) :
    z ∈ (G.room s j).belowSide := by
  have started : (G.room s j).start < z.re := by rwa [G.common_start]
  have low := (G.root_ray j first s z.re started).2.1
  simp only [signedHeight, Complex.ofReal_re, Complex.ofReal_im, mul_zero] at low
  obtain ⟨_, mid, top⟩ := (G.room s j).ordered z.re started
  have collar := (G.room s j).collar_positive z.re started
  have width := (G.room s j).side_positive z.re started
  exact ⟨⟨started, low.trans_le height, by linarith⟩, by linarith⟩

theorem firstInsideWedge (hz : z ∈ (G.room s j).belowSide)
    (inside : z ∉ (G.room s j).fringe) (height : 0 ≤ signedHeight s z) :
    z ∈ innerGoodDomain G j := by
  have past := G.commonStart_lt_of_mem_room hz.1
  refine ⟨past, fun t => ?_⟩
  have good := ((G.room t j).collar_small z.re (by rwa [G.common_start])).1
  by_cases same : t = s
  · subst t
    have low : signedHeight s z ≤ (G.room s j).good z.re - (G.room s j).collarWidth z.re :=
      le_of_not_gt fun h => inside ⟨hz.1, h, hz.2⟩
    exact low.trans_lt (sub_lt_self _ ((G.room s j).collar_positive _ hz.1.1))
  have eq : signedHeight t z = -signedHeight s z := by
    cases t <;> cases s <;> simp_all only [signedHeight, lateralSign, Bool.false_eq_true, ↓reduceIte,
      one_mul, neg_one_mul, neg_neg, not_true_eq_false]
  linarith

def wedgeTilt (G : AngularGeometry P) (j : Fin m) : ℝ :=
  G.epsilon j / (2 * G.constant)

theorem wedgeTilt_pos (G : AngularGeometry P) (j : Fin m) : 0 < wedgeTilt G j :=
  div_pos (G.epsilon_positive j) (mul_pos two_pos G.constant_positive)

set_option maxHeartbeats 850000 in
theorem wedgeAngle (hz : z ∈ (G.room s j).domain) (height : 0 ≤ signedHeight s z)
    (below : signedHeight s z ≤ (G.room s j).good z.re) (small : G.error.value z.re < 1) :
    let L := (G.determination s j).logarithm j z
    let Z := (G.determination s j).scale j z
    let a := wedgeTilt G j
    |L.im| < Real.pi / 2 ∧ Real.exp (a * z.re) / 2 * Z.re ≤ (Z * Complex.exp ((a : ℂ) * z)).re := by
  intro L Z a
  have eq : atHeight s z.re (signedHeight s z) = z := by
    apply Complex.ext <;> cases s <;> simp [atHeight, signedHeight, lateralSign]
  have room : atHeight s z.re (signedHeight s z) ∈ (G.room s j).domain := by rw [eq]; exact hz
  have low := ec_phase_nonneg G room le_rfl height small.le
  have high := ec_phase_lt_pi_div_two G room le_rfl small
  rw [ecPhase, eq] at low high
  have angle : |L.im| < Real.pi / 2 := by
    unfold L
    cases s <;> simp [lateralSign] at low high ⊢ <;> rw [abs_lt] <;> constructor <;> linarith [Real.pi_pos]
  have pos : 0 < a := wedgeTilt_pos _ _
  have bound : |a * z.im| ≤ (Real.pi / 2 - |L.im|) / 2 := by
    rw [abs_mul, abs_of_pos pos]
    have rate := G.rates_positive s j z.re hz.1
    have margin := cosine_ge_good_of_below G hz le_rfl height below small
    have gap : Real.cos L.im ≤ Real.pi / 2 - |L.im| := by
      rw [← Real.cos_abs, ← Real.sin_pi_div_two_sub]
      exact Real.sin_le (by linarith)
    calc
      _ ≤ a * (G.constant / P.rate j z.re) := mul_le_mul_of_nonneg_left (G.angular_width s j z hz) pos.le
      _ = G.epsilon j / P.rate j z.re / 2 := by
        have h := G.constant_positive
        unfold a wedgeTilt
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (margin.trans gap) two_pos.le
  refine ⟨angle, ?_⟩
  have trig := cos_half_le_cos_add angle bound
  change Real.exp (a * z.re) / 2 * (Complex.exp L).re ≤ (Complex.exp L * _).re
  rw [← Complex.exp_add, Complex.exp_re, Complex.exp_re]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.add_im, Complex.mul_im, add_zero, Real.exp_add]
  convert mul_le_mul_of_nonneg_left trig
    (show 0 ≤ Real.exp L.re * Real.exp (a * z.re) by positivity) using 1 <;> ring

#print axioms firstBelowGood
#print axioms firstInsideWedge
#print axioms wedgeAngle

end Hilbert16.CleanRoom.Route
