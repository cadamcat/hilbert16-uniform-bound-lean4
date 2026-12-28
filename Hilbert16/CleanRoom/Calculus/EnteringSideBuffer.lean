import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.Pending.UniformSideRateCos
/-! # The polynomial side buffer is smaller than the collar scale

The side width is at most twice its polynomial size. Since the rates are
at most logarithm times polylogarithm and the buffer exponent is at least
two, the side width times the squared rate tends to zero uniformly.
Source: `02-flags.tex:581–619,636–697`; `03-separation.tex:115–124`;
`04-calculus.tex:101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.ScaleLoss
open scoped Topology

open private ec_log_poly_over_tendsto from Hilbert16.Separation.Pending.UniformSideRateCos

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The existing side width costs less than any fixed fraction of the
quadratic angular scale beyond one rate-gap threshold. -/
theorem controlledFamily_side_width_small (A : ControlledPacketTests F b R ι) (angular : A.InAngularRooms)
    {δ : ℝ} (δ0 : 0 < δ) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i sign j u, ((A.test i).geometry.room sign j).start < u →
      H.Ready (A.test i).path u → ((A.test i).geometry.room sign j).sideWidth u ≤ δ / ((A.test i).path.rate j u) ^ 2 := by
  obtain ⟨_, _, rooms⟩ := angular
  obtain ⟨L, small⟩ := eventually_atTop.mp
    ((ec_log_poly_over_tendsto A.polylogBound).eventually (gt_mem_nhds (show 0 < δ / 2 by positivity)))
  refine ⟨farThreshold m L, farThreshold_common A L, fun i sign j u past ready => ?_⟩
  let T := A.test i
  let G := T.geometry
  let f := T.path.referenceLog j u
  let Λ := T.path.rate j u
  let w := (G.room sign j).sideWidth u
  let C := G.constant
  let N := A.polylogBound
  let B := G.bufferPower
  have Λ0 : 0 < Λ := G.rates_positive sign j u past
  have C0 : 0 < C := G.constant_positive
  have f1 : 1 < f := G.reference_positive sign j j u past
  have f0 : 0 < f := zero_lt_one.trans f1
  have w0 : 0 < w := (G.room sign j).side_positive u past
  have B2 : 2 ≤ B := by exact_mod_cast (show (2 : ℝ) ≤ (B : ℝ) from by linarith [(rooms i).2.2.2.1, G.sidePower_lower])
  have big := small f ((farThreshold_ready ready).log j)
  have logOne : 1 ≤ 1 + Real.log f := by linarith [Real.log_nonneg f1.le]
  have poly := pow_le_pow_right₀ logOne (A.polylog_bound i)
  have speed : Λ ≤ C * f * (1 + Real.log f) ^ N :=
    ((G.real_rate_bounds sign j j u past).2).trans (mul_le_mul_of_nonneg_left poly (by positivity))
  have wBound : w ≤ 2 / (C * Λ * (1 + f) ^ B) := ((rooms i).2.2.1 sign j u past).2
  have base : f ^ 2 ≤ (1 + f) ^ B :=
    (pow_le_pow_left₀ f0.le (by linarith : f ≤ 1 + f) 2).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + f) B2)
  have widthTimes : Λ * w ≤ 2 / (C * (1 + f) ^ B) := by
    calc
      _ ≤ Λ * (2 / (C * Λ * (1 + f) ^ B)) := mul_le_mul_of_nonneg_left wBound Λ0.le
      _ = _ := by field_simp [Λ0.ne', C0.ne', (show 1 + f ≠ 0 by positivity)]
  apply (le_div_iff₀ (sq_pos_of_pos Λ0)).mpr
  calc
    w * Λ ^ 2 = Λ * (Λ * w) := by ring
    _ ≤ (C * f * (1 + Real.log f) ^ N) * (2 / (C * (1 + f) ^ B)) :=
      mul_le_mul speed widthTimes (mul_nonneg Λ0.le w0.le) (by positivity)
    _ = (2 * f * (1 + Real.log f) ^ N) / (1 + f) ^ B := by
      field_simp [C0.ne', (show 1 + f ≠ 0 by positivity)] <;> ring
    _ ≤ (2 * f * (1 + Real.log f) ^ N) / f ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos f0) base
    _ = 2 * ((1 + Real.log f) ^ N / f) := by field_simp [f0.ne']
    _ ≤ δ := by linarith only [big]

#print axioms controlledFamily_side_width_small

end Hilbert16.CleanRoom
