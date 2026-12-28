import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.ClockSet
import Hilbert16.BoxKernels.PowerNozero.Pending.ClockSetBounded
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# The compact set of power-clock passage arguments of a nozero box

The packed arguments of power-clock passages between two times of actual
paths, with bounded clock ratio, lie in a compact set: the increment is
bounded, the ratio lies in a fixed positive interval, the normalized profiles
and the start state keep the room of the factor. A uniform time slack keeps
the profiles in a larger ball, so the compact set lies in the admitted inputs
of the power-clock family with that slack.
Source: 10-terminal.tex:143-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable (N : TerminalBoxForm P ε)

theorem complexify_continuous (n : ℕ) : Continuous (@complexify n) :=
  continuous_pi fun k => Complex.continuous_ofReal.comp (continuous_apply k)

/-- The profile-ball function of a packed argument at a time. -/
def clockProfileGap (w : Space (1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1) × ℝ) : ℝ :=
  ‖complexify (Fin.append (cpOrd (blk1 _ 1 w.1))
    (clockProfiles (boxμ N) (cpRatio (blk1 _ 1 w.1)) w.2 (cpStart (blk1 _ 1 w.1)))) -
      boxOrdCenter N‖

theorem clockProfileGap_contOn :
    ContinuousOn (clockProfileGap N) {w | 0 < 1 + (cpRatio (blk1 _ 1 w.1) - 1) * w.2} := by
  intro w hw
  apply ContinuousAt.continuousWithinAt
  have hb : Continuous (fun w : Space (1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1) × ℝ =>
      1 + (cpRatio (blk1 _ 1 w.1) - 1) * w.2) := by
    have : Continuous (fun w : Space (1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1) × ℝ =>
        cpRatio (blk1 _ 1 w.1)) :=
      (continuous_apply _).comp ((blk1 _ 1).continuous.comp continuous_fst)
    fun_prop
  apply ContinuousAt.norm
  apply ContinuousAt.sub _ continuousAt_const
  apply (complexify_continuous _).continuousAt.comp
  apply continuousAt_pi.mpr
  intro i
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, cpOrd]
    exact ((continuous_apply _).comp ((blk1 _ 1).continuous.comp continuous_fst)).continuousAt
  · simp only [Fin.append_right, clockProfiles, cpStart]
    apply ContinuousAt.mul
      ((continuous_apply _).comp ((blk1 _ 1).continuous.comp continuous_fst)).continuousAt
    exact ContinuousAt.comp (f := fun w : Space (1 + 1 + N.profiles.count +
        N.factor.ordinaryCount + 1) × ℝ => 1 + (cpRatio (blk1 _ 1 w.1) - 1) * w.2)
      (g := fun x => Real.rpow x (boxμ N j)) (rpow_analyticAt_of_pos hw _).continuousAt
      hb.continuousAt

theorem clockSet_isCompact (inc0 Λ : ℝ) : IsCompact (clockSet N inc0 Λ) := by
  set n := 1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1
  -- closedness
  have hr : Continuous (fun y : Space n => cpRatio (blk1 _ 1 y)) :=
    (continuous_apply _).comp (blk1 _ 1).continuous
  set Cr : Set (Space n) := {y | cpRatio (blk1 _ 1 y) ∈ Icc (Real.exp (-Λ)) (Real.exp Λ)} with hCr
  have hCr_closed : IsClosed Cr := isClosed_Icc.preimage hr
  have hpos : ∀ y ∈ Cr, ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 + (cpRatio (blk1 _ 1 y) - 1) * s := by
    intro y hy s hs
    have hc : 0 < cpRatio (blk1 _ 1 y) := lt_of_lt_of_le (Real.exp_pos _) hy.1
    have : 1 + (cpRatio (blk1 _ 1 y) - 1) * s = (1 - s) + cpRatio (blk1 _ 1 y) * s := by ring
    rw [this]
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1]; simpa using hc
    · have : 0 < 1 - s := by linarith
      nlinarith [hs.1]
  have hS : ∀ s ∈ Icc (0 : ℝ) 1, IsClosed (Cr ∩ {y | clockProfileGap N (y, s) ≤ N.factor.radius}) := by
    intro s hs
    have hco : ContinuousOn (fun y : Space n => clockProfileGap N (y, s)) Cr := by
      intro y hy
      have := clockProfileGap_contOn N (y, s) (hpos y hy s hs)
      exact (ContinuousWithinAt.comp (f := fun y : Space n => (y, s)) this
        (continuous_id.prodMk continuous_const).continuousWithinAt
        (fun y' hy' => hpos y' hy' s hs)).mono subset_rfl
    exact hco.preimage_isClosed_of_isClosed hCr_closed isClosed_Iic
  have hclosed : IsClosed (clockSet N inc0 Λ) := by
    have h1 : IsClosed {y : Space n | |cpInc (blk1 _ 1 y)| ≤ inc0} :=
      isClosed_le ((continuous_apply _).comp (blk1 _ 1).continuous).abs continuous_const
    have h4 : IsClosed {y : Space n |
        ‖((blk2 _ 1 y 0 : ℝ) : ℂ) - N.factor.center (Fin.last _)‖ ≤ N.factor.radius} :=
      isClosed_le ((Complex.continuous_ofReal.comp ((continuous_apply 0).comp
        (blk2 _ 1).continuous)).sub continuous_const).norm continuous_const
    have h3 : IsClosed (⋂ s ∈ Icc (0 : ℝ) 1,
        (Cr ∩ {y | clockProfileGap N (y, s) ≤ N.factor.radius})) :=
      isClosed_biInter fun s hs => hS s hs
    have e : clockSet N inc0 Λ = {y : Space n | |cpInc (blk1 _ 1 y)| ≤ inc0} ∩ Cr ∩
        (⋂ s ∈ Icc (0 : ℝ) 1, (Cr ∩ {y | clockProfileGap N (y, s) ≤ N.factor.radius})) ∩
        {y | ‖((blk2 _ 1 y 0 : ℝ) : ℂ) - N.factor.center (Fin.last _)‖ ≤ N.factor.radius} := by
      ext y
      simp only [clockSet, mem_inter_iff, mem_iInter, mem_setOf_eq, hCr, clockProfileGap]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨⟨h1, h2⟩, fun s hs => ⟨h2, h3 s hs⟩⟩, h4⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨h1, h2, fun s hs => (h3 s hs).2, h4⟩
    rw [e]
    exact ((h1.inter hCr_closed).inter h3).inter h4
  exact Metric.isCompact_of_isClosed_isBounded hclosed (clockSet_isBounded N inc0 Λ)

/-- A uniform time slack keeps the profiles of the compact set in the larger
ball. -/
theorem clockSet_slack (inc0 Λ : ℝ) :
    ∃ δ > 0, ∀ y ∈ clockSet N inc0 Λ, ∀ s ∈ Icc (-δ) (1 + δ),
      0 < 1 + (cpRatio (blk1 _ 1 y) - 1) * s ∧ clockProfileGap N (y, s) < 3 / 2 * N.factor.radius := by
  set n := 1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1
  set W : Set (Space n × ℝ) := {w | 0 < 1 + (cpRatio (blk1 _ 1 w.1) - 1) * w.2 ∧
    clockProfileGap N w < 3 / 2 * N.factor.radius} with hW
  have hb : Continuous (fun w : Space n × ℝ => 1 + (cpRatio (blk1 _ 1 w.1) - 1) * w.2) := by
    have : Continuous (fun w : Space n × ℝ => cpRatio (blk1 _ 1 w.1)) :=
      (continuous_apply _).comp ((blk1 _ 1).continuous.comp continuous_fst)
    fun_prop
  have hWo : IsOpen W := by
    have hA : IsOpen {w : Space n × ℝ | 0 < 1 + (cpRatio (blk1 _ 1 w.1) - 1) * w.2} :=
      isOpen_lt continuous_const hb
    have := (clockProfileGap_contOn N).isOpen_inter_preimage hA
      (isOpen_Iio (a := 3 / 2 * N.factor.radius))
    convert this using 1
    ext w
    simp only [hW, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Iio]
    exact Iff.rfl
  have hsub : clockSet N inc0 Λ ×ˢ Icc (0 : ℝ) 1 ⊆ W := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    change y ∈ clockSet N inc0 Λ at hy
    change s ∈ Icc (0 : ℝ) 1 at hs
    have hc : 0 < cpRatio (blk1 _ 1 y) := lt_of_lt_of_le (Real.exp_pos _) hy.2.1.1
    refine ⟨?_, ?_⟩
    · have : 1 + (cpRatio (blk1 _ 1 y) - 1) * s = (1 - s) + cpRatio (blk1 _ 1 y) * s := by ring
      show 0 < 1 + (cpRatio (blk1 _ 1 y) - 1) * s
      rw [this]
      rcases eq_or_lt_of_le hs.2 with h1 | h1
      · rw [h1]; simpa using hc
      · have : 0 < 1 - s := by linarith
        nlinarith [hs.1]
    · have := hy.2.2.1 s hs
      have hr := N.factor.radius_positive
      show clockProfileGap N (y, s) < _
      unfold clockProfileGap
      linarith
  obtain ⟨u, v, _, hvo, hu, hv, huv⟩ := generalized_tube_lemma (clockSet_isCompact N inc0 Λ)
    isCompact_Icc hWo hsub
  obtain ⟨δ, hδ, hIoo⟩ := exists_Ioo_superset_of_Icc hvo hv zero_le_one
  refine ⟨δ / 2, half_pos hδ, fun y hy s hs => ?_⟩
  have hsv : s ∈ v := hIoo ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact huv (show (y, s) ∈ u ×ˢ v from ⟨hu hy, hsv⟩)

/-- The power-clock family of a nozero box with a given increment bound and
time slack. -/
def boxClockData (hlam : N.clockPower ≠ 0)
    (him : |(N.factor.center (Fin.last _)).im| < N.factor.radius)
    (inc : ℝ) (hinc : 0 < inc)
    (hsmall : inc * N.factor.field.bound / |(N.clockPower : ℝ)| < N.factor.radius / 2)
    (δ : ℝ) (hδ : 0 < δ) : ClockFlowData N.profiles.count N.factor.ordinaryCount where
  field := N.factor.field
  center := N.factor.center
  radius := N.factor.radius
  radius_pos := N.factor.radius_positive
  room := N.factor.larger_room
  imag_small := him
  lam := N.clockPower
  lam_ne := by exact_mod_cast hlam
  μ := boxμ N
  inc := inc
  inc_pos := hinc
  inc_small := hsmall
  slack := δ
  slack_pos := hδ

/-- A real state in the factor room lies well inside the state tube. -/
theorem state_room_margin {w : ℂ} {ρ b z : ℝ} (hρ : 0 < ρ) (him : |w.im| < ρ) (hb0 : 0 ≤ b)
    (hb : b < ρ / 2) (hz : ‖(z : ℂ) - w‖ ≤ ρ) :
    |z - w.re| + b < Real.sqrt ((3 / 2 * ρ) ^ 2 - w.im ^ 2) := by
  have hnorm : ‖(z : ℂ) - w‖ = Real.sqrt ((z - w.re) ^ 2 + w.im ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  rw [hnorm] at hz
  have hsq : (z - w.re) ^ 2 + w.im ^ 2 ≤ ρ ^ 2 := by
    have h0 : 0 ≤ (z - w.re) ^ 2 + w.im ^ 2 := by positivity
    calc (z - w.re) ^ 2 + w.im ^ 2 = Real.sqrt ((z - w.re) ^ 2 + w.im ^ 2) ^ 2 :=
          (Real.sq_sqrt h0).symm
      _ ≤ ρ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2
  set t := |z - w.re| with ht
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht2 : t ^ 2 = (z - w.re) ^ 2 := sq_abs _
  have htρ : t ≤ ρ := by nlinarith [sq_nonneg w.im]
  rw [Real.lt_sqrt (by positivity)]
  nlinarith

theorem clockSet_sub_inputs (hlam : N.clockPower ≠ 0)
    (him : |(N.factor.center (Fin.last _)).im| < N.factor.radius)
    (inc : ℝ) (hinc : 0 < inc)
    (hsmall : inc * N.factor.field.bound / |(N.clockPower : ℝ)| < N.factor.radius / 2)
    (inc0 Λ δ : ℝ) (hδ : 0 < δ) (hinc0 : inc0 < inc)
    (hslack : ∀ y ∈ clockSet N inc0 Λ, ∀ s ∈ Icc (-δ) (1 + δ),
      0 < 1 + (cpRatio (blk1 _ 1 y) - 1) * s ∧ clockProfileGap N (y, s) < 3 / 2 * N.factor.radius) :
    clockSet N inc0 Λ ⊆ (boxClockData N hlam him inc hinc hsmall δ hδ).inputsM := by
  intro y hy
  refine ⟨⟨lt_of_le_of_lt hy.1 hinc0, fun s hs => hslack y hy s hs⟩, ?_⟩
  have hB := N.factor.field.bound_positive
  have hl : 0 < |(N.clockPower : ℝ)| := abs_pos.mpr (by exact_mod_cast hlam)
  exact state_room_margin N.factor.radius_positive him (by positivity) hsmall hy.2.2.2

#print axioms clockSet_slack
#print axioms clockSet_sub_inputs

end Hilbert16.BoxKernels
