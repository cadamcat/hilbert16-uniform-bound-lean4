import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-! # Openness of the passage domains -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint

variable {S : AdditiveASpec}

private lemma cont_clock_diff :
    Continuous fun p : ℂ × ℂ => (p.2 - p.1).re := by
  continuity

private lemma cont_clock_re (angle : ℝ) :
    Continuous fun p : ℂ × ℂ => -(angle * p.1.re) := by
  continuity

private lemma cont_clock_re2 (angle : ℝ) :
    Continuous fun p : ℂ × ℂ => -(angle * p.2.re) := by
  continuity

private lemma cont_clock_im (upper : Bool) :
    Continuous fun p : ℂ × ℂ => if upper then p.1.im else -p.1.im := by
  cases upper <;> continuity

private lemma cont_clock_im2 (upper : Bool) :
    Continuous fun p : ℂ × ℂ => if upper then p.2.im else -p.2.im := by
  cases upper <;> continuity

private lemma cont_clock_prod_re (angle : ℝ) :
    Continuous fun p : ℂ × ℂ => -(angle * (p.2 * starRingEnd ℂ p.1).re) := by
  continuity

private lemma cont_clock_prod_im (upper : Bool) :
    Continuous fun p : ℂ × ℂ => if upper then (p.2 * starRingEnd ℂ p.1).im else -(p.2 * starRingEnd ℂ p.1).im := by
  cases upper <;> continuity

private lemma isOpen_additiveAClockRoom (threshold slope angle : ℝ) (upper : Bool) :
    IsOpen (additiveAClockRoom threshold slope angle upper) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have h1 : ∀ᶠ q in nhds p, threshold < q.1.re :=
    ContinuousAt.eventually_lt continuousAt_const (Complex.continuous_re.comp continuous_fst).continuousAt hp.1
  have h2 : ∀ᶠ q in nhds p, 4 * ‖q.1‖ < ‖q.2‖ :=
    ContinuousAt.eventually_lt
      (continuous_const.mul (continuous_norm.comp continuous_fst)).continuousAt
      (continuous_norm.comp continuous_snd).continuousAt
      hp.2.1
  have hp2_pos : 0 < ‖p.2‖ := lt_of_le_of_lt (mul_nonneg (by norm_num) (norm_nonneg _)) hp.2.1
  have hlog : ContinuousAt Real.log ‖p.2‖ := Real.continuousAt_log (ne_of_gt hp2_pos)
  have hnorm : ContinuousAt (fun q : ℂ × ℂ => ‖q.2‖) p := (continuous_norm.comp continuous_snd).continuousAt
  have hcomp : ContinuousAt (fun q : ℂ × ℂ => Real.log ‖q.2‖) p := ContinuousAt.comp' hlog hnorm
  have hmul : ContinuousAt (fun q : ℂ × ℂ => slope * Real.log ‖q.2‖) p :=
    continuousAt_const.mul hcomp
  have h3 : ∀ᶠ q in nhds p, slope * Real.log ‖q.2‖ < (q.2 - q.1).re :=
    ContinuousAt.eventually_lt hmul cont_clock_diff.continuousAt hp.2.2.1
  have h4 : ∀ᶠ q in nhds p, -(angle * q.1.re) < (if upper then q.1.im else -q.1.im) :=
    ContinuousAt.eventually_lt (cont_clock_re angle).continuousAt (cont_clock_im upper).continuousAt hp.2.2.2.1
  have h5 : ∀ᶠ q in nhds p, -(angle * q.2.re) < (if upper then q.2.im else -q.2.im) :=
    ContinuousAt.eventually_lt (cont_clock_re2 angle).continuousAt (cont_clock_im2 upper).continuousAt hp.2.2.2.2
  exact h1.and (h2.and (h3.and (h4.and h5)))

private lemma isOpen_additiveWideClockRoom (threshold slope angle : ℝ) (upper : Bool) :
    IsOpen (additiveWideClockRoom threshold slope angle upper) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have h1 : ∀ᶠ q in nhds p, threshold < q.1.re :=
    ContinuousAt.eventually_lt continuousAt_const (Complex.continuous_re.comp continuous_fst).continuousAt hp.1
  have h2 : ∀ᶠ q in nhds p, 3 * ‖q.1‖ < ‖q.2‖ :=
    ContinuousAt.eventually_lt
      (continuous_const.mul (continuous_norm.comp continuous_fst)).continuousAt
      (continuous_norm.comp continuous_snd).continuousAt
      hp.2.1
  have hp2_pos : 0 < ‖p.2‖ := lt_of_le_of_lt (mul_nonneg (by norm_num) (norm_nonneg _)) hp.2.1
  have hlog : ContinuousAt Real.log ‖p.2‖ := Real.continuousAt_log (ne_of_gt hp2_pos)
  have hnorm : ContinuousAt (fun q : ℂ × ℂ => ‖q.2‖) p := (continuous_norm.comp continuous_snd).continuousAt
  have hcomp : ContinuousAt (fun q : ℂ × ℂ => Real.log ‖q.2‖) p := ContinuousAt.comp' hlog hnorm
  have hmul : ContinuousAt (fun q : ℂ × ℂ => slope * Real.log ‖q.2‖) p :=
    continuousAt_const.mul hcomp
  have h3 : ∀ᶠ q in nhds p, slope * Real.log ‖q.2‖ < (q.2 - q.1).re :=
    ContinuousAt.eventually_lt hmul cont_clock_diff.continuousAt hp.2.2.1
  have h4 : ∀ᶠ q in nhds p, -(angle * q.1.re) < (if upper then q.1.im else -q.1.im) :=
    ContinuousAt.eventually_lt (cont_clock_re angle).continuousAt (cont_clock_im upper).continuousAt hp.2.2.2.1
  have h5 : ∀ᶠ q in nhds p, -(angle * q.2.re) < (if upper then q.2.im else -q.2.im) :=
    ContinuousAt.eventually_lt (cont_clock_re2 angle).continuousAt (cont_clock_im2 upper).continuousAt hp.2.2.2.2
  exact h1.and (h2.and (h3.and (h4.and h5)))

private lemma isOpen_additiveABoundedBox (S : AdditiveASpec) (r ρ : ℝ) :
    IsOpen (additiveABoundedBox S r ρ) := by
  have h1 : IsOpen {y : AdditiveABoundedPoint S | ‖y.1‖ < r} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h2 : IsOpen {y : AdditiveABoundedPoint S | ‖y.2.1‖ < r} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have h3 : IsOpen {y : AdditiveABoundedPoint S | ‖y.2.2.1‖ < r} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))) continuous_const
  have h4 : IsOpen {y : AdditiveABoundedPoint S | ‖y.2.2.2 - complexify S.parameterCenter‖ < ρ} :=
    isOpen_lt
      (continuous_norm.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const))
      continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

/- Proof sketch. Every condition is a strict inequality between continuous functions of
the point (`Complex.continuous_re`, `continuous_im`, `continuous_norm`, products with
`starRingEnd ℂ`, projections), except `slope * Real.log ‖Q‖`, which is continuous on the
open sets `{p | k * ‖p.1‖ < ‖p.2‖}` (`k = 3, 4`) where `‖p.2‖ > 0` (`Real.continuousOn_log`); use
`ContinuousOn.isOpen_inter_preimage` there, or write the room as an intersection of
`isOpen_lt` sets after restricting to that open set. The bounded box and the imaginary
part condition are `isOpen_lt` of continuous maps. -/
/-- The clock rooms and lateral domains (on the wide clock rooms) are open. -/
theorem isOpen_additiveALateralDomain (threshold slope angle κ r ρ : ℝ) (upper : Bool) :
    IsOpen (additiveAClockRoom threshold slope angle upper) ∧
      IsOpen (additiveALateralDomain S threshold slope angle κ r ρ upper) := by
  have hroom : IsOpen (additiveAClockRoom threshold slope angle upper) :=
    isOpen_additiveAClockRoom threshold slope angle upper
  refine ⟨hroom, ?_⟩
  have h1 : IsOpen {p : ℂ × ℂ × AdditiveABoundedPoint S |
      (p.1, p.2.1) ∈ additiveWideClockRoom threshold slope angle upper} :=
    (isOpen_additiveWideClockRoom threshold slope angle upper).preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h2 : IsOpen {p : ℂ × ℂ × AdditiveABoundedPoint S | p.2.2 ∈ additiveABoundedBox S r ρ} :=
    (isOpen_additiveABoundedBox S r ρ).preimage (continuous_snd.comp continuous_snd)
  have h3 : IsOpen {p : ℂ × ℂ × AdditiveABoundedPoint S | |p.2.2.1.im| < κ} :=
    isOpen_lt
      (continuous_abs.comp (Complex.continuous_im.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))
      continuous_const
  exact h1.inter (h2.inter h3)

end Hilbert16.AdditiveA
