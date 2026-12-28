import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AffinePathJets
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.DependentDifferenceLimits
import Hilbert16.ChartRoomContinuation.InterpolatedBackgroundJets
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealCalc
/-! # Real jets of the gap between selected dependent chart nodes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- The difference of two selected dependent logarithms has the same
polylogarithmic jet control, using the positive leading coefficient
of the difference of the two triangular relations.
Source: `02-flags.tex:366–385,409–424,493–501`, `04-calculus.tex:755–784`. -/
theorem interpolatedPath_dependent_gap_jets
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (I : InterpolatedMember E t) (rules : FollowsFreeRules t.path) {N : ℕ}
    {d e : Fin m} (hd : d ∉ range F.freeNode) (he : e ∉ range F.freeNode) (hde : d < e)
    (later : ∀ l, d < l → ∃ K : ℝ, ∃ p : ℕ, 0 ≤ K ∧
      ∀ᶠ u in atTop, JetsAt N K p (t.path.referenceLog l) u) :
    ∃ K : ℝ, ∃ p : ℕ, 0 ≤ K ∧ ∀ᶠ u in atTop,
      JetsAt N K p (fun v => t.path.referenceLog d v - t.path.referenceLog e v) u := by
  obtain ⟨j, before, leadPositive, _, limit, _⟩ :=
    interpolatedPath_dependent_difference_limits E t I rules hd he hde
  have leadLater : d < j := by
    by_contra! h
    rw [F.triangular d j h, F.triangular e j (h.trans hde.le), sub_zero] at leadPositive
    exact (lt_irrefl 0) leadPositive
  let c (l : Fin m) := F.coefficient d l - F.coefficient e l
  let β (v : ℝ) := t.path.referenceBackground v d - t.path.referenceBackground v e
  have smooth (l : Fin m) : Smooth (fun v => t.path.referenceBackground v l) := fun r =>
    (contDiff_pi.mp t.path.referenceBackground_smooth l).of_le (by exact_mod_cast le_top)
  obtain ⟨B, positive, bound⟩ := interpolatedPath_background_jet_bound E I N
  have remainder : ∀ᶠ u in atTop, ∀ r ≤ N, |iteratedDeriv r β u| ≤ 2 * B := by
    filter_upwards [eventually_gt_atTop t.path.start] with u hu r hr
    change |iteratedDeriv r
      ((fun v => t.path.referenceBackground v d) - (fun v => t.path.referenceBackground v e)) u| ≤ _
    rw [iteratedDeriv_sub ((smooth d r).contDiffAt) ((smooth e r).contDiffAt), two_mul]
    exact (abs_sub _ _).trans (add_le_add (bound d r (hr.trans (Nat.le_succ N)) u hu)
      (bound e r (hr.trans (Nat.le_succ N)) u hu))
  have gap (u : ℝ) (hu : t.path.start < u) :
      t.path.referenceLog d u - t.path.referenceLog e u = affSum c t.path.referenceLog β u := by
    rw [t.path.dependent_agreement d u hu hd, t.path.dependent_agreement e u hu he]
    simp only [affSum, c, β, sub_mul, Finset.sum_sub_distrib]
    ring
  exact eventually_affine_path_jets (lead := j) (c := c) t.geometry
    (fun l hl => sub_eq_zero.mpr (before l hl)) leadPositive
    (fun l hl => later l (leadLater.trans_le hl)) ((smooth d).sub (smooth e))
    (mul_nonneg (by norm_num) positive.le) remainder gap limit

#print axioms interpolatedPath_dependent_gap_jets

end Hilbert16.FramePolynomial.ChartRoomAssembly
