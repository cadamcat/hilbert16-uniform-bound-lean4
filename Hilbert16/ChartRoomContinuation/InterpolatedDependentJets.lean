import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AffinePathJets
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.DependentLeadingLimits
import Hilbert16.ChartRoomContinuation.InterpolatedBackgroundJets
import Hilbert16.FlagPaths.RealCalc
/-! # Real jets at a selected dependent chart node -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- The selected dependent logarithm has polylogarithmic jet bounds
once the later logarithms do. The ordinary remainder is bounded on
the actual forward ray.
Source: `02-flags.tex:366–385,409–424`, `04-calculus.tex:755–784`. -/
theorem interpolatedPath_dependent_jets
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (I : InterpolatedMember E t) {N : ℕ} {d j : Fin m}
    (child : LeadingChild F d j)
    (later : ∀ l, d < l → ∃ K : ℝ, ∃ p : ℕ, 0 ≤ K ∧
      ∀ᶠ u in atTop, JetsAt N K p (t.path.referenceLog l) u) :
    ∃ K : ℝ, ∃ p : ℕ, 0 ≤ K ∧ ∀ᶠ u in atTop, JetsAt N K p (t.path.referenceLog d) u := by
  let β (u : ℝ) := t.path.referenceBackground u d
  have smooth : Smooth β := fun a =>
    (contDiff_pi.mp t.path.referenceBackground_smooth d).of_le (by exact_mod_cast le_top)
  obtain ⟨B, positive, bound⟩ := interpolatedPath_background_jet_bound E I N
  have remainder : ∀ᶠ u in atTop, ∀ r ≤ N, |iteratedDeriv r β u| ≤ B := by
    filter_upwards [eventually_gt_atTop t.path.start] with u hu r hr
    exact bound d r (hr.trans (Nat.le_succ N)) u hu
  exact eventually_affine_path_jets (lead := j) (c := F.coefficient d)
    t.geometry child.2.2.2 child.2.2.1 (fun l hl => later l (child.2.1.trans_le hl))
    smooth positive.le remainder
    (fun u hu => t.path.dependent_agreement d u hu child.1)
    (interpolatedPath_dependent_limits E t I child).1

#print axioms interpolatedPath_dependent_jets

end Hilbert16.FramePolynomial.ChartRoomAssembly
