import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.InterpolatedDependentJets
import Hilbert16.ChartRoomContinuation.InterpolatedFreeJets
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.RealCalc
/-! # All real logarithm jets on the selected chart path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- All logarithms of a selected path have a common finite-order real jet
bound eventually on that path. The choice of order precedes the cut.
Source: `02-flags.tex:366–385,409–465`, `04-calculus.tex:755–784`. -/
theorem interpolatedPath_log_jets
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (I : InterpolatedMember E t) (rules : FollowsFreeRules t.path) (N : ℕ) :
    ∃ K : ℝ, ∃ p : ℕ, 0 ≤ K ∧
      ∀ᶠ u in atTop, ∀ j, JetsAt N K p (t.path.referenceLog j) u := by
  classical
  have bounded : ∀ d : ℕ, ∀ j : Fin m, m - j.val = d →
      ∃ K : ℝ, ∃ p : ℕ, 0 ≤ K ∧ ∀ᶠ u in atTop, JetsAt N K p (t.path.referenceLog j) u := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j dist
      have later (l : Fin m) (hjl : j < l) :
          ∃ K : ℝ, ∃ p : ℕ, 0 ≤ K ∧ ∀ᶠ u in atTop, JetsAt N K p (t.path.referenceLog l) u := by
        have ordered := Fin.lt_def.mp hjl
        have bound := l.isLt
        exact ih (m - l.val) (by omega) l rfl
      by_cases free : j ∈ range F.freeNode
      · obtain ⟨l, rfl⟩ := free
        exact interpolatedPath_free_jets t.geometry rules l later
      · obtain ⟨l, child⟩ := exists_leadingChild free
        exact interpolatedPath_dependent_jets E I child later
  choose K p nonneg jets using fun j : Fin m => bounded (m - j.val) j rfl
  refine ⟨∑ j, K j, ∑ j, p j, Finset.sum_nonneg fun j _ => nonneg j, ?_⟩
  refine eventually_all.mpr fun j => ?_
  filter_upwards [jets j, (t.geometry.reference_diverges j).eventually_ge_atTop 1] with u hu positive
  exact hu.mono (Finset.single_le_sum (fun i _ => nonneg i) (Finset.mem_univ j))
    (Finset.single_le_sum (fun i _ => Nat.zero_le (p i)) (Finset.mem_univ j)) positive

#print axioms interpolatedPath_log_jets

end Hilbert16.FramePolynomial.ChartRoomAssembly
