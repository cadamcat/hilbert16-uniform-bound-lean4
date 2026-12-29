import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
import Hilbert16.CleanRoom.Calculus.HolomorphicRealRoot
import Hilbert16.CleanRoom.Calculus.VerticalAnalyticTaylor
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RealPathInput
/-! # The initial residual of the actual first-band equations -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology ContDiff

private theorem composition_eq_of_curve_jets
    {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ℝ → E} {K : E → V} {s : ℝ} {a : ℕ}
    (smooth : ContDiffAt ℝ a f s) (smooth' : ContDiffAt ℝ a g s)
    (outer : ContDiffAt ℝ a K (f s))
    (jets : ∀ j ≤ a, iteratedFDeriv ℝ j f s = iteratedFDeriv ℝ j g s) :
    iteratedDeriv a (K ∘ f) s = iteratedDeriv a (K ∘ g) s := by
  have at_anchor : f s = g s := by
    simpa only [iteratedFDeriv_zero_apply] using
      congrArg (fun D => D (fun _ : Fin 0 => 0)) (jets 0 (Nat.zero_le a))
  have outer' : ContDiffAt ℝ a K (g s) := at_anchor ▸ outer
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [iteratedFDeriv_comp outer smooth le_rfl, iteratedFDeriv_comp outer' smooth' le_rfl, ← at_anchor]
  congr 1
  unfold FormalMultilinearSeries.taylorComp
  apply Finset.sum_congr rfl
  intro c _
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  congr 1
  funext i
  exact jets (c.partSize i) (c.partSize_le i)

end Hilbert16.CleanRoom
