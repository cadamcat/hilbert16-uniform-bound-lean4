import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.HistoryComparison
/-! # The finite jet of the actual composite real branch -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff Topology

private theorem composition_jet {p : ℕ} {f f' : ℝ → Space p} {g : Space p → ℂ} {a : ℝ} {r : ℕ}
    (smooth : ContDiffAt ℝ r f a) (smooth' : ContDiffAt ℝ r f' a)
    (outer : ContDiffAt ℝ r g (f a))
    (jets : ∀ j ≤ r, iteratedFDeriv ℝ j f a = iteratedFDeriv ℝ j f' a) :
    ∀ j ≤ r, realJet j (g ∘ f) a = realJet j (g ∘ f') a := by
  have at_anchor : f a = f' a := by
    simpa only [iteratedFDeriv_zero_apply] using
      congrArg (fun D => D (fun _ : Fin 0 => 0)) (jets 0 (Nat.zero_le r))
  have outer' : ContDiffAt ℝ r g (f' a) := by
    simpa only [← at_anchor] using outer
  intro j hj
  have hj' : (j : ℕ∞ω) ≤ r := by exact_mod_cast hj
  simp only [realJet, ← iteratedDeriv_eq_iterate, iteratedDeriv_eq_iteratedFDeriv]
  rw [iteratedFDeriv_comp outer smooth hj', iteratedFDeriv_comp outer' smooth' hj', ← at_anchor]
  congr 1
  unfold FormalMultilinearSeries.taylorComp
  apply Finset.sum_congr rfl
  intro c _
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  congr 1
  funext i
  exact jets (c.partSize i) ((c.partSize_le i).trans hj)

end Hilbert16.CleanRoom
