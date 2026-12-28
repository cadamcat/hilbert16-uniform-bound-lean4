import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.ClockUniqueness
/-! # Identification of actual scalar kernel transfers by uniqueness -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

/-- A second actual solution in the same open state domain has exactly the
kernel endpoint. Time is included as a state coordinate before applying
compact local-Lipschitz uniqueness. -/
theorem scalar_kernel_transfer_eq {a : ℕ} (K : ScalarKernel a)
    (p : Space a) (hp : p ∈ K.domain) (z : ℝ → ℝ)
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt z (K.field (p, s, z s)) s)
    (hroom : ∀ s ∈ Icc (0 : ℝ) 1, (p, s, z s) ∈ K.stateDomain)
    (hstart : z 0 = K.input p) : K.transfer p = z 1 := by
  let D : Set (ℝ × ℝ) := {w | (p, w.1, w.2) ∈ K.stateDomain}
  let F : ℝ × ℝ → ℝ × ℝ := fun w => (1, K.field (p, w.1, w.2))
  let actual : ℝ → ℝ × ℝ := fun s => (s, z s)
  let predicted : ℝ → ℝ × ℝ := fun s => (s, K.solution p s)
  have hF (w : ℝ × ℝ) (hw : w ∈ D) : ContDiffAt ℝ 1 F w := by
    have hmap : AnalyticAt ℝ (fun u : ℝ × ℝ => (p, u.1, u.2)) w :=
      analyticAt_const.prod analyticAt_id
    exact (analyticAt_const.prod ((K.field_analytic _ hw).comp hmap)).contDiffAt
  have hactual (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt actual ((1 : ℝ) • F (actual s)) s := by
    simpa only [actual, F, one_smul] using! (hasDerivAt_id s).prodMk (hz s hs)
  have hpredicted (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt predicted ((1 : ℝ) • F (predicted s)) s := by
    simpa only [predicted, F, one_smul] using!
      (hasDerivAt_id s).prodMk (K.solution_derivative p hp s hs)
  have hinitial : actual 0 = predicted 0 := by
    dsimp only [actual, predicted]
    rw [K.solution_initial p hp, hstart]
  have heq := eqOn_compact_scaled_solutions hF
    (show ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc (0 : ℝ) 1) from continuousOn_const)
    hactual hpredicted hroom (fun s hs => K.solution_room p hp s hs) hinitial
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  have hend : z 1 = K.solution p 1 := congrArg Prod.snd heq
  rw [K.transfer_identity p hp]
  exact hend.symm

#print axioms scalar_kernel_transfer_eq

end Hilbert16.TerminalModels
