import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.LocalAnalyticFlow
/-!
# Uniqueness of a scalar kernel solution

The terminal value of a scalar kernel is the time-one state of its ODE.
Any other solution on the unit interval with the same initial value
reaches the same state, because the kernel field is analytic along the
reference graph.
Source: 10-terminal.tex:160–173.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

/-- Solutions of a scalar kernel that start at its input agree on the
unit interval. -/
theorem scalarKernel_solution_unique {a : ℕ} (K : ScalarKernel a)
    {p : Space a} (hp : p ∈ K.domain) {y : ℝ → ℝ}
    (hy0 : y 0 = K.input p)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (K.field (p, t, y t)) t) :
    EqOn y (K.solution p) (Icc (0 : ℝ) 1) := by
  let F : ℝ × ℝ → ℝ := fun q => K.field (p, q.1, q.2)
  let O : Set (ℝ × ℝ) := {q | (p, q.1, q.2) ∈ K.stateDomain}
  have hF : AnalyticOnNhd ℝ F O := by
    intro q hq
    have hinc : AnalyticAt ℝ (fun r : ℝ × ℝ => (p, r.1, r.2)) q :=
      analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)
    have hraw := (K.field_analytic (p, q.1, q.2) hq).comp_of_eq hinc rfl
    rw [Function.comp_def] at hraw
    simpa [F] using hraw
  let γ : ℝ → ℝ := K.solution p
  have hγc : ContinuousOn γ (Icc (0 : ℝ) 1) := fun t ht =>
    (K.solution_derivative p hp t ht).continuousAt.continuousWithinAt
  have hγO : ∀ t ∈ Icc (0 : ℝ) 1, (t, γ t) ∈ O := fun t ht =>
    K.solution_room p hp t ht
  have hγ' : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt γ (F (t, γ t)) (Ici t) t := by
    intro t ht
    simpa [F, γ] using
      (K.solution_derivative p hp t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hyc : ContinuousOn y (Icc (0 : ℝ) 1) := fun t ht =>
    (hy t ht).continuousAt.continuousWithinAt
  have hy' : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt y (F (t, y t)) (Ici t) t := by
    intro t ht
    simpa [F] using (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hstart : γ 0 = y 0 := by
    change K.solution p 0 = y 0
    rw [K.solution_initial p hp, hy0]
  exact (Hilbert16.Flows.eqOn_Icc_of_analytic_right hF hγc hγO hγ' hyc hy' hstart).symm

/-- The transfer is the time-one value of every solution with the kernel input. -/
theorem scalarKernel_transfer_unique {a : ℕ} (K : ScalarKernel a)
    {p : Space a} (hp : p ∈ K.domain) {y : ℝ → ℝ}
    (hy0 : y 0 = K.input p)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (K.field (p, t, y t)) t) :
    y 1 = K.transfer p := by
  have hEq := scalarKernel_solution_unique K hp hy0 hy
  rw [hEq ⟨zero_le_one, le_rfl⟩, K.transfer_identity p hp]

#print axioms scalarKernel_solution_unique
#print axioms scalarKernel_transfer_unique

end Hilbert16.BoxKernels
