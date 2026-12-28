import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Pending.RoomState
import Hilbert16.BoxKernels.AdditiveKernel.Room
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Set

/- Proof sketch. The field is analytic on the open state domain (`addField_analytic`), and by
`AddRoom.stateDomain_mem` the compact set `{x} × [0,1] × [-r, r]` lies in it for every
`r < R_s`. Take `r` with `max (sup |y₁|) (sup |y₂|) < r < R_s` (both are continuous on `[0,1]`,
`IsCompact.exists_isMaxOn`). The state derivative `∂_v addField` is continuous there, so bounded
by some `K` (`IsCompact.exists_bound_of_continuousOn`); by the mean value theorem on the convex
set `closedBall 0 r` (`Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le`) the field is
`K`-Lipschitz in `v` there for each `t ∈ [0,1]`. Conclude with
`ODE_solution_unique_of_mem_Icc_right` (as at the end of DampedMixed/Passage.lean
`DampedRoom.solution_unique`). -/
/-- Two passages in the state disk with the same initial state agree. -/
theorem AddRoom.solution_unique {S : AdditiveASpec} (M : AddRoom S) {x : APoint S}
    (hx : x ∈ M.domain) {y₁ y₂ : ℝ → ℝ} (h0 : y₁ 0 = y₂ 0)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y₁ (addField S x t (y₁ t)) t)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y₂ (addField S x t (y₂ t)) t)
    (b₁ : ∀ t ∈ Icc (0 : ℝ) 1, |y₁ t| < S.stateRadius)
    (b₂ : ∀ t ∈ Icc (0 : ℝ) 1, |y₂ t| < S.stateRadius) :
    EqOn y₁ y₂ (Icc 0 1) := by
  have hy₁c : ContinuousOn y₁ (Icc (0 : ℝ) 1) := fun t ht =>
    (h₁ t ht).continuousAt.continuousWithinAt
  have hy₂c : ContinuousOn y₂ (Icc (0 : ℝ) 1) := fun t ht =>
    (h₂ t ht).continuousAt.continuousWithinAt
  have hy₁a : ContinuousOn (fun t => |y₁ t|) (Icc (0 : ℝ) 1) := hy₁c.abs
  have hy₂a : ContinuousOn (fun t => |y₂ t|) (Icc (0 : ℝ) 1) := hy₂c.abs
  obtain ⟨t₁, ht₁, hmax₁⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hy₁a
  obtain ⟨t₂, ht₂, hmax₂⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hy₂a
  set r : ℝ := max |y₁ t₁| |y₂ t₂| with hr
  have hr_pos : 0 ≤ r := by
    rw [hr]
    exact le_trans (abs_nonneg _) (le_max_left _ _)
  have hr_lt : r < S.stateRadius := by
    rw [hr]
    exact max_lt (b₁ t₁ ht₁) (b₂ t₂ ht₂)
  have hy₁_bound : ∀ t ∈ Icc (0 : ℝ) 1, |y₁ t| ≤ r := by
    intro t ht
    rw [hr]
    exact (hmax₁ ht).trans (le_max_left _ _)
  have hy₂_bound : ∀ t ∈ Icc (0 : ℝ) 1, |y₂ t| ≤ r := by
    intro t ht
    rw [hr]
    exact (hmax₂ ht).trans (le_max_right _ _)

  let stateSlice : ℝ × ℝ → APoint S × ℝ × ℝ := fun p => (x, p.1, p.2)
  let U : Set (ℝ × ℝ) := stateSlice ⁻¹' addStateDomain S
  have hU_open : IsOpen U := (addStateDomain_open S).preimage
    (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  let F : ℝ × ℝ → ℝ := fun p => addField S x p.1 p.2
  have hF : AnalyticOnNhd ℝ F U := by
    intro p hp
    have hpath : AnalyticAt ℝ stateSlice p :=
      analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)
    have han := addField_analytic S (stateSlice p) hp
    simpa only [F, Function.comp_def, stateSlice] using han.comp hpath
  let D : ℝ × ℝ → ℝ := fun p => fderiv ℝ F p (0, 1)
  have hD : AnalyticOnNhd ℝ D U := by
    have hfd : AnalyticOnNhd ℝ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU_open
    simpa only [D, Function.comp_def, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp_analyticOnNhd hfd)

  let Kset : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 r
  have hKcompact : IsCompact Kset := isCompact_Icc.prod (isCompact_closedBall (0 : ℝ) r)
  have hKnonempty : Kset.Nonempty := by
    refine ⟨(0, 0), ?_⟩
    change (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (0 : ℝ) ∈ Metric.closedBall 0 r
    constructor
    · exact ⟨le_rfl, zero_le_one⟩
    · rw [mem_closedBall_zero_iff]
      simpa using hr_pos
  have hKsub : Kset ⊆ U := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    have hv' : |v| ≤ r := by
      rw [mem_closedBall_zero_iff] at hv
      exact hv
    exact M.stateDomain_mem hx ht (lt_of_le_of_lt hv' hr_lt)
  have hDcont : ContinuousOn D Kset := by
    intro p hp
    exact (hD p (hKsub hp)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hKcompact.exists_bound_of_continuousOn hDcont
  have hC_nonneg : 0 ≤ C := by
    have h0 : (0, 0) ∈ Kset := by
      change (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (0 : ℝ) ∈ Metric.closedBall 0 r
      exact ⟨⟨le_rfl, zero_le_one⟩, by rw [mem_closedBall_zero_iff]; simpa using hr_pos⟩
    exact le_trans (norm_nonneg (D (0, 0))) (hC (0, 0) h0)
  let K : NNReal := ⟨C, hC_nonneg⟩
  have hDbound : ∀ t ∈ Ico (0 : ℝ) 1, ∀ v ∈ Metric.closedBall 0 r,
      ‖deriv (fun z : ℝ => F (t, z)) v‖₊ ≤ K := by
    intro t ht v hv
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have hp : (t, v) ∈ Kset := ⟨ht', hv⟩
    have hpU : (t, v) ∈ U := hKsub hp
    have hFp : AnalyticAt ℝ F (t, v) := hF (t, v) hpU
    have hline : HasDerivAt (fun z : ℝ => (t, z)) (0, 1) v :=
      (hasDerivAt_const (x := v) (c := t)).prodMk (hasDerivAt_id v)
    have hderiv : deriv (fun z : ℝ => F (t, z)) v = D (t, v) := by
      rw [← fderiv_apply_one_eq_deriv]
      change fderiv ℝ (F ∘ fun z : ℝ => (t, z)) v 1 = fderiv ℝ F (t, v) (0, 1)
      rw [fderiv_comp v hFp.differentiableAt hline.differentiableAt]
      rw [ContinuousLinearMap.comp_apply, fderiv_apply_one_eq_deriv, hline.deriv]
    rw [← NNReal.coe_le_coe]
    change ‖deriv (fun z : ℝ => F (t, z)) v‖ ≤ C
    rw [hderiv]
    exact hC (t, v) hp
  have hLip : ∀ t ∈ Ico (0 : ℝ) 1,
      LipschitzOnWith K (fun v => addField S x t v) (Metric.closedBall 0 r) := by
    intro t ht
    apply (convex_closedBall (0 : ℝ) r).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    · intro v hv
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
      have hp : (t, v) ∈ U := hKsub ⟨ht', hv⟩
      have hFp : AnalyticAt ℝ F (t, v) := hF (t, v) hp
      exact (hFp.comp (analyticAt_const.prod analyticAt_id)).differentiableAt.hasDerivAt.hasDerivWithinAt
    · exact hDbound t ht

  have hy₁_mem : ∀ t ∈ Icc (0 : ℝ) 1, y₁ t ∈ Metric.closedBall 0 r := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    exact hy₁_bound t ht
  have hy₂_mem : ∀ t ∈ Icc (0 : ℝ) 1, y₂ t ∈ Metric.closedBall 0 r := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    exact hy₂_bound t ht
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => Metric.closedBall 0 r)
    hLip hy₁c (fun t ht => (h₁ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hy₁_mem t (Ico_subset_Icc_self ht))
    hy₂c (fun t ht => (h₂ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hy₂_mem t (Ico_subset_Icc_self ht)) h0

end Hilbert16.BoxKernels
