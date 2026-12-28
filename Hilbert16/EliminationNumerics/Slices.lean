import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
/-!
# Differences of slices

For a function `Γ(x, s)` of a point and a real parameter, the `j`-th
derivative in `x` of `Γ(·, η) - Γ(·, 0)` is at most `η` times a bound for the
`(j+1)`-st total derivative. This lets a small parameter carry its smallness
through every fixed derivative without commuting partial derivatives.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a slice is the total derivative restricted to the slice. -/
theorem iteratedFDeriv_slice {Γ : E × ℝ → F} {O : Set (E × ℝ)} (hO : IsOpen O)
    {N : WithTop ℕ∞} (hΓ : ContDiffOn ℝ N Γ O) {x : E} {s : ℝ} (hxs : (x, s) ∈ O) {j : ℕ}
    (hj : (j : WithTop ℕ∞) ≤ N) :
    iteratedFDeriv ℝ j (fun y => Γ (y, s)) x =
      (iteratedFDeriv ℝ j Γ (x, s)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E ℝ) := by
  set a : E × ℝ := (0, s)
  set f : E × ℝ → F := fun z => Γ (z + a)
  set S' : Set (E × ℝ) := (fun z => z + a) ⁻¹' O
  have hS' : IsOpen S' := hO.preimage (continuous_id.add continuous_const)
  have hf : ContDiffOn ℝ N f S' :=
    hΓ.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
  set W : Set E := (ContinuousLinearMap.inl ℝ E ℝ) ⁻¹' S'
  have hW : IsOpen W := hS'.preimage (ContinuousLinearMap.inl ℝ E ℝ).continuous
  have hxW : x ∈ W := by
    show (x, (0 : ℝ)) + a ∈ O
    simpa [a] using hxs
  have hslice : (fun y => Γ (y, s)) = f ∘ (ContinuousLinearMap.inl ℝ E ℝ) := by
    funext y; simp [f, a]
  rw [hslice, ← iteratedFDerivWithin_of_isOpen j hW hxW,
    (ContinuousLinearMap.inl ℝ E ℝ).iteratedFDerivWithin_comp_right hf hS'.uniqueDiffOn
      hW.uniqueDiffOn hxW hj,
    iteratedFDerivWithin_of_isOpen j hS' hxW, iteratedFDeriv_comp_add_right]
  simp [a]

/-- Slice differences carry the length of the parameter interval. -/
theorem norm_iteratedFDeriv_slice_sub_le {Γ : E × ℝ → F} {U : Set E} (hU : IsOpen U)
    {η : ℝ} (hη : 0 < η) {m : ℕ}
    (hΓ : ContDiffOn ℝ (m + 1 : ℕ) Γ (U ×ˢ Ioo (-η) (2 * η))) {C : ℝ}
    (hC : ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ z ∈ U ×ˢ Ioo (-η) (2 * η),
      ‖iteratedFDeriv ℝ i Γ z‖ ≤ C) :
    ∀ x ∈ U, ∀ j, j ≤ m →
      ‖iteratedFDeriv ℝ j (fun y => Γ (y, η) - Γ (y, 0)) x‖ ≤ C * η := by
  intro x hx j hj
  set O := U ×ˢ Ioo (-η) (2 * η)
  have hO : IsOpen O := hU.prod isOpen_Ioo
  have hmem : ∀ s ∈ Icc (0 : ℝ) η, (x, s) ∈ O := fun s hs =>
    ⟨hx, by constructor <;> linarith [hs.1, hs.2]⟩
  have hjN : ((j : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (show j ≤ m + 1 by omega)
  have hcd : ∀ s ∈ Icc (0 : ℝ) η, ContDiffAt ℝ j (fun y => Γ (y, s)) x := by
    intro s hs
    have h1 : ContDiffOn ℝ j Γ O := hΓ.of_le hjN
    have h2 : ContDiffAt ℝ j Γ (x, s) := h1.contDiffAt (hO.mem_nhds (hmem s hs))
    exact h2.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hsub : iteratedFDeriv ℝ j (fun y => Γ (y, η) - Γ (y, 0)) x =
      iteratedFDeriv ℝ j (fun y => Γ (y, η)) x - iteratedFDeriv ℝ j (fun y => Γ (y, 0)) x :=
    iteratedFDeriv_sub_apply (hcd η ⟨hη.le, le_rfl⟩) (hcd 0 ⟨le_rfl, hη.le⟩)
  rw [hsub, iteratedFDeriv_slice hO hΓ (hmem η ⟨hη.le, le_rfl⟩) hjN,
    iteratedFDeriv_slice hO hΓ (hmem 0 ⟨le_rfl, hη.le⟩) hjN]
  have hlin : (iteratedFDeriv ℝ j Γ (x, η)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E ℝ) -
      (iteratedFDeriv ℝ j Γ (x, 0)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E ℝ) =
      (iteratedFDeriv ℝ j Γ (x, η) - iteratedFDeriv ℝ j Γ (x, 0)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E ℝ) := by
    ext v; simp
  rw [hlin]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hinl : ∏ _i : Fin j, ‖ContinuousLinearMap.inl ℝ E ℝ‖ ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E ℝ)
  set φ : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin j => E × ℝ) F :=
    fun s => iteratedFDeriv ℝ j Γ (x, s)
  have hφ : ∀ s ∈ Icc (0 : ℝ) η, HasDerivWithinAt φ
      (fderiv ℝ (iteratedFDeriv ℝ j Γ) (x, s) (0, 1)) (Icc 0 η) s := by
    intro s hs
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ j Γ) (x, s) := by
      have hjlt : ((j : ℕ) : WithTop ℕ∞) < ((m + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (show j < m + 1 by omega)
      have h1 := (hΓ.contDiffAt (hO.mem_nhds (hmem s hs)))
      exact (h1.differentiableAt_iteratedFDeriv hjlt)
    have hin : HasDerivAt (fun s' : ℝ => (x, s')) ((0 : E), (1 : ℝ)) s :=
      (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt s hin).hasDerivWithinAt
  have hbound : ∀ s ∈ Ico (0 : ℝ) η,
      ‖fderiv ℝ (iteratedFDeriv ℝ j Γ) (x, s) (0, 1)‖ ≤ C := by
    intro s hs
    have hsI : s ∈ Icc (0 : ℝ) η := Ico_subset_Icc_self hs
    calc ‖fderiv ℝ (iteratedFDeriv ℝ j Γ) (x, s) (0, 1)‖
        ≤ ‖fderiv ℝ (iteratedFDeriv ℝ j Γ) (x, s)‖ * ‖((0 : E), (1 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ (iteratedFDeriv ℝ j Γ) (x, s)‖ * 1 := by
          gcongr; simp
      _ = ‖iteratedFDeriv ℝ (j + 1) Γ (x, s)‖ := by rw [mul_one, norm_fderiv_iteratedFDeriv]
      _ ≤ C := hC (j + 1) (by omega) (by omega) _ (hmem s hsI)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hφ hbound η ⟨hη.le, le_rfl⟩
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hbound 0 ⟨le_rfl, hη⟩)
  calc ‖iteratedFDeriv ℝ j Γ (x, η) - iteratedFDeriv ℝ j Γ (x, 0)‖ *
        ∏ _i : Fin j, ‖ContinuousLinearMap.inl ℝ E ℝ‖
      ≤ ‖iteratedFDeriv ℝ j Γ (x, η) - iteratedFDeriv ℝ j Γ (x, 0)‖ * 1 :=
        mul_le_mul_of_nonneg_left hinl (norm_nonneg _)
    _ ≤ C * (η - 0) := by rw [mul_one]; exact hmv
    _ = C * η := by ring

end Hilbert16.EliminationNumerics
