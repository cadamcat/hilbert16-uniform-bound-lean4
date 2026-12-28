import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue
/-!
# Reparametrization of a passage by a regular clock

A clock with nonvanishing derivative along an open time interval is strictly
monotone there, and its inverse is differentiable. A state whose derivative
is `G` times the clock derivative is then, as a function of the clock, a
solution with derivative `G`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Filter
open scoped Topology

/-- The image of an open interval under a continuous strictly monotone or
antitone function is a neighborhood of each image point. -/
theorem image_Ioo_mem_nhds {θ : ℝ → ℝ} {α β s : ℝ} (hs : s ∈ Ioo α β)
    (hc : ContinuousOn θ (Ioo α β))
    (hm : StrictMonoOn θ (Ioo α β) ∨ StrictAntiOn θ (Ioo α β)) :
    θ '' Ioo α β ∈ 𝓝 (θ s) := by
  obtain ⟨s₁, hs₁, hs₁s⟩ : ∃ s₁, s₁ ∈ Ioo α β ∧ s₁ < s :=
    ⟨(α + s) / 2, ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩, by linarith [hs.1]⟩
  obtain ⟨s₂, hs₂, hss₂⟩ : ∃ s₂, s₂ ∈ Ioo α β ∧ s < s₂ :=
    ⟨(s + β) / 2, ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩, by linarith [hs.2]⟩
  have hsub : Icc s₁ s₂ ⊆ Ioo α β := fun y hy => ⟨by linarith [hs₁.1, hy.1], by linarith [hs₂.2, hy.2]⟩
  have hcI : ContinuousOn θ (Icc s₁ s₂) := hc.mono hsub
  have hle : s₁ ≤ s₂ := by linarith
  rcases hm with hm | hm
  · have hlo : θ s₁ < θ s := hm hs₁ hs hs₁s
    have hhi : θ s < θ s₂ := hm hs hs₂ hss₂
    have hIcc : Icc (θ s₁) (θ s₂) ⊆ θ '' Ioo α β := fun y hy => by
      obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc hle hcI hy
      exact ⟨c, hsub hc, hcy⟩
    exact Filter.mem_of_superset (Icc_mem_nhds hlo hhi) hIcc
  · have hlo : θ s < θ s₁ := hm hs₁ hs hs₁s
    have hhi : θ s₂ < θ s := hm hs hs₂ hss₂
    have hIcc : Icc (θ s₂) (θ s₁) ⊆ θ '' Ioo α β := fun y hy => by
      obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc' hle hcI hy
      exact ⟨c, hsub hc, hcy⟩
    exact Filter.mem_of_superset (Icc_mem_nhds hhi hlo) hIcc

/-- Reparametrization by a regular clock. -/
theorem clock_reparam {θ v θ' G : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hθ : ∀ s ∈ Ioo α β, HasDerivAt θ (θ' s) s) (hθ0 : ∀ s ∈ Ioo α β, θ' s ≠ 0)
    (hv : ∀ s ∈ Ioo α β, HasDerivAt v (G s * θ' s) s) :
    ∃ ψ : ℝ → ℝ, (StrictMonoOn θ (Ioo α β) ∨ StrictAntiOn θ (Ioo α β)) ∧
      (∀ s ∈ Ioo α β, ψ (θ s) = s) ∧
      ∀ s ∈ Ioo α β, HasDerivAt (fun ϑ => v (ψ ϑ)) (G s) (θ s) := by
  have hc : ContinuousOn θ (Ioo α β) := fun s hs => (hθ s hs).continuousAt.continuousWithinAt
  have hinj : InjOn θ (Ioo α β) := by
    intro s₁ hs₁ s₂ hs₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsub : Icc s₁ s₂ ⊆ Ioo α β := fun y hy =>
        ⟨by linarith [hs₁.1, hy.1], by linarith [hs₂.2, hy.2]⟩
      obtain ⟨c, hcI, hc0⟩ := exists_hasDerivAt_eq_zero hlt (hc.mono hsub) heq
        (fun y hy => hθ y (hsub (Ioo_subset_Icc_self hy)))
      exact hθ0 c (hsub (Ioo_subset_Icc_self hcI)) hc0
    · have hsub : Icc s₂ s₁ ⊆ Ioo α β := fun y hy =>
        ⟨by linarith [hs₂.1, hy.1], by linarith [hs₁.2, hy.2]⟩
      obtain ⟨c, hcI, hc0⟩ := exists_hasDerivAt_eq_zero hlt (hc.mono hsub) heq.symm
        (fun y hy => hθ y (hsub (Ioo_subset_Icc_self hy)))
      exact hθ0 c (hsub (Ioo_subset_Icc_self hcI)) hc0
  have hm := ContinuousOn.strictMonoOn_of_injOn_Ioo hαβ hc hinj
  set ψ := Function.invFunOn θ (Ioo α β) with hψ
  have hleft : ∀ s ∈ Ioo α β, ψ (θ s) = s := fun s hs => hinj.leftInvOn_invFunOn hs
  refine ⟨ψ, hm, hleft, fun s hs => ?_⟩
  have hnhds := image_Ioo_mem_nhds hs hc hm
  -- ψ maps the image back onto the interval
  have himg : ψ '' (θ '' Ioo α β) = Ioo α β := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [hleft x hx]; exact hx
    · intro hy
      exact ⟨θ y, ⟨y, hy, rfl⟩, hleft y hy⟩
  have hIoo : Ioo α β ∈ 𝓝 (ψ (θ s)) := by
    rw [hleft s hs]; exact Ioo_mem_nhds hs.1 hs.2
  have hcont : ContinuousAt ψ (θ s) := by
    rcases hm with hm | hm
    · have hmono : MonotoneOn ψ (θ '' Ioo α β) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        rw [hleft x hx, hleft y hy]
        exact (hm.le_iff_le hx hy).mp hxy
      exact continuousAt_of_monotoneOn_of_image_mem_nhds hmono hnhds (by rw [himg]; exact hIoo)
    · have hanti : MonotoneOn (fun y => OrderDual.toDual (ψ y)) (θ '' Ioo α β) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        simp only [OrderDual.toDual_le_toDual]
        rw [hleft x hx, hleft y hy]
        exact le_of_not_gt fun h => absurd hxy (not_le.mpr (hm hx hy h))
      have hD : (fun y => OrderDual.toDual (ψ y)) '' (θ '' Ioo α β) ∈
          𝓝 (OrderDual.toDual (ψ (θ s))) := by
        rw [← Set.image_image (g := OrderDual.toDual) (f := ψ), himg]
        have e : (OrderDual.toDual '' Ioo α β : Set ℝᵒᵈ) = OrderDual.ofDual ⁻¹' Ioo α β := by
          ext y; simp
        rw [e]
        exact continuous_ofDual.continuousAt.preimage_mem_nhds hIoo
      have h := continuousAt_of_monotoneOn_of_image_mem_nhds hanti hnhds hD
      exact continuous_ofDual.continuousAt.comp h
  have hev : ∀ᶠ y in 𝓝 (θ s), θ (ψ y) = y := by
    filter_upwards [hnhds] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hleft x hx]
  have hψd : HasDerivAt ψ (θ' s)⁻¹ (θ s) := by
    have h : HasDerivAt θ (θ' s) (ψ (θ s)) := by rw [hleft s hs]; exact hθ s hs
    exact HasDerivAt.of_local_left_inverse hcont h (hθ0 s hs) hev
  have hvd : HasDerivAt v (G s * θ' s) (ψ (θ s)) := by rw [hleft s hs]; exact hv s hs
  have hcomp := hvd.comp (θ s) hψd
  rw [mul_assoc, mul_inv_cancel₀ (hθ0 s hs), mul_one] at hcomp
  exact hcomp

#print axioms clock_reparam

end Hilbert16.TerminalAnnuli
