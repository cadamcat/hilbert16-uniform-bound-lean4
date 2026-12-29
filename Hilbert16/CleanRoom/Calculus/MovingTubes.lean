import Mathlib.Topology.Compactness.Compact
import Hilbert16.Blueprint.Controls
import Hilbert16.IndependentDerivatives.Data
import Hilbert16.IndependentDerivatives.RetainedTailHeld
import Hilbert16.IndependentDerivatives.CapturedDerivativeWords
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedOwningWordBounds
/-! # Nearby closed comparison fibers in an open tube -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

/-- A fixed open comparison tube contains all nearby closed comparison
fibers when the source point, Taylor center and radius vary continuously.
Source: `04-calculus.tex:825–846,894–912,927–939`. -/
theorem eventually_moving_broad_fiber_in_tube {X : Type} [TopologicalSpace X]
    {p q : ℕ} {D : Set (ComplexSpace p × ComplexSpace q)} (openD : IsOpen D)
    {U : Set X} (openU : IsOpen U) {z : X} (hz : z ∈ U)
    (source : X → ComplexSpace p) (center : X → ComplexSpace q) (radius : X → ℝ)
    (sourceContinuous : ContinuousOn source U) (centerContinuous : ContinuousOn center U)
    (radiusContinuous : ContinuousOn radius U) (positive : 0 < radius z)
    (inside : ∀ x ∈ closedBall (center z) (radius z), (source z, x) ∈ D) :
    ∀ᶠ u in 𝓝 z, ∀ x ∈ closedBall (center u) (radius u), (source u, x) ∈ D := by
  let normalized (v : X × ComplexSpace q) :=
    (source v.1, center v.1 + radius v.1 • v.2)
  let W := (U ×ˢ (univ : Set (ComplexSpace q))) ∩ normalized ⁻¹' D
  have mapped : ContinuousOn normalized (U ×ˢ univ) := by
    have fst : MapsTo Prod.fst (U ×ˢ (univ : Set (ComplexSpace q))) U := fun _ h => h.1
    have src := sourceContinuous.comp continuous_fst.continuousOn fst
    have base := centerContinuous.comp continuous_fst.continuousOn fst
    have scale := radiusContinuous.comp continuous_fst.continuousOn fst
    exact src.prodMk (base.add (scale.smul continuous_snd.continuousOn))
  have openW : IsOpen W := mapped.isOpen_inter_preimage (openU.prod isOpen_univ) openD
  let closed := closedBall (0 : ComplexSpace q) 1
  have covered : {z} ×ˢ closed ⊆ W := by
    rintro ⟨v, e⟩ ⟨eq, he⟩
    have same : v = z := mem_singleton_iff.mp eq
    subst v
    refine ⟨⟨hz, mem_univ _⟩, inside _ ?_⟩
    have length : ‖e‖ ≤ 1 := by simpa only [closed, mem_closedBall, dist_zero_right] using he
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos positive]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left length positive.le
  obtain ⟨V, E, openV, _, hitV, hitE, product⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact {z}) (isCompact_closedBall (0 : ComplexSpace q) 1) openW covered
  have eventuallyPositive : ∀ᶠ u in 𝓝 z, 0 < radius u :=
    (radiusContinuous z hz |>.continuousAt (openU.mem_nhds hz)).eventually (Ioi_mem_nhds positive)
  filter_upwards [openV.mem_nhds (hitV (mem_singleton z)), eventuallyPositive] with u hu pos
  intro x hx
  let e := (radius u)⁻¹ • (x - center u)
  have radiusBound : ‖x - center u‖ ≤ radius u := by
    simpa only [mem_closedBall, dist_eq_norm] using hx
  have eSmall : e ∈ closed := by
    rw [show closed = closedBall (0 : ComplexSpace q) 1 from rfl, mem_closedBall, dist_zero_right]
    change ‖(radius u)⁻¹ • (x - center u)‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos)]
    exact (mul_le_mul_of_nonneg_left radiusBound (inv_nonneg.mpr pos.le)).trans_eq (inv_mul_cancel₀ pos.ne')
  have exactPoint : center u + radius u • e = x := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ pos.ne', one_smul, add_sub_cancel]
  have read := (product (show (u, e) ∈ V ×ˢ E from ⟨hu, hitE eSmall⟩)).2
  change (source u, center u + radius u • e) ∈ D at read
  rwa [exactPoint] at read

end Hilbert16.CleanRoom
