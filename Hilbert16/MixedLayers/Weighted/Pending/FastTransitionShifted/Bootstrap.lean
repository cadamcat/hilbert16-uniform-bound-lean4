import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
/-!
# A continuity bootstrap on the unit interval
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set

/- Proof sketch. First show `f τ < b` on `[0, 1]`. Otherwise the set `B := {τ ∈ Icc 0 1 | b ≤ f τ}` is nonempty and closed
(`ContinuousOn.preimage_isClosed_of_isClosed` with `isClosed_Ici`), and bounded below, so it contains `τ₁ := sInf B`
(`IsClosed.csInf_mem`). Every `σ ∈ Ico 0 τ₁` is not in `B` (it is below the infimum), so `f σ < b`; `hstep τ₁` gives
`f τ₁ ≤ a < b`, contradicting `τ₁ ∈ B`. Then `hstep τ` applies at every `τ` (its premise holds by the first part). -/
/-- If a continuous function on `[0, 1]` is at most `a` wherever it stayed below `b > a` before, it is at most `a` everywhere. -/
theorem le_of_continuity_bootstrap {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc 0 1)) (hab : a < b)
    (hstep : ∀ τ ∈ Icc (0 : ℝ) 1, (∀ σ ∈ Ico 0 τ, f σ < b) → f τ ≤ a) :
    ∀ τ ∈ Icc (0 : ℝ) 1, f τ ≤ a := by
  have hclosed : IsClosed (Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici b) :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hbelow : ∀ τ ∈ Icc (0 : ℝ) 1, f τ < b := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨τ₀, hτ₀, hfτ₀⟩ := hcon
    have hne : (Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici b).Nonempty := ⟨τ₀, hτ₀, hfτ₀⟩
    have hbdd : BddBelow (Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici b) := ⟨0, fun _ hx => hx.1.1⟩
    have hmem : sInf (Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici b) ∈ Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici b :=
      hclosed.csInf_mem hne hbdd
    have hτ₁Icc : sInf (Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici b) ∈ Icc (0 : ℝ) 1 := hmem.1
    have hfτ₁ : b ≤ f (sInf (Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici b)) := hmem.2
    have hprem : ∀ σ ∈ Ico (0 : ℝ) (sInf (Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici b)), f σ < b := by
      intro σ hσ
      by_contra hcon2
      push_neg at hcon2
      have hσS : σ ∈ Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici b :=
        ⟨⟨hσ.1, le_trans hσ.2.le hτ₁Icc.2⟩, hcon2⟩
      have hle : sInf (Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici b) ≤ σ := csInf_le hbdd hσS
      exact absurd hσ.2 (not_lt.mpr hle)
    have hle : f (sInf (Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici b)) ≤ a := hstep _ hτ₁Icc hprem
    linarith
  intro τ hτ
  exact hstep τ hτ (fun σ hσ => hbelow σ ⟨hσ.1, le_trans hσ.2.le hτ.2⟩)

end Hilbert16.MixedLayers
