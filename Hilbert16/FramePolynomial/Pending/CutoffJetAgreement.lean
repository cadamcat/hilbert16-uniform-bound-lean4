import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
/-! # Jet agreement for single-valued cutoff functions

Source: 03-separation.tex:174–204; 04-calculus.tex:90–127,407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Set Hilbert16.Blueprint

/- Proof sketch: substitute the input equality. At the common point, obtain a local
representative from each evaluation. Their local jet identities identify the two jets with
`complexIndependentJet` of the representative values at that input. Rewrite by `hvalue`.
No retained-tag equality or domain uniformity is used. -/
/-- Evaluations of a lifted function whose representative values coincide have equal jets on
their common domain when their input functions agree.
Source: 03-separation.tex:174–204; 04-calculus.tex:90–127,407–429. -/
theorem cutoffJet_eq_of_value_eq {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    (hvalue : ∀ r s, g.value r = g.value s)
    {D₁ D₂ : Set ℂ} {I₁ I₂ : ℂ → ComplexSpace d}
    (E₁ : LiftedEvaluation g D₁ I₁) (E₂ : LiftedEvaluation g D₂ I₂)
    (hI : I₁ = I₂) (z : ℂ) (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂)
    (word : List (ComplexDerivativeSlot d)) : E₁.jet word z = E₂.jet word z := by
  subst hI
  obtain ⟨W₁, r₁, _, hzW₁, _, hrep₁⟩ := E₁.locally_represented z hz₁
  obtain ⟨W₂, r₂, _, hzW₂, _, hrep₂⟩ := E₂.locally_represented z hz₂
  have hlocal₁ := hrep₁ z ⟨hzW₁, hz₁⟩
  have hlocal₂ := hrep₂ z ⟨hzW₂, hz₂⟩
  rw [hlocal₁.2 word, hlocal₂.2 word, hvalue r₁ r₂]

end Hilbert16.FramePolynomial
