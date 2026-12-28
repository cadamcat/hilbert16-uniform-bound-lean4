import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
/-
Two evaluations of one lifted function, read at the same input and the same
retained tag, have one empty jet on the intersection of their domains.
-/

noncomputable section

namespace Hilbert16.ChildIsolation

open Hilbert16.Blueprint

/-
Unpack `locally_represented` at `z` for both evaluations. The two
representatives carry the same tag, and both domains contain `input z`.
`LiftedFunction.overlap` identifies the representative values there. The
empty `complexIndependentJet` is that value, so the empty jets agree.
-/
theorem liftedEvaluation_empty_jet_eq
    {Tag : Type} {n : ℕ} {g : LiftedFunction Tag n}
    {D₁ D₂ : Set ℂ} {input : ℂ → ComplexSpace n}
    (E₁ : LiftedEvaluation g D₁ input) (E₂ : LiftedEvaluation g D₂ input)
    (hlift : E₁.lift = E₂.lift) {z : ℂ} (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂) :
    E₁.jet [] z = E₂.jet [] z := by
  obtain ⟨W₁, r₁, _, hzW₁, htag₁, hrep₁⟩ := E₁.locally_represented z hz₁
  obtain ⟨W₂, r₂, _, hzW₂, htag₂, hrep₂⟩ := E₂.locally_represented z hz₂
  have hlocal₁ := hrep₁ z ⟨hzW₁, hz₁⟩
  have hlocal₂ := hrep₂ z ⟨hzW₂, hz₂⟩
  have hvalue : g.value r₁ (input z) = g.value r₂ (input z) := by
    apply g.overlap r₁ r₂ (htag₁.trans (hlift.trans htag₂.symm))
    exact ⟨hlocal₁.1, hlocal₂.1⟩
  calc
    E₁.jet [] z = g.value r₁ (input z) := by
      simpa only [complexIndependentJet] using hlocal₁.2 []
    _ = g.value r₂ (input z) := hvalue
    _ = E₂.jet [] z := by
      symm
      simpa only [complexIndependentJet] using hlocal₂.2 []

end Hilbert16.ChildIsolation
