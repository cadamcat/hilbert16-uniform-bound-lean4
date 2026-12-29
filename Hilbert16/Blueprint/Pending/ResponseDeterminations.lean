import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PacketData
namespace Hilbert16.Blueprint

private theorem liftedEvaluation_jet_nil_eq {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} {D₁ D₂ : Set ℂ} {input₁ input₂ : ℂ → ComplexSpace d}
    (E₁ : LiftedEvaluation g D₁ input₁) (E₂ : LiftedEvaluation g D₂ input₂)
    (hlift : E₁.lift = E₂.lift)
    {z : ℂ} (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂)
    (hinput : input₁ z = input₂ z) :
    E₁.jet [] z = E₂.jet [] z := by
  obtain ⟨W₁, r₁, -, hzW₁, htag₁, hrep₁⟩ := E₁.locally_represented z hz₁
  obtain ⟨W₂, r₂, -, hzW₂, htag₂, hrep₂⟩ := E₂.locally_represented z hz₂
  have h1 := hrep₁ z ⟨hzW₁, hz₁⟩
  have h2 := hrep₂ z ⟨hzW₂, hz₂⟩
  have hjet1 : E₁.jet [] z = g.value r₁ (input₁ z) := h1.2 []
  have hjet2 : E₂.jet [] z = g.value r₂ (input₂ z) := h2.2 []
  have htag : g.tag r₁ = g.tag r₂ := by rw [htag₁, htag₂, hlift]
  have hoverlap := g.overlap r₁ r₂ htag
  have hmem : input₁ z ∈ g.domain r₁ ∩ g.domain r₂ := by
    refine ⟨h1.1, ?_⟩
    rw [hinput]
    exact h2.1
  rw [hjet1, hjet2, hoverlap hmem, hinput]

end Hilbert16.Blueprint
