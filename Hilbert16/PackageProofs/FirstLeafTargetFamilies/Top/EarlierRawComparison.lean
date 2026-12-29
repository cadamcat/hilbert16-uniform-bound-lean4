import Hilbert16.PackageProofs.FiniteChildIsolation.PieceEvaluation
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TransitionIdentity
/-!
# Actual raw values on a common earlier-child region

The selected lift and physical input identify the upgraded raw child with
the later family's literal evaluation. Region membership is kept explicit.
Source: 03-separation.tex:1080–1092,1211–1218.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.ChildUpgradeTransport

/-- Evaluations at the same lifted input have equal values on their
actual domains, with separately supplied input functions. -/
theorem leaf_lifted_empty_jet_eq {Tag : Type} {s : ℕ} {g : LiftedFunction Tag s}
    {D₁ D₂ : Set ℂ} {input₁ input₂ : ℂ → ComplexSpace s}
    (E₁ : LiftedEvaluation g D₁ input₁) (E₂ : LiftedEvaluation g D₂ input₂)
    (lift : E₁.lift = E₂.lift) (z : ℂ) (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂)
    (input : input₁ z = input₂ z) : E₁.jet [] z = E₂.jet [] z := by
  obtain ⟨W₁, r₁, _, hzW₁, htag₁, hrep₁⟩ := E₁.locally_represented z hz₁
  obtain ⟨W₂, r₂, _, hzW₂, htag₂, hrep₂⟩ := E₂.locally_represented z hz₂
  have hlocal₁ := hrep₁ z ⟨hzW₁, hz₁⟩
  have hlocal₂ := hrep₂ z ⟨hzW₂, hz₂⟩
  have heq : g.value r₁ (input₁ z) = g.value r₂ (input₂ z) := by
    rw [← input]
    exact g.overlap r₁ r₂ (htag₁.trans (lift.trans htag₂.symm))
      ⟨hlocal₁.1, by rw [input]; exact hlocal₂.1⟩
  calc
    E₁.jet [] z = g.value r₁ (input₁ z) := by
      simpa only [complexIndependentJet] using hlocal₁.2 []
    _ = g.value r₂ (input₂ z) := heq
    _ = E₂.jet [] z := by
      simpa only [complexIndependentJet] using (hlocal₂.2 []).symm

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
