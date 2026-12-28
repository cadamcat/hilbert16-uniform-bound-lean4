import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearLogInsertion
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LogarithmicGraph
/-! # Linear backgrounds and faithful projections along exact refinements -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Subsequence selection preserves the same ordinary linear background. -/
theorem LinearFlagBackground.restrict {s k n : ℕ} {F : FlagSignature s k}
    {A : OrdinaryFlag F n} {B : Space n →L[ℝ] Space s}
    (hB : LinearFlagBackground A B) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    LinearFlagBackground (restrictFlag A σ hσ) B :=
  ⟨fun q => hB.1 (σ q), hB.2⟩

/-- Restriction is the identity on the full independent coordinate space. -/
theorem faithfulLinearLogExtension_restrict {s k n : ℕ} {F : FlagSignature s k}
    (A : OrdinaryFlag F n) (B : Space n →L[ℝ] Space s)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    FaithfulLinearLogExtension (RetainingExtension.restrict A σ hσ) B B := by
  have hp : ∀ x, retainedCoordinateProjection (RetainingExtension.restrict A σ hσ) x = x := by
    intro x
    rw [retainedCoordinateProjection_apply]
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [RetainingExtension.restrict] <;> rfl
  constructor
  · intro x hx
    change retainedCoordinateProjection (RetainingExtension.restrict A σ hσ) x ∈
      LinearFlagGraph F B
    rw [hp]
    exact hx
  · intro x _ y _ h
    exact (hp x).symm.trans (h.trans (hp y))

/-- A concrete refinement carries a linear ordinary background and a
faithful projection of its exact logarithmic graph.
Source: 02-flags.tex:109–158. -/
def LinearLogLift {s k n : ℕ} {F : FlagSignature s k} {A : OrdinaryFlag F n}
    (E : RetainingExtension A) (B : Space n →L[ℝ] Space s) : Prop :=
  ∃ B' : Space E.ordinaryCount →L[ℝ] Space E.scaleCount,
    LinearFlagBackground E.flag B' ∧ FaithfulLinearLogExtension E B B'

/-- The identity refinement retains its given linear background. -/
theorem LinearLogLift.refl {s k n : ℕ} {F : FlagSignature s k}
    {A : OrdinaryFlag F n} {B : Space n →L[ℝ] Space s}
    (hB : LinearFlagBackground A B) : LinearLogLift (RetainingExtension.refl A) B :=
  ⟨B, hB, faithfulLinearLogExtension_refl A B⟩

/-- Selecting a subsequence changes no independent relation. -/
theorem LinearLogLift.restrict {s k n : ℕ} {F : FlagSignature s k}
    {A : OrdinaryFlag F n} {B : Space n →L[ℝ] Space s}
    (hB : LinearFlagBackground A B) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    LinearLogLift (RetainingExtension.restrict A σ hσ) B :=
  ⟨B, hB.restrict σ hσ, faithfulLinearLogExtension_restrict A B σ hσ⟩

/-- Compose the actual background and injective retained projection. -/
theorem LinearLogLift.trans {s k n : ℕ} {F : FlagSignature s k}
    {A : OrdinaryFlag F n} {E : RetainingExtension A} {D : RetainingExtension E.flag}
    {B : Space n →L[ℝ] Space s}
    {B' : Space E.ordinaryCount →L[ℝ] Space E.scaleCount}
    (hE : FaithfulLinearLogExtension E B B') (hD : LinearLogLift D B') :
    LinearLogLift (E.trans D) B := by
  obtain ⟨B'', hB'', hf⟩ := hD
  exact ⟨B'', hB'', hE.trans hf⟩

end Hilbert16.RawPackets
