import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.ReplayedBlockWidth
import Hilbert16.CleanRoom.Tools.StartRoomTransport
/-! # The free room along the stored center prefix

The stored center prefix of a thickness stores, selects, normalizes, forms
the center sum, replaces the regular coordinate and re-anchors; none of these
operations cuts the free inputs, and neither does the zero section. So the
zero section of the stored prefix keeps the free room of the chart it starts
from, near its anchors, and the start room of the lower block passes to the
stage of the parent block along its clock.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:84–98,710–748,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- No operation of the stored center prefix cuts the free inputs. -/
theorem thicknessList_noCut (S : List Instruction)
    (absorbs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f)
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀)
    (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n)
    (b : Space a) (u : Space 1) :
    ∀ i ∈ thicknessList S f b₀ c₀ L₀ Y e l a z b u, i.noCut := by
  intro i hi
  by_cases hiS : i ∈ S
  · obtain ⟨_,_,_,_,_,rfl⟩ := absorbs i hiS
    trivial
  · simp [thicknessList,Replacement.regular,Replacement.withFresh,hiS] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      trivial

private theorem thicknessList_section_uncut {X U K : Endpoint source}
    (sec : SectionOf U K) (S : List Instruction)
    (absorbs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f)
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀)
    (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n)
    (b : Space a) (u : Space 1)
    (list : U.instructions = X.instructions ++ thicknessList S f b₀ c₀ L₀ Y e l a z b u) :
    ∀ i ∈ K.instructions.drop X.instructions.length, i.noCut := by
  rw [sec.2.2.2.2, list, List.append_assoc, List.drop_left]
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact thicknessList_noCut S absorbs f b₀ c₀ L₀ Y e l a z b u i hi
  · rw [List.mem_singleton] at hi
    subst hi
    trivial

/-- The zero section of the stored center prefix keeps the free room of the
chart it starts from, near its anchors. -/
theorem Endpoint.keepsFreeDomain_of_thicknessList {X U K : Endpoint source} (hU : X.Earlier U)
    (sec : SectionOf U K) (S : List Instruction)
    (absorbs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f)
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀)
    (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n)
    (b : Space a) (u : Space 1)
    (list : U.instructions = X.instructions ++ thicknessList S f b₀ c₀ L₀ Y e l a z b u) :
    X.KeepsFreeDomain K :=
  (hU.trans sec.2.2.2.1).keepsFreeDomain
    (thicknessList_section_uncut sec S absorbs f b₀ c₀ L₀ Y e l a z b u list)

/-- The selected center section preserves the condition on cuts of its incoming history. -/
theorem Endpoint.cutsKeepSlices_of_thicknessList {X U K : Endpoint source} (hU : X.Earlier U)
    (sec : SectionOf U K) (S : List Instruction)
    (absorbs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f)
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀)
    (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n)
    (b : Space a) (u : Space 1)
    (list : U.instructions = X.instructions ++ thicknessList S f b₀ c₀ L₀ Y e l a z b u)
    (cuts : X.history.chain.cutsKeepSlices) : K.history.chain.cutsKeepSlices :=
  (hU.trans sec.2.2.2.1).cutsKeepSlices_uncut cuts
    (thicknessList_section_uncut sec S absorbs f b₀ c₀ L₀ Y e l a z b u list)

#print axioms thicknessList_noCut
#print axioms Endpoint.keepsFreeDomain_of_thicknessList
#print axioms Endpoint.cutsKeepSlices_of_thicknessList

end Hilbert16.CleanRoom
