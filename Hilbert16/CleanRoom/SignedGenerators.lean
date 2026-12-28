import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # A common list of monomial generators with both signs

Include the inverses of the finitely many moderate generators.
A product using the old charged monomials and the fixed opening
factors then uses only nonnegative multiplicities of this list.
Source: `05-elimination.tex:69–82,419–423,452–461,668–671`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Factors

variable {m n : ℕ} {G : Finset (Space m)} {α : Space m}

open Classical in
def signed (G : Finset (Space m)) : Finset (Space m) := G ∪ G.image Neg.neg

theorem mem_signed : α ∈ signed G ↔ α ∈ G ∨ -α ∈ G := by
  classical
  rw [signed, Finset.mem_union, Finset.mem_image]
  exact or_congr_right ⟨fun ⟨x, hx, e⟩ => by rw [← e, neg_neg]; exact hx,
    fun h => ⟨-α, h, neg_neg _⟩⟩

theorem generated.cast_closure (same : n = m) (h : generated G α)
    {U : AddSubgroup (Space n)} (mem : ∀ γ ∈ G, γ ∘ Fin.cast same ∈ U) :
    α ∘ Fin.cast same ∈ U := by
  subst n
  exact AddSubmonoid.closure_induction (motive := fun γ _ => γ ∈ U)
    (fun γ hγ => mem γ hγ) U.zero_mem (fun _ _ _ _ h₁ h₂ => U.add_mem h₁ h₂) h

theorem generated_of_span (h : α ∈ AddSubgroup.closure (G : Set (Space m))) :
    generated (signed G) α := by
  let U := AddSubmonoid.closure (signed G : Set (Space m))
  suffices both : α ∈ U ∧ -α ∈ U from both.1
  refine AddSubgroup.closure_induction (p := fun γ _ => γ ∈ U ∧ -γ ∈ U)
    (fun γ mem => ?_) ?_ (fun γ δ _ _ a b => ?_) (fun γ _ a => ?_) h
  · exact ⟨AddSubmonoid.subset_closure (mem_signed.mpr (.inl mem)),
      AddSubmonoid.subset_closure (mem_signed.mpr (.inr (by rw [neg_neg]; exact mem)))⟩
  · rw [neg_zero]
    exact ⟨U.zero_mem, U.zero_mem⟩
  · rw [neg_add]
    exact ⟨U.add_mem a.1 b.1, U.add_mem a.2 b.2⟩
  · rw [neg_neg]
    exact a.symm

#print axioms generated.cast_closure
#print axioms generated_of_span

end Factors

namespace LiftRequest

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {fixed : PrefixData J} {α : Space I.m}

open Classical in
def generatorList (R : LiftRequest X I L) (fixed : PrefixData J) : Finset (Space I.m) :=
  R.fixedSeeds ∪ fixed.generators.image
    (fun δ => δ ∘ Fin.cast R.augmented.2.2.2.1.current.choose.symm)

theorem inSpan.generated (h : R.inSpan α) (input : fixed.agrees C) :
    Factors.generated (Factors.signed (R.generatorList fixed)) α := by
  classical
  apply Factors.generated_of_span
  have le : R.exponentSpan ≤ AddSubgroup.closure (R.generatorList fixed : Set (Space I.m)) := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro γ (seed | ⟨δ, mem, rfl⟩)
    · exact AddSubgroup.subset_closure (show γ ∈ R.generatorList fixed from
        Finset.mem_union_left _ seed)
    · apply (input.2.2.2.2 δ mem).cast_closure
      intro ν seen
      exact AddSubgroup.subset_closure (show _ ∈ R.generatorList fixed from
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ν, seen, rfl⟩))
  exact le (h rfl)

theorem generator_charge (R : LiftRequest X I L)
    (old : ∀ γ ∈ fixed.generators, R.centerCharge γ)
    (mem : α ∈ Factors.signed (R.generatorList fixed)) : R.centerCharge α := by
  classical
  have bound (γ : Space I.m) (h : γ ∈ R.generatorList fixed) : R.centerCharge γ := by
    rcases Finset.mem_union.mp h with seed | before
    · exact (mem_fixedSeeds.mp seed).2
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp before
    exact (old ν hν).reindex _
  rcases Factors.mem_signed.mp mem with pos | neg
  · exact bound _ pos
  simpa only [neg_neg] using (bound _ neg).neg

#print axioms inSpan.generated
#print axioms generator_charge

end LiftRequest
end Hilbert16.CleanRoom
