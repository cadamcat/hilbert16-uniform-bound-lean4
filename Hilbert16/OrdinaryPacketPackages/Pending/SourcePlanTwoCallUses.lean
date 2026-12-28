import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
/-! # New uses of two canonical source plans -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The own-band use attached to one listed main label. -/
def sourceLabelBandUses (x : Bool × PacketLabel m) : List (PacketDomainUse m) :=
  if h : x.2.1.val < m then [⟨x.1, x.2, none, ⟨x.2.1.val, h⟩, .band⟩] else []

/-- Every new use in the later canonical source plan comes from a new
original use, label or transition. The witness of this origin is the use itself.
Source: 03-separation.tex:62–76,91–112; 04-calculus.tex:101–158. -/
theorem initialSourcePlan_newUse_from_new_item (C : PacketCore Tag F n b)
    (K L : PacketRequest m n k b) (y : PacketDomainUse m)
    (hy : y ∈ (buildInitialSourcePlan C L).working.domainUses)
    (hnew : y ∉ (buildInitialSourcePlan C K).working.domainUses) :
    (y ∈ L.domainUses ∧ y ∉ K.domainUses) ∨
      (∃ x ∈ L.labels, x ∉ K.labels ∧ y ∈ sourceLabelBandUses x) ∨
      ∃ t ∈ L.transitions, t ∉ K.transitions ∧
        (y ∈ sourceMainUses C t ∨ y ∈ sourceBackgroundUses C t) := by
  rw [mem_buildInitialSourcePlan_domainUses] at hy hnew
  rcases hy with (asked | band) | zero | ⟨t, transition, used⟩
  · exact Or.inl ⟨asked, fun old => hnew (Or.inl (Or.inl old))⟩
  · obtain ⟨x, hx, useOfLabel⟩ := List.mem_flatMap.mp band
    refine Or.inr (Or.inl ⟨x, Finset.mem_toList.mp hx, ?_, useOfLabel⟩)
    intro old
    exact hnew (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr old, useOfLabel⟩)))
  · exact (hnew (Or.inr (Or.inl zero))).elim
  · exact Or.inr (Or.inr ⟨t, transition, fun old => hnew (Or.inr (Or.inr ⟨t, old, used⟩)), used⟩)

/-- A new planned label is listed by a new label or a new transition. -/
theorem initialSourcePlan_newLabel_from_new_item (C : PacketCore Tag F n b)
    (K L : PacketRequest m n k b) (x : Bool × PacketLabel m)
    (hit : x ∈ (buildInitialSourcePlan C L).working.labels)
    (fresh : x ∉ (buildInitialSourcePlan C K).working.labels) :
    (x ∈ L.labels ∧ x ∉ K.labels) ∨
      ∃ t ∈ L.transitions, t ∉ K.transitions ∧ (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) = x := by
  rw [mem_buildInitialSourcePlan_labels] at hit fresh
  rcases hit with (listed | zero) | ⟨t, transition, parent⟩
  · exact Or.inl ⟨listed, fun old => fresh (Or.inl (Or.inl old))⟩
  · exact (fresh (Or.inl (Or.inr zero))).elim
  · exact Or.inr ⟨t, transition, fun old => fresh (Or.inr ⟨t, old, parent⟩), parent⟩

#print axioms initialSourcePlan_newUse_from_new_item
#print axioms initialSourcePlan_newLabel_from_new_item

end Hilbert16.OrdinaryPacketPackages
