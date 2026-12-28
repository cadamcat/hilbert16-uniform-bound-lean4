import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.Retest.FormalArray
/-! # Room fit of a joined preparation

A room fits the join of a request with finitely many prepared requests when it fits each of them:
the join unites their labels, uses, transitions and requirements and adds nothing else that the
room guard reads.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,245–313. -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- A label of a join of finitely many requests is a label of one of them. -/
private theorem mem_joinPreparedRequests_labels {R : PacketRequest m n k b}
    {reqs : Fin s → PacketRequest m n k b} {x : Bool × PacketLabel m} :
    x ∈ (joinPreparedRequests R reqs).labels ↔ x ∈ R.labels ∨ ∃ i, x ∈ (reqs i).labels := by
  simp [joinPreparedRequests, Finset.mem_union, Finset.mem_biUnion]

/-- A domain use of a join of finitely many requests is a domain use of one of them. -/
private theorem mem_joinPreparedRequests_domainUses {R : PacketRequest m n k b}
    {reqs : Fin s → PacketRequest m n k b} {u : PacketDomainUse m} :
    u ∈ (joinPreparedRequests R reqs).domainUses ↔
      u ∈ R.domainUses ∨ ∃ i, u ∈ (reqs i).domainUses := by
  simp [joinPreparedRequests, List.mem_append, List.mem_flatMap, List.mem_finRange]

/-- A transition of a join of finitely many requests is a transition of one of them. -/
private theorem mem_joinPreparedRequests_transitions {R : PacketRequest m n k b}
    {reqs : Fin s → PacketRequest m n k b} {t : TransitionRequest m} :
    t ∈ (joinPreparedRequests R reqs).transitions ↔
      t ∈ R.transitions ∨ ∃ i, t ∈ (reqs i).transitions := by
  simp [joinPreparedRequests, List.mem_append, List.mem_flatMap, List.mem_finRange]

/-- An ordinary domain requirement of a join of finitely many requests is a requirement of one
of them. -/
private theorem mem_joinPreparedRequests_requirements {R : PacketRequest m n k b}
    {reqs : Fin s → PacketRequest m n k b} {U : Set (ComplexSpace n)} :
    U ∈ (joinPreparedRequests R reqs).ordinaryDomainRequirements ↔
      U ∈ R.ordinaryDomainRequirements ∨ ∃ i, U ∈ (reqs i).ordinaryDomainRequirements := by
  simp [joinPreparedRequests, List.mem_append, List.mem_flatMap, List.mem_finRange]

/-- A new label of a join over a room is a new label of one of the joined requests over that
room. -/
private theorem newLabel_joinPreparedRequests {C : PacketCore Tag F n b}
    {O R : PacketRequest m n k b} {reqs : Fin s → PacketRequest m n k b} {sign : Bool}
    {α : PacketLabel m}
    (hnew : PacketRequest.NewLabel C O (joinPreparedRequests R reqs) sign α) :
    PacketRequest.NewLabel C O R sign α ∨ ∃ i, PacketRequest.NewLabel C O (reqs i) sign α := by
  unfold PacketRequest.NewLabel at hnew ⊢
  rcases hnew with ⟨hmem, hnot⟩ | ⟨u, hu, hnotu, hsign, hlab⟩ | ⟨t, ht, hnott, hwin⟩
  · rcases mem_joinPreparedRequests_labels.1 hmem with h | ⟨i, hi⟩
    · exact Or.inl (Or.inl ⟨h, hnot⟩)
    · exact Or.inr ⟨i, Or.inl ⟨hi, hnot⟩⟩
  · rcases mem_joinPreparedRequests_domainUses.1 hu with h | ⟨i, hi⟩
    · exact Or.inl (Or.inr (Or.inl ⟨u, h, hnotu, hsign, hlab⟩))
    · exact Or.inr ⟨i, Or.inr (Or.inl ⟨u, hi, hnotu, hsign, hlab⟩)⟩
  · rcases mem_joinPreparedRequests_transitions.1 ht with h | ⟨i, hi⟩
    · exact Or.inl (Or.inr (Or.inr ⟨t, h, hnott, hwin⟩))
    · exact Or.inr ⟨i, Or.inr (Or.inr ⟨t, hi, hnott, hwin⟩)⟩

/-- A new item domain of a join over a room is a new item domain of one of the joined requests
over that room. -/
private theorem newItemDomain_joinPreparedRequests {C : PacketCore Tag F n b}
    {O R : PacketRequest m n k b} {reqs : Fin s → PacketRequest m n k b}
    {U : Set (ComplexSpace n)}
    (hnew : PacketRequest.NewItemDomain C O (joinPreparedRequests R reqs) U) :
    PacketRequest.NewItemDomain C O R U ∨ ∃ i, PacketRequest.NewItemDomain C O (reqs i) U := by
  unfold PacketRequest.NewItemDomain at hnew ⊢
  rcases hnew with ⟨t, ht, hnott, hU⟩ | ⟨x, hx, hnotx, hU⟩ | ⟨u, hu, hnotu, hU⟩
  · rcases mem_joinPreparedRequests_transitions.1 ht with h | ⟨i, hi⟩
    · exact Or.inl (Or.inl ⟨t, h, hnott, hU⟩)
    · exact Or.inr ⟨i, Or.inl ⟨t, hi, hnott, hU⟩⟩
  · rcases mem_joinPreparedRequests_labels.1 hx with h | ⟨i, hi⟩
    · exact Or.inl (Or.inr (Or.inl ⟨x, h, hnotx, hU⟩))
    · exact Or.inr ⟨i, Or.inr (Or.inl ⟨x, hi, hnotx, hU⟩)⟩
  · rcases mem_joinPreparedRequests_domainUses.1 hu with h | ⟨i, hi⟩
    · exact Or.inl (Or.inr (Or.inr ⟨u, h, hnotu, hU⟩))
    · exact Or.inr ⟨i, Or.inr (Or.inr ⟨u, hi, hnotu, hU⟩)⟩

/- Proof sketch. Unfold `OrdinaryRoomFits` (Blueprint/PacketData.lean:1161) and
`joinPreparedRequests` (PreparedPolynomialEvaluations.lean:161): its labels are
`R.labels ∪ Finset.univ.biUnion (fun i => (reqs i).labels)`, its uses, transitions and requirements
`R.… ++ (List.finRange s).flatMap fun i => (reqs i).…`. (1) A new label of the join over `O`
(`PacketRequest.NewLabel C O _ sign α`): a new label pair, use or transition of the join is one of `R`
or of some `reqs i` (`Finset.mem_union`, `Finset.mem_biUnion`, `List.mem_append`, `List.mem_flatMap`),
and the window condition reads only `C` and the transition, so it is a new label of `R` or of
`reqs i` over `O`: apply `h.1` or `(hreqs i).1`. (2) A requirement of the join not in `O` is one of `R`
or of some `reqs i`: `h.2.1` or `(hreqs i).2.1`. (3) `PacketRequest.NewItemDomain C O _ U`: as in (1),
then `h.2.2` or `(hreqs i).2.2`.
source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,245–313.
constants: none. -/
/-- A room that fits a request and finitely many prepared requests fits their join.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,245–313. -/
theorem ordinaryRoomFits_joinPreparedRequests {C : PacketCore Tag F n b}
    {O R : PacketRequest m n k b} {reqs : Fin s → PacketRequest m n k b}
    (h : OrdinaryRoomFits C O R) (hreqs : ∀ i, OrdinaryRoomFits C O (reqs i)) :
    OrdinaryRoomFits C O (joinPreparedRequests R reqs) := by
  unfold OrdinaryRoomFits at h hreqs ⊢
  obtain ⟨hL, hD, hI⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    rcases newLabel_joinPreparedRequests hnew with hR | ⟨i, hi⟩
    · exact hL sign α hα hR
    · exact (hreqs i).1 sign α hα hi
  · intro U hU hnotU
    rcases mem_joinPreparedRequests_requirements.1 hU with hR | ⟨i, hi⟩
    · exact hD U hR hnotU
    · exact (hreqs i).2.1 U hi hnotU
  · intro U hU
    rcases newItemDomain_joinPreparedRequests hU with hR | ⟨i, hi⟩
    · exact hI U hR
    · exact (hreqs i).2.2 U hi

end Hilbert16.PacketCalculus
