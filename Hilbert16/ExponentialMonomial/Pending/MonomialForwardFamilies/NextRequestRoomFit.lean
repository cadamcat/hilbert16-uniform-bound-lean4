import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.Retest.FormalArray
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A label, use or transition that `Q.withRoom O` lacks in the join of `Q` with a
source request already lies in that source. An item of `Q` is an item of
`Q.withRoom O`, so it cannot be the fresh witness.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–39,101–109. -/
private theorem newLabel_of_joinedSource
    {C : PacketCore Tag F n b} {Q src next : PacketRequest m n k b}
    {O : OrdinaryRoom n b}
    (hlabels : next.labels = Q.labels ∪ src.labels)
    (huses : next.domainUses = Q.domainUses ++ src.domainUses)
    (htrans : next.transitions = Q.transitions ++ src.transitions)
    {sign : Bool} {α : PacketLabel m}
    (h : PacketRequest.NewLabel C (Q.withRoom O) next sign α) :
    PacketRequest.NewLabel C (Q.withRoom O) src sign α := by
  unfold PacketRequest.NewLabel at h ⊢
  have hQlab : (Q.withRoom O).labels = Q.labels := rfl
  have hQuse : (Q.withRoom O).domainUses = Q.domainUses := rfl
  have hQtr : (Q.withRoom O).transitions = Q.transitions := rfl
  rw [hlabels, huses, htrans] at h
  rcases h with ⟨hmem, hfresh⟩ | ⟨u, hu, hfresh, hsign, hlabel⟩ | ⟨t, ht, hfresh, hw⟩
  · rcases Finset.mem_union.mp hmem with hQ | hsrc
    · exact absurd hQ (by rwa [hQlab] at hfresh)
    · exact Or.inl ⟨hsrc, hfresh⟩
  · rcases List.mem_append.mp hu with hQ | hsrc
    · exact absurd hQ (by rwa [hQuse] at hfresh)
    · exact Or.inr (Or.inl ⟨u, hsrc, hfresh, hsign, hlabel⟩)
  · rcases List.mem_append.mp ht with hQ | hsrc
    · exact absurd hQ (by rwa [hQtr] at hfresh)
    · exact Or.inr (Or.inr ⟨t, hsrc, hfresh, hw⟩)

/-- A domain requirement that `Q` lacks in the joined requirement list lies in
the source arm.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–39,101–109. -/
private theorem requirement_of_joinedSource
    {Q src next : PacketRequest m n k b} {O : OrdinaryRoom n b}
    (hreqs : next.ordinaryDomainRequirements =
      Q.ordinaryDomainRequirements ++ src.ordinaryDomainRequirements)
    {U : Set (ComplexSpace n)}
    (hU : U ∈ next.ordinaryDomainRequirements)
    (hfresh : U ∉ (Q.withRoom O).ordinaryDomainRequirements) :
    U ∈ src.ordinaryDomainRequirements := by
  have hQreq : (Q.withRoom O).ordinaryDomainRequirements = Q.ordinaryDomainRequirements := rfl
  rw [hreqs] at hU
  rcases List.mem_append.mp hU with hQ | hsrc
  · exact absurd hQ (by rwa [hQreq] at hfresh)
  · exact hsrc

/-- A domain of an item that `Q.withRoom O` lacks in the join of `Q` with a source
request is a new item domain of that source. An item of `Q` is an item of
`Q.withRoom O`.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–39,101–109. -/
private theorem newItem_of_joinedSource
    {C : PacketCore Tag F n b} {Q src next : PacketRequest m n k b}
    {O : OrdinaryRoom n b}
    (hlabels : next.labels = Q.labels ∪ src.labels)
    (huses : next.domainUses = Q.domainUses ++ src.domainUses)
    (htrans : next.transitions = Q.transitions ++ src.transitions)
    {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewItemDomain C (Q.withRoom O) next U) :
    PacketRequest.NewItemDomain C (Q.withRoom O) src U := by
  unfold PacketRequest.NewItemDomain at h ⊢
  have hQlab : (Q.withRoom O).labels = Q.labels := rfl
  have hQuse : (Q.withRoom O).domainUses = Q.domainUses := rfl
  have hQtr : (Q.withRoom O).transitions = Q.transitions := rfl
  rw [hlabels, huses, htrans] at h
  rcases h with ⟨t, ht, hfresh, hU⟩ | ⟨x, hx, hfresh, hU⟩ | ⟨u, hu, hfresh, hU⟩
  · rcases List.mem_append.mp ht with hQ | hsrc
    · exact absurd hQ (by rwa [hQtr] at hfresh)
    · exact Or.inl ⟨t, hsrc, hfresh, hU⟩
  · rcases Finset.mem_union.mp hx with hQ | hsrc
    · exact absurd hQ (by rwa [hQlab] at hfresh)
    · exact Or.inr (Or.inl ⟨x, hsrc, hfresh, hU⟩)
  · rcases List.mem_append.mp hu with hQ | hsrc
    · exact absurd hQ (by rwa [hQuse] at hfresh)
    · exact Or.inr (Or.inr ⟨u, hsrc, hfresh, hU⟩)

/-- Joining the earlier base items into a later source request adds no new room guard.
Proof sketch: expand `displayedNextRequest`, `displayedNextBaseRequest`,
`raiseSideWeight`, `withRoom`, and the three room-fit clauses. A fresh label,
use or transition in the joined lists must be in the source arm; the earlier
arm contradicts freshness. The same split applies to domain requirements.
Pass each surviving new-label or new-item witness to `hfit` unchanged.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–39,101–109. -/
theorem displayedNextRequest_roomFit
    (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (Q R' : PacketRequest m n k b) (O : OrdinaryRoom n b)
    (hfit : OrdinaryRoomFits C (Q.withRoom O)
      (displayedSourceRequest F C γ scaleCoeff scaleRep R')) :
    OrdinaryRoomFits C (Q.withRoom O)
      (displayedNextRequest C D γ scaleCoeff scaleRep Q R') := by
  unfold OrdinaryRoomFits at hfit ⊢
  obtain ⟨hlab, hreq, hitems⟩ := hfit
  set src := displayedSourceRequest F C γ scaleCoeff scaleRep R'
  set next := displayedNextRequest C D γ scaleCoeff scaleRep Q R'
  have hlabels : next.labels = Q.labels ∪ src.labels := rfl
  have huses : next.domainUses = Q.domainUses ++ src.domainUses := rfl
  have htrans : next.transitions = Q.transitions ++ src.transitions := rfl
  have hreqs : next.ordinaryDomainRequirements =
      Q.ordinaryDomainRequirements ++ src.ordinaryDomainRequirements := rfl
  refine ⟨fun sign α hα hnew =>
      hlab sign α hα (newLabel_of_joinedSource hlabels huses htrans hnew),
    fun U hU hfresh =>
      hreq U (requirement_of_joinedSource hreqs hU hfresh) hfresh,
    fun U hnew =>
      hitems U (newItem_of_joinedSource hlabels huses htrans hnew)⟩

end Hilbert16.ExponentialMonomial
