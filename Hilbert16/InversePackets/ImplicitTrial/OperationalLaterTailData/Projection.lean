import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.RequestBoundsRestriction
import Hilbert16.InversePackets.ImplicitTrial.BackgroundTailData.Transport
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailAtlas
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Requests
import Hilbert16.OwningSymbols.Tails
/-! # Evaluation of the same tail on the later atlas -/

noncomputable section

namespace Hilbert16.InversePackets.OperationalLaterTailData

open Hilbert16.Blueprint Hilbert16.OwningSymbols Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p 0 g}
  {Q O S : PacketRequest m n k b} {Tst : PacketTest F n b O} {E : PacketEvaluation C Tst}

/-- The guarded demand contains the packet labels belonging to this tail.
Source: 04-calculus.tex:95–109,356–402. -/
def KeepsLabels (p : Fin m) (Q S : PacketRequest m n k b) : Prop :=
  ∀ sign (j : Fin m) (α : Space j.val), IsLaterTailLabel p.castSucc ⟨j.castSucc, α⟩ →
    (sign, ⟨j.castSucc, α⟩) ∈ Q.labels → (sign, ⟨j.castSucc, α⟩) ∈ S.labels

/-- An owned use of the later tail stays on the specified band or fringe.
Source: 03-separation.tex:132–147 and 04-calculus.tex:95–109,141–158. -/
def KeepsUses (p : Fin m) (Q S : PacketRequest m n k b) : Prop :=
  ∀ u ∈ Q.domainUses, u.backgroundNode = none → u.Owned → IsLaterTailLabel p.castSucc u.label →
    u ∈ S.domainUses

/-- A later-band occurrence may have been requested only on a fringe.
Source: 03-separation.tex:132–147 and 04-calculus.tex:95–109,356–402. -/
theorem laterLabel (hl : KeepsLabels p Q S) (hu : KeepsUses p Q S)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (ht : IsLaterTailLabel p.castSucc ⟨j.castSucc, α⟩)
    (ha : Q.RequestedMainLabel sign ⟨j.castSucc, α⟩) :
    S.RequestedMainLabel sign ⟨j.castSucc, α⟩ := by
  rcases ha with ha | ⟨v, hv, hn, hs, he, ho⟩
  · exact Or.inl (hl sign j α ht ha)
  · exact Or.inr ⟨v, hu v hv hn ho (by rw [he]; exact ht), hn, hs, he, ho⟩

/-- The original test gives the same region at each preserved occurrence.
Source: 03-separation.tex:115–147 and 04-calculus.tex:95–109,356–402. -/
theorem laterDemand (hl : KeepsLabels p Q S) (hu : KeepsUses p Q S)
    {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (ht : IsLaterTailLabel p.castSucc α) (ha : Tst.MainDemandAt Q sign α z) :
    Tst.MainDemandAt S sign α z := by
  rcases ha with ⟨j, a, rfl, ha, hz⟩ | ⟨v, hv, hn, hs, he, ho, hz⟩
  · exact Or.inl ⟨j, a, rfl, hl sign j a ht ha, hz⟩
  · exact Or.inr ⟨v, hu v hv hn ho (by rw [he]; exact ht), hn, hs, he, ho, hz⟩

/-- The selected tail begins at or before the requested cut.
Source: 03-separation.tex:91–147,1380–1392 and 04-calculus.tex:46–77,95–109. -/
theorem laterOwner (h : Q.Refines O) (room : Tst.TailRoom S)
    (hb : Q.backstep ≤ S.backstep) (sign : Bool) (j : Fin m) (r : PacketRegion) :
    (Tst.weaken h).ownerRegion sign j r ⊆ (Tst.onTail S room).ownerRegion sign j r := by
  have cut := sub_le_sub_left (RequestBoundsRestriction.refines_backstep h) Tst.workingAnchor
  have smaller : Tst.TailRoom Q :=
    ⟨Tst.backstep_room.trans cut, Tst.path_backstep.trans cut, Tst.commonStart_le_weakenCut h⟩
  exact Tst.ownerRegion_onTail_mono (h := room) (h' := smaller) hb sign j r

/-- Use the same domains and lifts on the subinterval paid by the tail.
Source: 03-separation.tex:91–147,1380–1392 and 04-calculus.tex:46–77,95–109. -/
def laterEvaluation (h : Q.Refines O) (L : TailEvalOn S T.atlas E)
    (hb : Q.backstep ≤ S.backstep) (hl : KeepsLabels p Q S) (hu : KeepsUses p Q S) :
    LaterTailEvaluation (operationalLaterTailAtlas T) (E.weaken h) where
  domain := L.domain
  domain_open := L.domain_open
  raw := L.raw
  lift := fun sign j α _ => L.lift sign j α
  coverageThreshold := L.coverageThreshold
  coverage_ready := L.coverage_ready
  requested := fun sign j α ht ha _ hz => L.requested sign j α (hl sign j α ht ha)
    ⟨laterOwner h L.room hb _ _ _ hz.1,
      (sub_le_sub_left hb Tst.workingAnchor).trans hz.2.1, hz.2.2⟩
  domain_uses := fun u ha hn later hv _ hz => L.domain_uses u (hu u ha hn hv later) hn hv
    ⟨laterOwner h L.room hb _ _ _ hz.1,
      (sub_le_sub_left hb Tst.workingAnchor).trans hz.2.1, hz.2.2⟩

/-- A defect with support on the exposed cutoff retains its cost and value.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
def sourceWeaken {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (h : Q.Refines O) (hback : Q.backstep = O.backstep) {E' : PacketEvaluation C Tst} (s : PacketSource E' sign j H)
    (hs : Function.support s.value ⊆ s.mechanism.region E sign) : PacketSource (E.weaken h) sign j H where
  mechanism := s.mechanism
  value := s.value
  support := by
    have same : s.mechanism.region (E.weaken h) sign = s.mechanism.region E sign := by
      cases s.mechanism with
      | cutoff => rfl
      | join i _ => exact congrArg BandRoom.collar (Tst.weaken_room_of_backstep h hback sign i)
    rw [same]
    exact hs
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := fun z hz => s.cost_comparison z (Tst.weaken_domain_subset h hz)
  cost_positive := fun z hz => s.cost_positive z (Tst.weaken_domain_subset h hz)
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := fun z hz => s.estimate z (Tst.weaken_domain_subset h hz)

theorem backgroundRequested_mono {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m}
    (h : Q.Refines O) (ha : RequestedBackgroundLabel Q sign j α l) :
    RequestedBackgroundLabel O sign j α l := by
  obtain ⟨u, hu, hs, hn, hl⟩ := ha
  exact ⟨u, h.2.2.2.1 u hu, hs, hn, hl⟩

theorem safeWeaken {H : RateThreshold m} {K u : ℝ} (h : Q.Refines O)
    (hc : Q.collarWindowConstant = O.collarWindowConstant)
    (s : SafeColumn E H K u) : SafeColumn (E.weaken h) H K u := by
  have move := Tst.ownerRegion_weaken_subset h
  have time := sub_le_sub_left (RequestBoundsRestriction.refines_backstep h) Tst.workingAnchor
  exact {
    growth := fun sign j α word hw z hz hre hr used =>
      s.growth sign j α word (h.2.2.1 hw) z (move sign j .band hz) hre
        ⟨time.trans hr.1, hr.2⟩ (RequestBoundsRestriction.mainDemandAt_refines h move used)
    entering := fun sign j hj α hex word hw z col hz hr used win =>
      s.entering sign j hj α hex word (h.2.2.1 hw) z (Tst.weaken_collar_subset h col)
        (Tst.weaken_domain_subset h hz) ⟨time.trans hr.1, hr.2⟩
        (RequestBoundsRestriction.mainDemandAt_refines h move used) (by rwa [hc] at win)
    background_growth := fun sign j α l ha word hw z hz hre hr used =>
      s.background_growth sign j α l (backgroundRequested_mono h ha) word (h.2.2.1 hw) z
        (move sign j .band hz) hre ⟨time.trans hr.1, hr.2⟩
        (RequestBoundsRestriction.backgroundDemandAt_refines h move used)
    background_entering := fun sign j hj α l ha hex word hw z col hz hr used win =>
      s.background_entering sign j hj α l (backgroundRequested_mono h ha) hex word (h.2.2.1 hw)
        z (Tst.weaken_collar_subset h col) (Tst.weaken_domain_subset h hz)
        ⟨time.trans hr.1, hr.2⟩ (RequestBoundsRestriction.backgroundDemandAt_refines h move used)
        (by rwa [hc] at win) }

/-- Restrict the sum to its requested occurrences on the covered interval.
Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:356–402,407–429. -/
def laterSources (h : Q.Refines O) (hback : Q.backstep = O.backstep) {L : TailEvalOn S T.atlas E}
    (hb : Q.backstep ≤ S.backstep) (hl : KeepsLabels p Q S)
    (hu : KeepsUses p Q S)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m} (ht : IsLaterTailLabel p.castSucc ⟨j.castSucc, α⟩)
    (s : TailSourcesOn L sign j α word direction H)
    (hs : ∀ q, Function.support (s.source q).value ⊆ (s.source q).mechanism.region E sign) :
    LaterTailSources (laterEvaluation h L hb hl hu) sign j α word direction H := by
  have sub : (Tst.weaken h).mainRegion Q H sign j α ⊆
      (Tst.onTail S L.room).mainRegion S H sign j α := by
    intro z hz
    have move := laterOwner h L.room hb
    exact ⟨⟨move sign j .band hz.1.1, (sub_le_sub_left hb Tst.workingAnchor).trans hz.1.2.1,
      hz.1.2.2⟩, laterDemand (Tst := Tst.onTail S L.room) hl hu ht
        (PacketTest.mainDemandAt_mono move hz.2)⟩
  exact {
    count := s.count
    source := fun q => sourceWeaken (E := E) h hback (s.source q) (hs q)
    domain := sub.trans s.domain
    exact_sum := fun z hz => s.exact_sum z (sub hz) }

end Hilbert16.InversePackets.OperationalLaterTailData
