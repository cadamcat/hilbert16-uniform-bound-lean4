import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularDatumLaw
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.AskedAllBands
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RawAngular
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
/-! # Angular responses on the selected datum's admission -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Admission is evaluated at the actual working request of the selected
datum plan. Source: `04-calculus.tex:34–77,768–817`. -/
abbrev AngularAdmission (C : PacketCore Tag F n b) :=
  ∀ (D : PacketData C) (prepared : PacketRequest m n k b) {ι : Type},
    ControlledPacketTests F b ((D.plan prepared).working.familyAdmission
      (D.familyReserve prepared) (D.familyReserve_nonnegative prepared)) ι → Prop

/-- An angular answer reads the marked tests at the selected working
request. Its leads, derivative demands and cut precede the family.
Source: `03-separation.tex:91–101,132–141`; `04-calculus.tex:40–77,197–205,494–605,768–817`. -/
def AngularAnswerAdmitted (admission : AngularAdmission C) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (request demand prepared : PacketRequest m n k b) (cut : CleanupTruncations C request) : Prop :=
  let W := (D.plan prepared).working
  let reference := W.familyAdmission (D.familyReserve prepared) (D.familyReserve_nonnegative prepared)
  let fit := W.refines_familyAdmission (D.familyReserve_nonnegative prepared)
  request.RefinesExceptAngles demand ∧ continuation.ready demand prepared ∧ request.Refines W ∧
  (∀ sign, closure W.ordinary.larger ⊆ (C.coefficient sign 0).domain) ∧
  EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure W.ordinary.larger) ∧
  CleanupTermsFit cut W ∧
  (∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ W.labels) ∧
  (∀ sign (j : Fin m) (h : j.val + 1 < m),
    ({sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩,
      backgroundNode := none, owner := j, region := .fringe} : PacketDomainUse m) ∈ W.domainUses) ∧
  ∀ controls : FamilyControls m, ∃ leads : AngularLeads n k,
    ∀ (ι : Type) (earlier : ControlledPacketTests F b reference ι),
      let tests := earlier.weaken fit rfl
      ∀ flag : ∀ a, PacketFlagEvaluation C (tests.test a),
      tests.Covers (D.plan prepared).comparisons → earlier.WithinControls controls →
      admission D prepared earlier → (∀ a, (flag a).lift = mark (tests.test a).path.freeLog) →
      FamilyCapControl tests.test → continuation.rooms.familyRoom prepared ι tests →
      OrdinaryTaylorControl earlier reference.taylorOrder →
      (∀ e ∈ tests.threshold.comparisons, RateGapExpression e.1) →
      ∃ response : FlagPacketResponse tests flag, response.KeepsJoins ∧
        (∃ side : ℝ, W.minimumSideWeight ≤ side ∧ ∀ a, (response.family.test a).geometry.sideWeight = side) ∧
        Nonempty (OrdinaryTaylorControl response.family W.taylorOrder) ∧
        (∀ a, (response.family.test a).ordinary = (tests.test a).ordinary) ∧
        (∀ a, (tests.test a).workingAnchor ≤ (response.family.test a).workingAnchor) ∧
        PlannedCuts (D.plan prepared) response ∧ ResponseSourceLosses response ∧
        TargetAngularPacketBoundsFrom request leads response ∧ TargetCleanedTransitionsFrom cut leads response

variable {admission : AngularAdmission C} {D : PacketData C} {continuation : RoomComplexPathSupply C D}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} {request demand prepared : PacketRequest m n k b}
  {cut : CleanupTruncations C request}

/-- The selected answer reads an admission that carries its earlier
reference family. -/
theorem AngularAnswerAdmitted.of_legacy
    (carries : ∀ {ι : Type} (earlier : ControlledPacketTests F b ((D.plan prepared).working.familyAdmission
        (D.familyReserve prepared) (D.familyReserve_nonnegative prepared)) ι),
      admission D prepared earlier → D.carrier.Carries earlier)
    (answer : TargetAngularAnswerAll C D continuation mark request demand prepared cut) :
    AngularAnswerAdmitted admission D continuation mark request demand prepared cut := by
  obtain ⟨into, ready, refines, domains, value, fits, labels, fringe, reads⟩ := answer
  refine ⟨into, ready, refines, domains, value, fits, labels, fringe, fun controls => ?_⟩
  obtain ⟨leads, response⟩ := reads controls
  exact ⟨leads, fun ι earlier flag covered within admitted marks caps room taylor gaps =>
    response ι earlier flag covered within (carries earlier admitted) marks caps room taylor gaps⟩

/-- A positive selection has one datum and marked reader through the
bounded requests of its angular estimates.
Source: `04-calculus.tex:34–77,197–205,494–605,1068–1105`. -/
def AngularDatumAdmitted (admission : AngularAdmission C) : Prop :=
  ∃ (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag),
    JointGrowth.DatumReceipts D ∧
    ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request → ∀ T : ℕ,
      ∃ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
        ∀ asked : PacketRequest m n k b, KeepsLabels request asked → asked.OrdersBelow T →
          (∀ j ∈ asked.retainedJoins, asked.maximumJoinEpsilon j ≤ ceiling j) → GapTransitionsAtJoins asked →
          ∃ (demand prepared : PacketRequest m n k b) (cut : CleanupTruncations C asked),
            (D.plan prepared).working.WorkingBelow asked bound ∧
              AngularAnswerAdmitted admission D continuation mark asked demand prepared cut

/-- The original angular selection supplies the admitted datum on the
same working requests, with its original ceilings and cleanup cuts. -/
theorem AngularDatumAdmitted.of_legacy
    (carries : ∀ (D : PacketData C) prepared {ι : Type}
      (earlier : ControlledPacketTests F b ((D.plan prepared).working.familyAdmission
        (D.familyReserve prepared) (D.familyReserve_nonnegative prepared)) ι),
      admission D prepared earlier → D.carrier.Carries earlier)
    (old : AngularDatumLaw C) : AngularDatumAdmitted admission := by
  obtain ⟨D, continuation, mark, starts, rebases, growth, full, estimates⟩ := old
  refine ⟨D, continuation, mark, ⟨⟨continuation⟩, starts, rebases, growth, full⟩, fun request germ T => ?_⟩
  obtain ⟨bound, ceiling, positive, selection⟩ := estimates request germ T
  refine ⟨bound, ceiling, positive, fun asked keeps below capped gaps => ?_⟩
  obtain ⟨demand, prepared, cut, working, answer⟩ := selection asked keeps below capped gaps
  exact ⟨demand, prepared, cut, working, AngularAnswerAdmitted.of_legacy (carries D prepared) answer⟩

/-- The positive slots of each actual raw stack carry the selected
admitted angular reader. Source: `04-calculus.tex:197–205,494–605,1068–1105`. -/
def RawAngularAdmitted {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
    (source : RootCertificate P A)
    (admission : ∀ {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
      (C : PacketCore Tag G N c), AngularAdmission C) : Prop :=
  ∀ {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
    {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core},
    RawStack source Y B → ∀ e, (Y e).Positive → AngularDatumAdmitted (admission (Y e).core)

theorem RawAngularAdmitted.of_legacy {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
    {source : RootCertificate P A}
    {admission : ∀ {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
      (C : PacketCore Tag G N c), AngularAdmission C}
    (carries : ∀ {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
      {C : PacketCore Tag G N c} (D : PacketData C) prepared {ι : Type}
      (earlier : ControlledPacketTests G c ((D.plan prepared).working.familyAdmission
        (D.familyReserve prepared) (D.familyReserve_nonnegative prepared)) ι),
      admission C D prepared earlier → D.carrier.Carries earlier)
    (old : StackCases.RawAngular source) : RawAngularAdmitted source admission :=
  fun stack e positive => AngularDatumAdmitted.of_legacy carries (old stack e positive)

#print axioms AngularAnswerAdmitted.of_legacy
#print axioms AngularDatumAdmitted.of_legacy
#print axioms RawAngularAdmitted.of_legacy

end Hilbert16.CleanRoom.Route
