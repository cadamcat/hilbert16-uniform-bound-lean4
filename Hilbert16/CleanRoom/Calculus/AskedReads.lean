import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Retest.FormalArray
/-! # The reads of an asked answer on every family

An answer of the angular estimates which a request asks serves families whose thresholds read rates and gaps only. The
same tests with the rate and gap comparisons of their threshold form such a family, with the same rooms, controls and
paths, and its forward targets are those of the original family. So the reads hold on every family of the working
request. The working request refines the request with its angles: at a retained join they are equal, and elsewhere
they are at most those of the request.
Source: `03-separation.tex:91–112,132–141`; `04-calculus.tex:46–77,95–109,197–205,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}

/-- The forward targets of a family are forward targets of its rate family. -/
theorem ForwardTargetFrom.rateFamily {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {back : ℝ} {far : RateThreshold m} {i : ι} {z : ℂ} (h : ForwardTargetFrom A back far i z) :
    ForwardTargetFrom (RateFamily.rateFamily A) back far i z :=
  ⟨h.1, fun e he rate => h.2.1 e (rateGapThreshold_shape A he).2 rate, h.2.2⟩

/-- The working request of an asked answer refines the request, angles included. -/
theorem TargetAngularAnswerAsked.refines {D : PacketData K} {continuation : RoomComplexPathSupply K D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} {R demand prepared : PacketRequest m n k b} {cut : CleanupTruncations K R}
    (answer : TargetAngularAnswerAsked K D continuation mark R demand prepared cut) :
    R.Refines (D.plan prepared).working :=
  answer.2.2.1

/-- The rate family is within the controls of the family: it has the same tests, bounds and rooms, and the same rate and
gap comparisons. -/
theorem RateFamily.withinControls {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {c : FamilyControls m} (h : A.WithinControls c) : (RateFamily.rateFamily A).WithinControls c := by
  have rates (e : RateExpression m × ℝ) : e ∈ c.threshold.comparisons ↔
      e ∈ (RateFamily.rateFamily A).threshold.comparisons ∧ RateGapExpression e.1 := by
    refine (h.rates e).trans ⟨fun ⟨inA, rate⟩ => ⟨?_, rate⟩, fun ⟨inRate, rate⟩ => ⟨(rateGapThreshold_shape A inRate).2, rate⟩⟩
    classical
    exact List.mem_filter.mpr ⟨inA, decide_eq_true rate⟩
  exact ⟨h.common, h.polylog, h.buffer, h.start, h.anchor, h.side, h.rooms, rates, h.error, h.smallJets, h.cap, h.slow,
    h.explicit, h.floor, h.buffers, h.jets, h.drift, h.taylor⟩

/-- One answer of the angular estimates which a request asks reads the scalar at the clear points of every family of its
working request, at the bands after the retained joins of the request, at the forward targets which lie a lead beyond the
backstep of the working request. For every set of controls of the family the bound, the decay and the lead at each weight and
accuracy are fixed before the family.
Source: `03-separation.tex:91–101,132–141,263–265`; `04-calculus.tex:40–77,95–109,197–205,494–605`. -/
theorem bandReads_of_answerAsked_all {D : PacketData K} {continuation : RoomComplexPathSupply K D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} (full : FullForwardData D) (R : PacketRequest m n k b) {demand prepared : PacketRequest m n k b}
    {cut : CleanupTruncations K R} (answer : TargetAngularAnswerAsked K D continuation mark R demand prepared cut) :
    let W := (D.plan prepared).working
    let reference := W.familyAdmission (D.familyReserve prepared) (D.familyReserve_nonnegative prepared)
    let fit := W.refines_familyAdmission (D.familyReserve_nonnegative prepared)
    R.Refines W ∧
      (∀ j, W.maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j) ∧
      ∀ controls : FamilyControls m, ∃ (M p : ℝ) (lead : ℝ → ℝ → ℝ), 0 < M ∧ 0 < p ∧
        (∀ weight ε, 0 ≤ lead weight ε) ∧
      ∀ {ι : Type} (B : ControlledPacketTests F b reference ι),
      let A := B.weaken fit rfl
      ∀ seed : ∀ i, PacketFlagEvaluation K (A.test i), B.WithinControls controls →
        Nonempty (OrdinaryTaylorControl B reference.taylorOrder) → D.carrier.Carries B →
        (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
        ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
          ∀ i sign (j : Fin m), R.AfterJoins j → ∀ z, ClearPoint (A.test i) sign j z →
            (A.test i).workingAnchor - (W.backstep - lead weight ε) < z.re →
            ForwardTargetFrom A (W.backstep - lead weight ε) far i z →
            ∃ r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) ((seed i).lift sign j) ((A.test i).input z),
              BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
              (((A.test i).geometry.room sign j).good z.re < signedHeight sign z →
                BandSeam K R (M * Real.exp (-p * (((A.test i).geometry.determination sign j).scale j z).re))
                  (seed i).lift r) := by
  intro W reference fit
  obtain ⟨_, held, reads⟩ := bandReads_of_answerAsked full R answer
  refine ⟨answer.refines, held, fun hard => ?_⟩
  obtain ⟨M, p, lead, M0, p0, lead0, read⟩ := reads hard
  refine ⟨M, p, lead, M0, p0, lead0, ?_⟩
  intro ι B A seed hardB taylor carried marks weight ε hε
  let rateReference := RateFamily.rateFamily B
  have carriedRate : D.carrier.Carries rateReference :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  obtain ⟨far, common, at_far⟩ := read rateReference seed (RateFamily.withinControls hardB) taylor
    carriedRate marks (fun _ he => (rateGapThreshold_shape B he).1) weight ε hε
  exact ⟨far, common, fun i sign j _ z clear late target => at_far i sign j z clear late target.rateFamily⟩

#print axioms ForwardTargetFrom.rateFamily
#print axioms TargetAngularAnswerAsked.refines
#print axioms RateFamily.withinControls
#print axioms bandReads_of_answerAsked_all

end Hilbert16.CleanRoom
