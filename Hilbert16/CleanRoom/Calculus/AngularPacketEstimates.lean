import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedZeroPrefixFamily
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.History
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Positive angular estimates at the original rate-ready targets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def OriginalRateReady {R : PacketRequest m n k b} {ι : Type}
    (tests : ControlledPacketTests F b R ι) (far : RateThreshold m) (i : ι) (z : ℂ) : Prop :=
  (tests.test i).workingAnchor ≤ z.re ∧ tests.threshold.Ready (tests.test i).path z.re ∧
    far.Ready (tests.test i).path z.re

/-- The selected response estimates its raw jets at the original
rate-ready targets in the prescribed angular rooms. The original
anchor, numerical rate tests and actual angular membership govern
coverage, including both sides of each owned transition.
Source: `04-calculus.tex:46–77,540–605`. -/
def ReadyAngularPacketBounds {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {tests : ControlledPacketTests F b R ι}
    {flags : ∀ i, PacketFlagEvaluation C (tests.test i)} (O : FlagPacketResponse tests flags) : Prop :=
  let limit := (C.coefficient true 0).value
  ∃ (M p : ℝ) (far : RateThreshold m), 0 < M ∧ 0 < p ∧
    (∀ e ∈ far.comparisons, ∃ d ∈ tests.threshold.comparisons, e.1 = d.1) ∧
    (∀ i sign (j : Fin m) z, z ∈ usablePacketBand (tests.test i) sign j →
      OriginalRateReady tests far i z → z ∈ (O.evaluation i).domain sign ⟨j.castSucc, 0⟩) ∧
    (∀ i sign (j : Fin m) z, z ∈ ((tests.test i).geometry.room sign j).fringe →
      OriginalRateReady tests far i z →
      ∀ h : j.val + 1 < m, z ∈ (O.evaluation i).domain sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩) ∧
    (∀ word ∈ R.derivatives, OrdinaryDerivativeWord word →
      ∀ i sign (j : Fin m) z, z ∈ usablePacketBand (tests.test i) sign j →
      OriginalRateReady tests far i z → ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ M) ∧
    (∀ word ∈ R.derivatives, OrdinaryDerivativeWord word → ∀ η : ℝ, 0 < η →
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ d ∈ tests.threshold.comparisons, e.1 = d.1) ∧
        ∀ i sign (j : Fin m) z, z ∈ usablePacketBand (tests.test i) sign j →
          OriginalRateReady tests far i z → H.Ready (tests.test i).path z.re →
          ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
            complexIndependentJet word (ordinaryCoefficientExtension limit) ((tests.test i).input z)‖ ≤ η) ∧
    (∀ word ∈ R.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) word l →
      ∀ weight η : ℝ, 0 < η →
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ d ∈ tests.threshold.comparisons, e.1 = d.1) ∧
        ∀ i sign (j : Fin m), j ≤ F.freeNode l → ∀ z, z ∈ usablePacketBand (tests.test i) sign j →
          OriginalRateReady tests far i z → H.Ready (tests.test i).path z.re →
          Real.exp (weight * (tests.test i).path.referenceLog (F.freeNode l) z.re) *
            ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ η) ∧
    ∀ word ∈ R.derivatives, ∀ i sign (j : Fin m) z,
      z ∈ ((tests.test i).geometry.room sign j).fringe →
      OriginalRateReady tests far i z →
      ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
        nextZeroPrefixJet (O.evaluation i) limit sign j word z‖ ≤ M * Real.exp
          (-p * (((tests.test i).geometry.determination sign j).scale j z).re)

/-- The actual old scalar on one admitted controlled continuation has
common bounds on ordinary jets and their convergence to its zero
coefficient, weighted decay after a free derivative, and adjacent
zero-prefix differences. The finite preparation precedes the family.
Source: `04-calculus.tex:197–205,540–605,839–869,889–906`. -/
def AngularPacketEstimates (C : PacketCore Tag F n b) (law : ComplexDatumLaw C) : Prop :=
  ∀ request : PacketRequest m n k b,
    let datum := law.choose
    let continuation := law.choose_spec.1.some
    ∃ (demand prepared : PacketRequest m n k b), request.Refines demand ∧
      continuation.ready demand prepared ∧
      IsCompact (closure (datum.plan prepared).working.ordinary.larger) ∧
      (∀ sign, closure (datum.plan prepared).working.ordinary.larger ⊆ (C.coefficient sign 0).domain) ∧
      (∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈
        (datum.plan prepared).working.labels) ∧
      (∀ sign (j : Fin m), (⟨sign, j, 0, 1⟩ : TransitionRequest m) ∈
        (datum.plan prepared).working.transitions) ∧
      (∀ sign (j : Fin m) (h : j.val + 1 < m),
        ({sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩,
          backgroundNode := none, owner := j, region := .fringe} : PacketDomainUse m) ∈
          (datum.plan prepared).working.domainUses) ∧
      ∀ (ι : Type) (tests : ControlledPacketTests F b (datum.plan prepared).working ι)
        (flag : ∀ a, PacketFlagEvaluation C (tests.test a)),
        tests.Covers (datum.plan prepared).comparisons →
        tests.InAngularRooms →
        continuation.rooms.familyRoom prepared ι tests →
        OrdinaryTaylorControl tests (datum.plan prepared).working.taylorOrder →
        ∃ response : FlagPacketResponse tests flag,
          continuation.evaluations.accepts prepared ι response.family response.evaluation ∧
          continuation.rooms.familyRoom prepared ι response.family ∧
          (∃ side : ℝ, (datum.plan prepared).working.minimumSideWeight ≤ side ∧
            ∀ a, (response.family.test a).geometry.sideWeight = side) ∧
          Nonempty (OrdinaryTaylorControl response.family (datum.plan prepared).working.taylorOrder) ∧
          (∀ a, (response.family.test a).ordinary = (tests.test a).ordinary) ∧
          (∀ a, (tests.test a).workingAnchor ≤ (response.family.test a).workingAnchor) ∧
          PlannedCuts (datum.plan prepared) response ∧
          Nonempty (CleanedZeroPrefixFamily (datum.plan prepared) response.family response.evaluation) ∧
          ReadyAngularPacketBounds response

#print axioms ReadyAngularPacketBounds
#print axioms AngularPacketEstimates

end Hilbert16.CleanRoom
