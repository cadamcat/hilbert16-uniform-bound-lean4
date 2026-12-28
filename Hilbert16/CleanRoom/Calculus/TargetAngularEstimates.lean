import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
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
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OriginalAngularTransitions
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-!
# Angular positive estimates at the forward targets of the original family

The cleaned realizations of a positive expression are bounded in every fixed
ordinary derivative and converge to the corresponding derivatives of the
exponent-zero germ throughout the usable bands; a mixed derivative with earliest
differentiated free index `l` decays against `e^{C f_l}` for every fixed `C`;
adjacent cleaned realizations differ by `O(e^{-c Re Z_{j,j}})`; the cleaned
transitions hold with the requested derivatives. All of this is uniform on the
controlled families of one finite request: common constants and common far
thresholds in the request's rate and gap inequalities, at every point of each
member's full forward domain beginning at the prescribed backstep.
Source: `04-calculus.tex:46–77,197–205,494–605`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected response estimates the actual zero-prefix raws at every forward
target of its prepared regions: their presence on the own band and on the preceding
fringe, the bound on ordinary jets, the convergence of ordinary jets to the
exponent-zero germ, the weighted decay after a free derivative and the adjacent
zero-prefix gap. One constant and one exponent serve the family; every accuracy
and every weight has its own common far threshold. The response carries all its
uniform packet bounds at those targets.
Source: `04-calculus.tex:46–77,197–205,540–605`. -/
def TargetAngularPacketBounds {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {tests : ControlledPacketTests F b R ι}
    {flags : ∀ i, PacketFlagEvaluation C (tests.test i)} (O : FlagPacketResponse tests flags) : Prop :=
  let limit := (C.coefficient true 0).value
  ∃ (M p : ℝ) (far : RateThreshold m), 0 < M ∧ 0 < p ∧ CommonFar tests far ∧
    ResponseAtTargets O far ∧
    (∀ i sign (j : Fin m) z, z ∈ usablePacketBand (O.family.test i) sign j →
      ForwardTarget tests far i z → z ∈ (O.evaluation i).domain sign ⟨j.castSucc, 0⟩) ∧
    (∀ i sign (j : Fin m) z, z ∈ ((O.family.test i).geometry.room sign j).fringe →
      ForwardTarget tests far i z →
      ∀ h : j.val + 1 < m, z ∈ (O.evaluation i).domain sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩) ∧
    (∀ word ∈ R.derivatives, OrdinaryDerivativeWord word →
      ∀ i sign (j : Fin m) z, z ∈ usablePacketBand (O.family.test i) sign j →
      ForwardTarget tests far i z → ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ M) ∧
    (∀ word ∈ R.derivatives, OrdinaryDerivativeWord word → ∀ η : ℝ, 0 < η →
      ∃ H : RateThreshold m, CommonFar tests H ∧
        ∀ i sign (j : Fin m) z, z ∈ usablePacketBand (O.family.test i) sign j →
          ForwardTarget tests far i z → H.Ready (tests.test i).path z.re →
          ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
            complexIndependentJet word (ordinaryCoefficientExtension limit) ((O.family.test i).input z)‖ ≤ η) ∧
    (∀ word ∈ R.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) word l →
      ∀ weight η : ℝ, 0 < η →
      ∃ H : RateThreshold m, CommonFar tests H ∧
        ∀ i sign (j : Fin m), j ≤ F.freeNode l → ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
          ForwardTarget tests far i z → H.Ready (tests.test i).path z.re →
          Real.exp (weight * (O.family.test i).path.referenceLog (F.freeNode l) z.re) *
            ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ η) ∧
    ∀ word ∈ R.derivatives, ∀ i sign (j : Fin m) z,
      z ∈ ((O.family.test i).geometry.room sign j).fringe →
      ForwardTarget tests far i z →
      ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
        nextZeroPrefixJet (O.evaluation i) limit sign j word z‖ ≤ M * Real.exp
          (-p * (((O.family.test i).geometry.determination sign j).scale j z).re)

/-- The cuts for the requested zero-prefix transitions. The working angular preparation can
read additional terms beyond the requested precision.
Source: `03-separation.tex:132–147`; `04-calculus.tex:494–537`. -/
def CleanupTruncations (C : PacketCore Tag F n b) (request : PacketRequest m n k b) : Type :=
  ∀ t ∈ request.transitions, t.prefixValues = 0 →
    PrefixTruncation C.tree t.sign t.band t.prefixValues t.budget

/-- The working request pays for the children left in each chosen cleaned transition and
its terminal coefficient domains. Source: `04-calculus.tex:46–50,494–537`. -/
def CleanupTermsFit {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (cut : CleanupTruncations C R) (W : PacketRequest m n k b) : Prop :=
  ∀ t ht hzero a, a ∈ (cut t ht hzero).terms → 0 ≤ a →
    let label := PacketLabel.child t.band t.prefixValues a
    ({sign := t.sign, label := label, backgroundNode := none, owner := t.band,
      region := .fringe} : PacketDomainUse m) ∈ W.domainUses ∧
    ∀ terminal : label.1 = Fin.last m,
      closure W.ordinary.larger ⊆ (C.coefficient t.sign (label.terminalExponent terminal)).domain

/-- The selected evaluation reads its exact cleaned formula on the prepared fringe.
The original prepared backstep and numerical thresholds govern the forward window.
Source: `04-calculus.tex:46–77,101–109,494–537`. -/
def TargetCleanedTransitions {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
    (cut : CleanupTruncations C R) {ι : Type} {tests : ControlledPacketTests F b W ι}
    {flags : ∀ i, PacketFlagEvaluation C (tests.test i)} (O : FlagPacketResponse tests flags) : Prop :=
  ∃ (M : ℝ) (far : RateThreshold m), 0 < M ∧ CommonFar tests far ∧
    ResponseAtTargets O far ∧
    ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions) (hzero : t.prefixValues = 0) i,
      let region := {z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe |
        ForwardTarget tests far i z}
      ∃ V : FormulaEvaluation (O.evaluation i) (cleanedTransitionFormula C t (cut t ht hzero).terms) region,
        ∀ word ∈ W.derivatives, ∀ z ∈ region,
          ‖V.jet word z‖ ≤ M * Real.exp
            (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re)

/-- On one datum and continuation, choose the working angular and ordinary controls and
cleaned cuts before the family. One selected response gives the bounds and the differentiated
cleaned transitions on its usable forward regions.
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:46–77,197–205,494–605`. -/
def TargetAngularPacketEstimatesAt (C : PacketCore Tag F n b) (datum : PacketData C)
    (continuation : RoomComplexPathSupply C datum) : Prop :=
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∃ (demand prepared : PacketRequest m n k b) (cut : CleanupTruncations C request),
      let W := (datum.plan prepared).working
      request.Refines demand ∧ continuation.ready demand prepared ∧ WorkingRequest request W ∧
      (∀ sign, closure W.ordinary.larger ⊆ (C.coefficient sign 0).domain) ∧
      EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure W.ordinary.larger) ∧
      CleanupTermsFit cut W ∧
      (∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ W.labels) ∧
      (∀ sign (j : Fin m) (h : j.val + 1 < m),
        ({sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩,
          backgroundNode := none, owner := j, region := .fringe} : PacketDomainUse m) ∈ W.domainUses) ∧
      ∀ (ι : Type) (tests : ControlledPacketTests F b W ι)
        (flag : ∀ a, PacketFlagEvaluation C (tests.test a)),
        tests.Covers (datum.plan prepared).comparisons → tests.InAngularRooms →
        Blueprint.FamilyCapControl tests.test →
        continuation.rooms.familyRoom prepared ι tests → OrdinaryTaylorControl tests W.taylorOrder →
        ∃ response : FlagPacketResponse tests flag,
          continuation.evaluations.accepts prepared ι response.family response.evaluation ∧
          continuation.rooms.familyRoom prepared ι response.family ∧
          (∃ side : ℝ, W.minimumSideWeight ≤ side ∧
            ∀ a, (response.family.test a).geometry.sideWeight = side) ∧
          Nonempty (OrdinaryTaylorControl response.family W.taylorOrder) ∧
          (∀ a, (response.family.test a).ordinary = (tests.test a).ordinary) ∧
          (∀ a, (tests.test a).workingAnchor ≤ (response.family.test a).workingAnchor) ∧
          PlannedCuts (datum.plan prepared) response ∧
          ResponseSourceLosses response ∧
          TargetAngularPacketBounds response ∧ TargetCleanedTransitions cut response

/-- The estimates at the datum selected by a complex law. -/
def TargetAngularPacketEstimates (C : PacketCore Tag F n b) (law : ComplexDatumLaw C) : Prop :=
  TargetAngularPacketEstimatesAt C law.choose law.choose_spec.1.some

#print axioms TargetAngularPacketBounds
#print axioms TargetCleanedTransitions
#print axioms TargetAngularPacketEstimatesAt
#print axioms TargetAngularPacketEstimates

end Hilbert16.CleanRoom
