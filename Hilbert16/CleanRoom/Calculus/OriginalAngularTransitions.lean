import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedZeroPrefixFamily
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BackstepAngularPacketEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The original ready fringes of the differentiated cleaned transitions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- At each original rate-ready point of the prescribed fringe, the
same selected evaluation reads the exact cleaned transition polynomial
for the already prepared truncation. One far threshold and constant
serve all members, transitions and requested independent derivatives.
Source: `04-calculus.tex:46–77,101–109,494–537`. -/
def BackstepCleanedTransitions {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) {ι : Type} {tests : ControlledPacketTests F b P.working ι}
    {flags : ∀ i, PacketFlagEvaluation C (tests.test i)} (O : FlagPacketResponse tests flags) : Prop :=
  ∃ (M : ℝ) (far : RateThreshold m), 0 < M ∧
    (∀ e ∈ far.comparisons, ∃ d ∈ tests.threshold.comparisons, e.1 = d.1) ∧
    ∀ (t : TransitionRequest m) (ht : t ∈ P.working.transitions), t.prefixValues = 0 → ∀ i,
      let region := {z ∈ ((tests.test i).geometry.room t.sign t.band).fringe |
        (tests.test i).workingAnchor - P.working.backstep ≤ z.re ∧
          tests.threshold.Ready (tests.test i).path z.re ∧ far.Ready (tests.test i).path z.re}
      ∃ V : FormulaEvaluation (O.evaluation i) (cleanedTransitionFormula C t (P.truncation t ht).terms) region,
        ∀ word ∈ P.working.derivatives, ∀ z ∈ region,
          ‖V.jet word z‖ ≤ M * Real.exp
            (-t.budget * (((tests.test i).geometry.determination t.sign t.band).scale t.band z).re)

/-- The same selected response supplies the differentiated cleaned
transitions and the angular positive bounds on the original ready
domains. The finite preparation precedes the family.
Source: `04-calculus.tex:197–205,540–605,839–869,889–906`. -/
def OriginalAngularPacketEstimates (C : PacketCore Tag F n b) (law : ComplexDatumLaw C) : Prop :=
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
          BackstepAngularPacketBounds response ∧ BackstepCleanedTransitions (datum.plan prepared) response

/-- Forget the additional original-fringe transition estimates while
retaining the identical selected response.
Source: `04-calculus.tex:46–77,540–605`. -/
theorem OriginalAngularPacketEstimates.positive_bounds (C : PacketCore Tag F n b)
    (law : ComplexDatumLaw C) (h : OriginalAngularPacketEstimates C law) : BackstepAngularPacketEstimates C law := by
  intro request
  obtain ⟨demand, prepared, refines, ready, compact, coefficients, labels, transitions, uses, families⟩ := h request
  refine ⟨demand, prepared, refines, ready, compact, coefficients, labels, transitions, uses, ?_⟩
  intro ι tests flag covers angular room taylor
  obtain ⟨O, admitted, validRoom, side, control, ordinary, anchor, cuts, cleaned, estimate, _⟩ :=
    families ι tests flag covers angular room taylor
  exact ⟨O, admitted, validRoom, side, control, ordinary, anchor, cuts, cleaned, estimate⟩

#print axioms BackstepCleanedTransitions
#print axioms OriginalAngularPacketEstimates
#print axioms OriginalAngularPacketEstimates.positive_bounds

end Hilbert16.CleanRoom
