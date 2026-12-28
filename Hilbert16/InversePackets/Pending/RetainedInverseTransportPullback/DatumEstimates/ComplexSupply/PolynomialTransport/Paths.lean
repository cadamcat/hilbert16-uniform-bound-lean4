import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LaterWordJoinLoose
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
/-! # Captured polynomial histories -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceDemand Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s) (law : ComplexDatumLaw C)
  (reads : ∀ i, PreparationReadsWords (maps i).prepare)
  {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (law.choose.plan Q).working ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}
  {items : List (PacketAtom C)} {points : ι → ℂ} {cost : ComplexPathLiftControl}
  (L : ComplexPacketLiftFamily (D := law.choose) (R := Q) A E items points cost)

abbrev pay := polyDemand X maps p law.choose

/-- Keep the demand used for this state and the actual history
of the source continuation. Later finite requests are prepared
directly on that history. Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:223–241,288–313`. -/
def paths :=
  {z : PacketRequest m n k b × L.supply.History //
     ((mapping X maps p).prepare (pay X maps p law z.1)).Refines (L.supply.state z.2).request ∧
     (L.supply.state z.2).request.retainedJoins = z.1.retainedJoins ∧ ListsFixedZeros C z.1}

variable (z : paths X maps p law L)

def work := (pay X maps p law z.val.1).overlay (L.supply.state z.val.2).request

def state (held : LiftedPrefix L) : PacketPathState (polyOrdinaryTerminalCore X p) := by
  let old := L.supply.state z.val.2
  let M := mapping X maps p
  let S := pay X maps p law z.val.1
  let K := law.choose.uniform_forward_anchors.growthBound (M.prepare z.val.1)
  have fine := z.property.1
  have enough := held.growth z.val.2 _ fine
  have shape : S.SameGrowthShape z.val.1 := ⟨rfl,rfl,rfl,rfl⟩
  have same := law.choose.uniform_forward_anchors.growthBound_sameShape _ _
    (M.growthControlInvariant _ _ shape).2
  rw [same] at enough
  have side : M.sideNeed S K ≤ S.minimumSideWeight := by
    change M.sideNeed (z.val.1.raiseSideWeight _) K ≤ max _ (M.sideNeed z.val.1 K)
    rw [M.sideNeed_raiseSideWeight]
    exact le_max_right _ _
  exact {
    request := work X maps p law L z
    family := old.family.weaken (PacketRequest.overlay_refines_right ((M.refines S).trans fine)) rfl
    evaluation := fun q => M.evaluateOverlay fine (old.evaluation q)
    bounds := (M.boundsOfBase Unit S _ fine old.family old.evaluation K old.bounds enough side).choose }

abbrev advance (R : PacketRequest m n k b) :=
  polyNextRequest (A := X) (evalMap := maps) (p := p) (D := law.choose)
    (L.supply.state z.val.2).request R

theorem later (R : PacketRequest m n k b) (ext : LaterRequestExtension (work X maps p law L z) R) :
    LaterRequestExtension (L.supply.state z.val.2).request (advance X maps p law L z R) := by
  let old := (L.supply.state z.val.2).request
  let S := pay X maps p law z.val.1
  have h := LaterRequestExtension.of_controlsLoose (PacketRequest.overlay_controls S old)
    ((polyOrdinaryEvaluationMap (polySourceTuple X maps) p).controlsLoose R)
    ext (((mapping X maps p).prepare_transitions R S).keeps (P := work X maps p law L z) (P' := R)
      ext.2.2.2.2.2.2 Finset.Subset.rfl z.property.1.2.2.2.2.2.2.1)
  exact ⟨h.1.trans (PacketRequest.growthExtension_raiseSideWeight _ _).refines,h.2⟩

include reads in
/-- The selected source history pays the words, items and entering prefixes of
the next demand. Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313. -/
theorem advanceHeld (R : PacketRequest m n k b) (kept : HeldDemandsKept (work X maps p law L z) R) :
    HeldDemandsKept (L.supply.state z.val.2).request (advance X maps p law L z R) :=
  polyNextRequest_held reads z.property.1 z.property.2.2 kept

include reads in
def nextPath (R : PacketRequest m n k b) (ext : LaterRequestExtension (work X maps p law L z) R)
    (kept : HeldDemandsKept (work X maps p law L z) R) :
    paths X maps p law L := by
  let step := later X maps p law L z R ext
  let nativeHeld := advanceHeld X maps p law reads L z R kept
  let old := (L.supply.state z.val.2).request
  have prep := polyDemandPrep_growthExtension_next (A := X) (evalMap := maps)
    (p := p) (D := law.choose) old R
  exact ⟨(R,L.supply.next z.val.2 _ step nativeHeld),
    prep.refines.trans (L.supply.requested z.val.2 _ step nativeHeld),
    (L.supply.extension_joins z.val.2 _ step nativeHeld).trans
      ((laterWordRequestJoin_retainedJoins old _).trans
        ((polyOrdinaryEvaluationMap (polySourceTuple X maps)
          p).controlsLoose R).retainedJoins),
    ListsFixedZeros.mono (R := work X maps p law L z) ⟨z.property.2.2.1, z.property.2.2.2⟩ ext.1⟩

#print axioms state
#print axioms later
#print axioms nextPath

end Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
