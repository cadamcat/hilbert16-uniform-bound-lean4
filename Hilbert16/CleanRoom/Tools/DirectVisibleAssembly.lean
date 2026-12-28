import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CoarseIdentity
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.CoordinatePromotionAssembly
import Hilbert16.CleanRoom.Tools.DirectChainSensitivity
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectPromotedLayout
import Hilbert16.CleanRoom.Tools.DirectPromotionAdmission
import Hilbert16.CleanRoom.Tools.DirectPromotionCharges
import Hilbert16.CleanRoom.Tools.DirectPromotionJacobian
import Hilbert16.CleanRoom.Tools.DirectPromotionProfile
import Hilbert16.CleanRoom.Tools.DirectSignedFloor
import Hilbert16.CleanRoom.Tools.MatchedPromotionBlock
import Hilbert16.CleanRoom.Tools.MatchedSignedChart
import Hilbert16.CleanRoom.Tools.OrderOneRegularBlock
import Hilbert16.CleanRoom.Tools.PermittedAlong
import Hilbert16.CleanRoom.Tools.PlainOrdinaryLayout
import Hilbert16.CleanRoom.Tools.PrimitiveRowModels
import Hilbert16.CleanRoom.Tools.PrimitiveVisibleOutput
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RelativePrimitiveLibrary
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.ThicknessMatchedFloor
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
/-! # The direct visible exit at an ordinary simple zero

The regular first coordinate is selected before its sign and width.
The normalized one-residual reference is realized on the completed
ordinary chart and retested along its own clock. The final direct
promotion has the original unit, exact hits, a single record and
power conditioning at the size of the original scalar.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:100–175,627–635,687–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The direct visible exit follows from the relative primitive
retests, their actual matched histories, and the differential test
of the normalized numerical residual chain. -/
theorem simple_visible_of_actual_chain_permission_with_rows (origin : RootCertificate P A)
    (primitive : CommonClockPrimitive origin.prepared)
    (replay : ∀ (W J : Endpoint origin.prepared) (g : Retention W.first J), RetestAlong W J g)
    (sensitivity : ∀ (W : Endpoint origin.prepared) (R : FloorPlan W),
      R.OneResidual → Nonempty (R.ChainShape) → R.ChainSensitivity) :
    available origin → ∀ (X : Endpoint origin.prepared) i δ, active X i (.visible δ) 1 →
      VisibleOutputWithPrimitiveRows X i := by
  intro given X i δ active
  obtain ⟨Tag,M,K,N,d,G,c,Y,A,H,B,l,dim,nz,plain,same,regular,base,adjust,structural,read,nonempty,literals,back,backRead,backBound⟩ :=
    order_one_regular_block_with_factors given.1 X i active.2.2.1
  let W := H.endpoint
  have hits := regular.1
  let values := fun a => W.anchors.point a (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))
  have vanishes : Tendsto values atTop (𝓝 0) := by
    have h := tendsto_pi_nhds.mp W.anchors.ordinary_converges (Fin.cast dim.symm (Fin.last l))
    have hb : W.b (Fin.cast dim.symm (Fin.last l)) = 0 := congrFun base _
    rw [hb] at h
    exact h
  have visible := simple_coordinate_visible given.1 i δ active.1 B hits l dim nz read
  obtain ⟨sign,s,hs,signed⟩ := signed_nonzero_subsequence values visible.nonzero
  let D := Segment.identity W
  obtain ⟨δ',R,v,hv,one,realizes,permitted,clock,exactSign,chain⟩ :=
    FloorPlan.direct_signed_chain_floor_with_permission D ⟨rfl,rfl⟩ (Segment.identity_hits W) values vanishes s hs sign signed primitive
  have signedR (a : ℕ) : R.value a * lateralSign sign =
      W.anchors.point (R.extension.subsequence a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))) := by
    have eq := clock a
    rw [Endpoint.indexAt_self_RetestFreeCorrectionCase W D.earlier] at eq
    rw [eq]
    exact exactSign a
  have initialRoom := FloorPlan.initialRoom_of_retest realizes.1 permitted (replay W) R.addedRowsKept
  obtain ⟨J,U,E,C,S,p,w,l',dim',c',q,pw,hQ,rows,hC,plainS,hS,structuralC,activeC,ins,pass,oneU,factors,
    keep,steps,residual,nE,dimE,reg,log,signQ,expQ,matched,map,equation,normalized,admit,lower,small,outUnit,hpw,lim,positive,room⟩ :=
    Segment.matched_promotion_block_with_factors_and_rows given.1 B plain hits structural nonempty i nz l dim same base read R one sign signedR initialRoom
  let Q := C.extend S
  let ρ := fun a => min 1 |X.samples i (Q.clock a)|
  have positiveX : 0 < X.n := by omega
  obtain ⟨L⟩ := Segment.direct_promoted_layout C S p same B.sameFree.symm positiveX oneU ins keep l' dim'
    (U.d+1) c' q steps nE dimE
  have hU : W.n ≤ U.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  have hJ : X.n ≤ J.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding C.retention.ordinary
  have equal : J.n = U.n := by
    have diff : J.n-X.n = U.n-W.n := ins.2.2.2
    have sameW : W.n = X.n := same
    calc
      J.n = (J.n-X.n)+X.n := (Nat.sub_add_cancel hJ).symm
      _ = (U.n-W.n)+W.n := congrArg₂ (·+·) diff sameW.symm
      _ = U.n := Nat.sub_add_cancel hU
  have last : Fin.castAdd U.k (Fin.cast dim'.symm (Fin.last l')) ∈ range p.position := by
    refine ⟨Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)),?_⟩
    rw [Retention.position,Fin.addCases_left,pass.last_coordinate l l' dim dim']
  let ξ : Fin (U.n+U.k) := Fin.cast (by rw [dim']) q.directSlot
  have jac := Layout.direct_promotion_jacobian L given.1 B plain hits p oneU l' (U.d+1) c' q steps dim' nE
    ξ residual last admit map hQ plainS hS w reg sign equation back backRead backBound ρ positive small
    (lower (sensitivity W R one chain))
  have paidFactors : C.literalFactors = [-extendScaleCoefficient C.retention.node (exponentCoordinates X.m (X.firstExponent i nz))] := by
    rw [factors,literals,List.map_singleton,extendScaleCoefficient_neg']
  have charges := Segment.direct_promotion_charges C S i nz structuralC l' (U.d+1) c' q steps
    w reg sign expQ hQ plainS hS normalized paidFactors lim positive
  have valid := Segment.direct_promotion_valid C S p B.sameFree pass ins structuralC activeC keep l' dim' c' q steps residual
  have control := Layout.direct_promotion_profile C S L given.1 hQ equal ins.2.2.1 structuralC activeC keep l' (U.d+1) c' q steps
    ρ pw 1 lim positive charges room jac valid
  apply J.reached
  apply E.reached
  exact ⟨Q,1,L,control.1,outUnit,control.2,rows⟩

theorem simple_visible_of_actual_chain_permission (origin : RootCertificate P A)
    (primitive : CommonClockPrimitive origin.prepared)
    (replay : ∀ (W J : Endpoint origin.prepared) (g : Retention W.first J), RetestAlong W J g)
    (sensitivity : ∀ (W : Endpoint origin.prepared) (R : FloorPlan W),
      R.OneResidual → Nonempty (R.ChainShape) → R.ChainSensitivity) : SimpleVisible origin := by
  intro given X i δ act
  exact (simple_visible_of_actual_chain_permission_with_rows origin primitive replay sensitivity
    given X i δ act).visible

/-- The relative primitive tests give the common clock permission
for the prescribed numerical chain. -/
theorem simple_visible_of_actual_chain (origin : RootCertificate P A)
    (library : RelativePrimitiveLibrary origin.prepared)
    (replay : ∀ (W J : Endpoint origin.prepared) (g : Retention W.first J), RetestAlong W J g)
    (sensitivity : ∀ (W : Endpoint origin.prepared) (R : FloorPlan W),
      R.OneResidual → Nonempty (R.ChainShape) → R.ChainSensitivity) : SimpleVisible origin  := by
  apply simple_visible_of_actual_chain_permission origin _ replay sensitivity
  intro X I V R B centers v hv clock centerClock rows decay
  exact R.permitted_along_of_library B centers v hv clock centerClock library rows decay

#print axioms simple_visible_of_actual_chain_permission_with_rows
#print axioms simple_visible_of_actual_chain_permission
#print axioms simple_visible_of_actual_chain

end Hilbert16.CleanRoom.InductionCases
