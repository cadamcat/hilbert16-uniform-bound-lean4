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
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.ChartRecursion
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedOrderOne
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoordinatePromotionAssembly
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectPromotedLayout
import Hilbert16.CleanRoom.Tools.DirectPromotionAdmission
import Hilbert16.CleanRoom.Tools.DirectPromotionCharges
import Hilbert16.CleanRoom.Tools.DirectPromotionJacobian
import Hilbert16.CleanRoom.Tools.DirectPromotionProfile
import Hilbert16.CleanRoom.Tools.DirectSignedFloor
import Hilbert16.CleanRoom.Tools.DirectVisibleAssembly
import Hilbert16.CleanRoom.Tools.MatchedSignedChart
import Hilbert16.CleanRoom.Tools.OrderOneRegularBlock
import Hilbert16.CleanRoom.Tools.PermittedRealization
import Hilbert16.CleanRoom.Tools.PlainOrdinaryLayout
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RelativeLeafCompletion
import Hilbert16.CleanRoom.Tools.RelativeNearPermittedAlong
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.ThicknessMatchedFloor
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
/-! # The order-one visible exit as a closed calculation

At a simple zero of the normalized scalar, the signed width of its last
coordinate is realized by a permitted plan on a closed stage of the end of the
regular block. The block is replayed on a closed start and the last coordinate
is promoted. The calculation is regular and controlled at the size of the
original distinguished scalar, its start is a closed start without quiet stores,
its output is a unit, and it has a power room with the old free inputs fixed.
Source: `05-elimination.tex:100–175,233–269,627–635,687–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The order-one visible exit on a closed start. Source:
`05-elimination.tex:100–175,233–269,627–635,687–729`. -/
theorem closed_order_one_exit {origin : RootCertificate P A} (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (recorded : RecordedRetests origin.prepared)
    (arrays : PureSelectedGraphArrays origin.prepared) (given : available origin)
    {X : Endpoint origin.prepared} {i : Fin (X.d+1)} {δ : NumericalWidth}
    (act : active X i (.visible δ) 1) :
    Reached origin.prepared fun J => Reached origin.prepared fun E =>
      ∃ (Q : Segment X J E) (L : Layout Q 0 1) (ok : L.Regular),
        (∀ order : ℕ, ∃ D : PrefixData J,
          L.Controlled D (fun a => min 1 |X.samples i (Q.clock a)|) order none) ∧
        Q.retention.Closed Q.clock ∧ Q.retention.NoQuietStores ∧
        E.UnitAt (Q.outputSlot i ok.1.slots) ∧
        Q.KeepsRoom (fun a => min 1 |X.samples i (Q.clock a)|) ∧ Q.StoresRecords ∧
        ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn E.anchors.point (Q.hitScale (fun a => min 1 |X.samples i (Q.clock a)|)) pw
          (frozenSlice Q.oldFree E.anchors.point) E.field.core.realDomain := by
  obtain ⟨Tag,M,K,N,d,G,c,Y,A,H,B,l,dim,nz,plain,same,regular,base,adjust,structural,_,keepsB,read,nonempty,literals,
    back,backRead,backBound⟩ :=
    order_one_regular_block_listed given.1 X i act.2.2.1
  let W := H.endpoint
  have hits := regular.1
  let values := fun a => W.anchors.point a (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))
  have vanishes : Tendsto values atTop (𝓝 0) := by
    have h := tendsto_pi_nhds.mp W.anchors.ordinary_converges (Fin.cast dim.symm (Fin.last l))
    have hb : W.b (Fin.cast dim.symm (Fin.last l)) = 0 := congrFun base _
    rw [hb] at h
    exact h
  have visible := simple_coordinate_visible given.1 i δ act.1 B hits l dim nz read
  obtain ⟨sign,s,hs,signed⟩ := signed_nonzero_subsequence values visible.nonzero
  let D := Segment.identity W
  have primitive : CommonClockPrimitive origin.prepared := by
    intro X I V R B centers v hv clock centerClock rows decay
    exact R.permitted_along_near_of_library B centers v hv clock centerClock (relativePrimitiveNearLibrary record recorded) rows decay
  obtain ⟨δ',R,v,hv,one,realizes,permitted,clock,exactSign,⟨chain⟩⟩ :=
    FloorPlan.direct_signed_chain_floor_with_permission D ⟨rfl,rfl⟩ (Segment.identity_hits W) values vanishes s hs sign signed primitive
  have signedR (a : ℕ) : R.value a * lateralSign sign =
      W.anchors.point (R.extension.subsequence a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))) := by
    have eq := clock a
    rw [Endpoint.indexAt_self_RetestFreeCorrectionCase W D.earlier] at eq
    rw [eq]
    exact exactSign a
  -- the plan realized on a closed stage of the end of the block
  obtain ⟨Ur,Yr,Dr,Gr,pr,r,z,hr,_,clockRel,node,free,ord,admitted,through,_,primitiveRows,_,_,reg₀,width₀,pw₀,hpw₀,room₀⟩ :=
    permitted.realized given.1 arrays realizes.1
  have self : W.indexAt W D.earlier = id := Endpoint.indexAt_self_RetestFreeCorrectionCase W D.earlier
  have clockRel' : ∀ a, R.extension.subsequence (r a) = z a := by
    intro a
    rw [clockRel a,self]
    rfl
  have through' : pr.ClosedThrough z true := by
    have h := through true
    rwa [self,Function.id_comp] at h
  have admitted' : pr.Admitted z := by
    have h := admitted
    rwa [self,Function.id_comp] at h
  -- the block has no explicit cut
  have uncut : ∀ q ∈ W.instructions.drop X.instructions.length, q.noCut := by
    have e : W.instructions = X.instructions ++ B.changes.flatMap Change.instructions := B.expands.symm
    intro q hq
    rw [e,List.drop_left] at hq
    have kr := keepsB q hq
    cases q <;> first | trivial | exact (kr : False).elim
  obtain ⟨J,U,E,C,S,p,w,l',dim',c',q,pw,hQ,hC,plainS,hS,structuralC,activeC,ins,pass,oneU,factors,
    keep,steps,residual,nE,dimE,reg,log,signQ,expQ,matched,map,equation,normalized,admit,lower,small,outUnit,hpw,lim,positive,room,
    cclosed,cquiet,keepsQ,storesQ,_⟩ :=
    Segment.closed_promotion_block given.1 B plain hits structural nonempty i nz l dim same base read R one chain sign signedR
      Gr pr r z clockRel' node free ord through' primitiveRows reg₀ width₀ pw₀ hpw₀ room₀
      admitted' hr realizes.1 uncut adjust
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
    lower
  have paidFactors : C.literalFactors = [-extendScaleCoefficient C.retention.node (exponentCoordinates X.m (X.firstExponent i nz))] := by
    rw [factors,literals,List.map_singleton,extendScaleCoefficient_neg']
  have charges := Segment.direct_promotion_charges C S i nz structuralC l' (U.d+1) c' q steps
    w reg sign expQ hQ plainS hS normalized paidFactors lim positive
  have valid := Segment.direct_promotion_valid C S p B.sameFree pass ins structuralC activeC keep l' dim' c' q steps residual
  have control := Layout.direct_promotion_profile C S L given.1 hQ equal ins.2.2.1 structuralC activeC keep l' (U.d+1) c' q steps
    ρ pw 1 lim positive charges room jac valid
  apply J.reached
  apply E.reached
  refine ⟨Q,L,control.1,control.2,?_,?_,outUnit,keepsQ,storesQ,pw,hpw,room⟩
  · change C.retention.Closed C.clock
    exact cclosed
  · change C.retention.NoQuietStores
    exact cquiet

#print axioms closed_order_one_exit

/-- Order one in the visible mode, on a closed start. The record of a bounded
residual is stored before its promotion. Source: `05-elimination.tex:84–98,627–635,687–729`. -/
theorem simpleVisibleChart_closed {origin : RootCertificate P A} (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (recorded : RecordedRetests origin.prepared)
    (arrays : PureSelectedGraphArrays origin.prepared) : SimpleVisibleChart origin := by
  intro given X i δ act
  apply Reached.elim (closed_order_one_exit record recorded arrays given act)
  intro J hJ
  apply Reached.elim hJ
  rintro E ⟨Q,L,ok,control,closed,quiet,unit,room,stores,_⟩
  exact J.reached _ (E.reached _ ⟨Q,1,L,⟨⟨ok,control,closed,quiet,room,stores⟩,unit⟩⟩)

#print axioms simpleVisibleChart_closed

end Hilbert16.CleanRoom.InductionCases
