import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SmallerScale
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedLowerCalibration
import Hilbert16.CleanRoom.Tools.ChronologicalThicknessShape
import Hilbert16.CleanRoom.Tools.CompositeCoarseThickness
import Hilbert16.CleanRoom.Tools.CompositeControlledProfile
import Hilbert16.CleanRoom.Tools.CompositeKeepsActive
import Hilbert16.CleanRoom.Tools.CompositeMeasuredPowers
import Hilbert16.CleanRoom.Tools.CompositePhysicalClock
import Hilbert16.CleanRoom.Tools.FixedProfileBoundaries
import Hilbert16.CleanRoom.Tools.FixedThicknessCorrection
import Hilbert16.CleanRoom.Tools.InverseTangentRoom
import Hilbert16.CleanRoom.Tools.MatchedHigherThicknessPrefix
import Hilbert16.CleanRoom.Tools.MeasuredThicknessSuffix
import Hilbert16.CleanRoom.Tools.OuterPendingThickness
import Hilbert16.CleanRoom.Tools.PendingLiftedShapes
import Hilbert16.CleanRoom.Tools.PrefixWidthTransfer
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.SelectedCompositeThickness
import Hilbert16.CleanRoom.Tools.StoredCenterRead
import Hilbert16.CleanRoom.Tools.ThicknessOrdinaryReadings
/-! # The whole selected member of a matched thickness

Apply the ordinary comparison to the fixed geometric lift, choose
one product preserving all the prescribed powers, and pay the
measured and nested conclusions at the required accuracy.
Source: `05-elimination.tex:636–685,870–909,931–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination LiftRequest
open scoped Topology

variable {T : Type} {m n k e pw tolerance order precision accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I V J K U Z E : Endpoint source} {center : ActiveCenter source}
  {centers : List (ActiveCenter source)} {rest : CenterRequests centers}
  {B : Segment X I V} {A₀ : Segment X X Y} {G : Segment X J K}
  {C : Segment center.physical U Z} {L : Layout C e center.count}
  {R : LiftRequest Y K L} {S : Segment Y K E} {M : Layout S e center.count}
  {i : Fin (X.d+1)} {refs : Fin center.count ↪ Fin (I.n+I.k)}
  {plan : List (PendingStep I.m I.k)} {p : Retention I J} {t : ℕ → ℕ} {w : StageWidth J}
  {q : Retention center.augmented U} {s : ℕ → ℕ} {u : StageWidth U}
  {fixed : PrefixData U} {data : PrefixData J} {profile : PrefixData K} {N trial : ℕ → ℕ}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected correction is the prescribed complete higher
thickness member, at the same fixed profile for every requested
accuracy. -/
theorem MatchedThicknessPrefix.selected_member (calculus : Packages.FormulaPacketClosure source)
    (matched : MatchedThicknessPrefix B A₀ G p t w data refs pw)
    (geometry : MatchedThicknessLift R matched i u plan tolerance)
    (lowerReg : u.Regular U) (lowerAligned : center.augmented.AnchorsKept center.completed center.block.earlier)
    (lowerStart : q.Starts s)
    (lower : (MeasuredMember center.slot center.block center.pending center.references q s u
       ((tolerance+3)*(2*center.multiple)) (max order 2+1) (2*(4*precision)) fixed C L ∧
      NestedReplay rest ((tolerance+3)*(2*center.multiple)) (max order 2+1) (2*(4*precision)) C u center.block.changes.length))
    (largeLower : max 1 (fixed.powers 0).availableSource < 2*(4*precision))
    (largeReplay : ((fixed.weakenWidth 2).powers fixed.shape.length).tangentSource < 2*(4*precision))
    (loss : 4*accuracy + ((fixed.weakenWidth 2).powers fixed.shape.length).record 1 +
      ((fixed.weakenWidth 2).powers fixed.shape.length).inverseDerivative 1 +
      (profile.powers profile.shape.length).inverseDerivative 1 ≤ 4*precision)
    (one : 1≤order) (large : pw<precision) (enough : accuracy≤precision)
    (member : R.FixedThicknessMember S M (fixed.weakenWidth 2) profile N trial order (2*(4*precision)) (2*(4*precision)))
    (reading : R.ThicknessOrdinaryReadings S (liftRadius ((fixed.weakenWidth 2).powers (fixed.weakenWidth 2).shape.length).smallerScale) 1)
    (records : M.records=R.liftSlots L.records) (extra : M.exogenous=R.liftSlots L.exogenous)
    (recordOrder : List.ofFn M.records=profile.recordOrder profile.shape.length)
    (exoOrder : List.ofFn M.exogenous=profile.exogenousOrder profile.shape.length)
    (stored : S.StoredStart)
    (margin : (profile.powers profile.shape.length).availableSource < (profile.powers profile.shape.length).inverseSource) :
    let request : CenterRequest center := ⟨U,q,s,lowerStart,u,lowerReg,(tolerance+3)*(2*center.multiple),max order 2+1,
      fixed.weakenWidth 2,K,profile,N,trial⟩
    Reached source fun E' => ∃ (Q : Segment X J E') (L' : Layout Q e center.count),
      CoarseMember i B plan (.cons request rest) refs p t w tolerance order accuracy
        ((G.compositeSchema data profile matched.dimension).withBoundaryPowers
          (Layout.compositeMeasuredPowers (measuredSuffixPowers fixed profile N) 4 order)) Q L' := by
  obtain ⟨d,l,c,floor,mode,exponent⟩ := geometry.mode
  have fresh : R.mode.fresh=1 := by rw [mode]; rfl
  obtain ⟨lowerRegular,_,_,_,_,lowerField,_,lowerExo,_⟩ := lower.1
  have ⟨calibrated,ratio⟩ := R.calibrated_of_aligned_lower calculus lowerReg lowerAligned lowerStart lower.1 lowerExo
    largeLower geometry.centerWidth mode geometry.small
  have chron := member.2.2.2.2.2.2.1.1
  have retain := chron.1
  have pass : S.retention.Passive := retain.symm ▸ geometry.passive
  have ins : S.retention.sameInsertion G.retention := retain.symm ▸ geometry.insertion
  have added := G.replayed_addedTrace S matched.free pass ins matched.structural matched.keepOrd
  have maps : S.retention.AlongFree (fun x => G.input x=A₀.input (S.retention.project x)) := by
    rw [retain]
    exact geometry.physicalMap
  have field : ∀ x ∈ Z.field.core.realDomain, 0<u.current U (C.atStart x) ∧
      |(Z.slots (C.outputSlot center.slot lowerRegular.1.slots)).value x| ≤
        (u.current U (C.atStart x))^(R.mode.power*(2*center.multiple)) := by
    simpa only [geometry.power] using lowerField
  have slotAlignment (j : Fin (X.d+1)) :
      (G.retention.slot j).val = (S.retention.slot (A₀.outputSlot j matched.physical.slots)).val := by
    rw [G.retention.slot_eq_cast matched.literal.count, retain, geometry.retainedSlots]
    change j.val = (A₀.retention.slot j).val
    rw [A₀.retention.slot_eq_cast rfl]
    rfl
  obtain ⟨v,hv,O,F₀,cut,points,M',hits,full,perm,recs,exos,saved,pending,valid,map,time,field',_⟩ :=
    ThicknessOrdinaryReadings.selected_composite_of_regular_read calculus reading member matched.physical matched.plain
      matched.active matched.valid added maps (A₀.composite_clock_eventually G S) ins slotAlignment stored recordOrder exoOrder margin
      geometry.centerRead lowerRegular.1 geometry.ambientWidth geometry.centerWidth mode geometry.power geometry.small field
  let E' := (E.selectedCut hv cut points).endpoint
  let S' := S.extend (E.readingSegment hv cut points)
  let Q := G.extend S'.suffix
  have chron' := full.2.2.2.2.2.2.1.1
  have retain' : S'.retention=R.retention := chron'.1
  have pass' : S'.retention.Passive := retain'.symm ▸ geometry.passive
  have ins' : S'.retention.sameInsertion G.retention := retain'.symm ▸ geometry.insertion
  obtain ⟨lowerPlan,planEq,paired⟩ := geometry.pending
  have permitted := chron'.permits_outer_thickness mode exponent
    (R.augmented.2.2.2.1.current.choose.trans G.sameFlag.symm) (R.augmented.2.1.symm.trans G.sameFree.symm)
    G.sameFlag.symm G.sameFree.symm paired
  rw [← planEq] at permitted
  obtain ⟨g,sub,starts,gn,gf⟩ := matched.matched
  have slots (j : Fin (X.d+1)) : G.retention.slot j = p.slot (B.retention.slot j) := by
    apply Fin.ext
    rw [G.retention.slot_eq_cast matched.literal.count,
      p.slot_eq_cast matched.start.count, B.retention.slot_eq_cast matched.originalStart.count]
    rfl
  have gSlot (j : Fin (I.d+1)) :
      (g.slot (Fin.castLE (Nat.succ_le_succ B.earlier.d_le) j)).val = (p.slot j).val := by
    rw [g.slot_eq_cast starts.count, p.slot_eq_cast matched.start.count]
    rfl
  have keeps := Segment.keepsActive_of_matched_prefix B G S' matched.quiet matched.clock matched.node matched.freePosition
    matched.ordinaryPosition slots g sub starts.starts gn gf gSlot permitted pending geometry.ambientWidth
  obtain ⟨_,tail,_,shape,_⟩ := chron'.thickness_shape mode
  have active : 0<S'.shape.length := by rw [shape]; simp
  obtain ⟨back,backRead,backBound⟩ := matched.back
  obtain ⟨clock,strict,timeEq⟩ := matched.initialClock
  have pos : 0<center.multiple := by obtain ⟨_,_,_,pos,_,_⟩ := geometry.centerRead; exact pos
  have fieldPower : 2*center.multiple*tolerance < (tolerance+3)*(2*center.multiple) := by
    rw [Nat.mul_comm (2*center.multiple) tolerance]
    apply Nat.mul_lt_mul_of_pos_right (by omega)
    omega
  have ⟨layout,result⟩ := coarse_member_of_selected_thickness (S := S') (M := M') calculus matched.dimension matched.ordinary matched.free
    pass' ins' matched.structural matched.keepOrd matched.keep matched.regular matched.kept matched.agrees matched.generators
    matched.physical matched.plain time map hits back backRead backBound one matched.power large enough matched.room
    lowerReg lowerAligned lowerStart lower largeLower largeReplay loss full (recs.trans records) (exos.trans extra)
    ((congrArg (fun f : Fin center.count ↪ Fin (K.n+K.k) => List.ofFn f) recs).trans recordOrder) ((congrArg (fun f : Fin e ↪ Fin (K.n+K.k) => List.ofFn f) exos).trans exoOrder)
    (fun j => (congrArg (fun f : Fin center.count ↪ Fin (K.n+K.k) => f j) (recs.trans records)).trans (geometry.recordPosition j))
    active fresh calibrated ratio geometry.ambientWidth geometry.centerWidth geometry.small valid keeps matched.quiet matched.literal matched.aligned
    matched.start.starts clock strict timeEq matched.references fieldPower field'
  exact E'.reached _ ⟨Q,layout,result⟩

#print axioms MatchedThicknessPrefix.selected_member

end Hilbert16.CleanRoom
