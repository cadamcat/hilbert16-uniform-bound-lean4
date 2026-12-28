import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StableAdjustment
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AdmittedMatchedPrefix
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AllExogenousProfile
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.PreparedThicknessData
import Hilbert16.CleanRoom.Tools.PreparedThicknessReadings
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedShapes
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.RoomAcrossOfSlice
import Hilbert16.CleanRoom.Tools.SingleThicknessActiveRoom
import Hilbert16.CleanRoom.Tools.SingleThicknessAssembly
import Hilbert16.CleanRoom.Tools.SingleThicknessJacobian
import Hilbert16.CleanRoom.Tools.SingleThicknessLocalMember
import Hilbert16.CleanRoom.Tools.SingleThicknessNoRecords
import Hilbert16.CleanRoom.Tools.SingleThicknessPositions
import Hilbert16.CleanRoom.Tools.SingleThicknessTail
import Hilbert16.CleanRoom.Tools.TraceChangeLift
import Hilbert16.CleanRoom.WidthScale
/-! # The local family for one pending thickness on an admitted chart

On an admitted chart the active block is replayed operation by
operation, and the single exact-member construction runs on that replay.
The thickness power depends on the field tolerance; its inverse, all
prefix powers and its available room are obtained before the record
request, and the simple case has no record variables.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:636–685,710–733`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J K : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected regular block replayed on an admitted chart supplies
every requested field and derivative tolerance, on a member independent
of the requested empty record accuracy. -/
theorem admitted_single_thickness_local_member
    (calculus : Packages.FormulaPacketClosure source)
    (B : Segment X X W) (L : Layout B 0 0) (i : Fin (X.d+1)) (δ : NumericalWidth)
    (prepared : PreparedThicknessReadings i δ B L)
    (replayable : ∀ c ∈ B.changes, c.Replayable)
    (roomy : ∀ j ∈ W.instructions.drop X.path.length, j.KeepsRoom)
    (p : Retention X J) (t v : ℕ → ℕ) (padm : p.Admitted t) (hv : StrictMono v) (clock : t = B.index ∘ v)
    (earlier : J.Earlier K) (g : Retention W K) (s : ℕ → ℕ) (gadm : g.Replays s) (ins : g.sameInsertion p)
    {js : List Instruction} (trace : p.Trace g (W.instructions.drop X.path.length) js)
    (w : StageWidth J) (reg : w.Regular J) (paid : w.moderateUnit J)
    (lower : ∀ nz : ¬ (X.slots i).core.tree.array.IsZero, ∃ N : ℕ,
      ∀ᶠ a in atTop, w.current J (J.anchors.point a) ^ N ≤ X.leadingSize i nz (t a))
    (small : ∀ (l : ℕ) (dim : W.n = l+1) (M : ℕ), ∀ᶠ a in atTop,
      |W.anchors.point (v a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))| ≤ w.current J (J.anchors.point a) ^ M)
    (pw : ℕ) (hpw : 1 ≤ pw) (room : RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
      (frozenSlice p.free J.anchors.point) J.field.core.realDomain) (M order : ℕ) :
    ∃ (D : PrefixData J) (π : ℕ), ∀ accuracy : ℕ,
      Reached source fun E => ∃ (C : Segment X J E) (e : ℕ) (N : Layout C e 0),
        MeasuredMember i B [.thickness] L.records p t w M (max order 2) accuracy D C N ∧
        List.Forall₂ (Shape.extended p.node p.free) B.shape ((C.changes.take B.changes.length).filterMap Change.shape) ∧
        PendingFloor C w B.changes.length ∧ J.AnchorsKept E C.earlier ∧
        (X.history.chain.cutsKeepSlices → J.history.chain.cutsKeepSlices →
          N.RoomAcrossAdded (C.hitScale (w.current J ∘ J.anchors.point)) π ∧
          RoomIn E.anchors.point (fun _ => 1) 0 (frozenSlice E.oldFree E.anchors.point)
            E.field.core.realDomain) := by
  obtain ⟨U,C,S,v',l,dim,back,power,ret,time,length,active,replayedC,structC,keepC,names,ins,quiet,quietPrelude,structS,dimU,zero,
    hits,kept,exponent,⟨j,named⟩,regV,width,normal,tiny,backRead,backJet,hpower,roomU,charges,rootU⟩ :=
    admitted_matched_thickness_prefix calculus B L i δ prepared replayable roomy p t v padm hv clock earlier g s gadm ins
      trace w reg paid lower small pw hpw room
  have plain := prepared.1.1.1
  obtain ⟨_,_,_,lW,arity,nz,_,_,_⟩ := prepared.1.1
  have positive : 0 < X.n := by have := prepared.1.2.1; omega
  rcases U with ⟨Tag,M₀,K₀,N,d,G,c,Y,A,H⟩
  change N = l+1 at dim
  subst N
  change c = 0 at zero
  have cEq : c = Fin.append (0 : Space l) (0 : Space 1) := by
    rw [zero]
    funext j
    induction j using Fin.addCases <;> simp
  clear zero
  subst c
  let U := H.endpoint
  let Q := C.extend S
  let ρ := w.current J ∘ J.anchors.point
  let pwr := M+1
  have valid : ∀ j q, Q.changes[j]? = some q → Q.validChange j q :=
    C.extend_valid S (fun a z hz => C.validChange_of_structural _ _ (structC z (List.mem_of_getElem? hz)))
      (fun a z hz => structS z (List.mem_of_getElem? hz))
  obtain ⟨Tag',d',Z,D,H',T,ok,plainT,hitsT,⟨O,V,steps⟩,kept',valid',back',field,rooms,fixedRooms,charges',ratio⟩ :=
    H.single_thickness_tail Q hits kept valid i nz (fun x hx => normal x hx nz) back backRead calculus w reg v' regV j named
      width tiny pwr (by dsimp [pwr]; omega) M (by dsimp [pwr]; omega) charges
  let E := H'.endpoint
  let R := Q.extend T
  have dimE : J.n = E.n := dimU
  let floor : ThicknessFloor (U.d+1) l U.m U.k := ⟨v',pwr,by dsimp [pwr]; omega⟩
  let tail : List (Change U.m U.k) := [.select,.select,.narrow O V]
  have tailQuiet : tail.filterMap Change.shape = [] := rfl
  have shape := C.single_thickness_positions S T ins.2.2.1 structC active keepC quiet positive l dimU (0 : Space l) floor tail steps tailQuiet
  obtain ⟨keeps,pending⟩ := Segment.single_thickness_keeps_active_after_room B plain C S T length quiet quietPrelude g s gadm.starts ins names w v'
    l rfl 0 floor HEq.rfl exponent.symm tail steps tailQuiet width ratio
  let N := Layout.all_exogenous_of_kept R dimE shape.1
  have base : E.b (Fin.last l) = 0 := by
    change (Fin.append (0 : Space l) (0 : Space 1)) (Fin.last l) = 0
    rw [show Fin.last l = Fin.natAdd l (0 : Fin 1) from rfl,Fin.append_right]
    rfl
  have jac := N.single_thickness_jacobian ok calculus back w reg (Fin.last l) base pwr floor.positive kept' back' backJet
  have tend : Tendsto (R.hitScale ρ) atTop (𝓝 0) := reg.vanishes.2.comp (Endpoint.indexAt_strictMono R.earlier).tendsto_atTop
  have unit : ∀ᶠ a in atTop, 0 < R.hitScale ρ a ∧ R.hitScale ρ a ≤ 1 := by
    filter_upwards [(Endpoint.indexAt_strictMono R.earlier).tendsto_atTop.eventually reg.vanishes.1,tend.eventually (gt_mem_nhds zero_lt_one)] with a ha hb
    exact ⟨ha,hb.le⟩
  obtain ⟨regular,controls⟩ := Layout.all_exogenous_profile R calculus dimE shape.1 ok shape.2.1 shape.2.2 valid'
    ρ power pwr tend unit charges' (rooms Q.oldFree power roomU) jac
  obtain ⟨profile,control⟩ := controls (max order 2)
  have keep : KeepsActive B [.thickness] p t w R := by rw [← ret,← time]; exact keeps
  have clock' : t = X.indexAt W B.earlier ∘ v := by rw [clock,plain.index]
  refine ⟨profile,power,fun accuracy => E.reached _ ⟨R,R.retention.addedCount,N,?_⟩⟩
  have exo : N.ExogenousAnchorsKept := by
    filter_upwards [kept'] with a eq j
    exact congrFun eq (N.exogenous j)
  have member := single_thickness_no_records (L := L) i M (max order 2) plain clock' reg regular keep field control exo pending accuracy
  have front : ((C.extend S).extend T).changes.take B.changes.length = C.changes := by
    rw [Segment.extend_take (C.extend S) T (by rw [Segment.extend_changes,List.length_append,List.length_map]; omega),
      Segment.extend_take C S (le_of_eq length.symm),List.take_of_length_le (le_of_eq length)]
  have first := Segment.first_of_replayed B C ((C.extend S).extend T) p.node p.free front replayedC
  refine ⟨member.1,first,member.2,kept',fun cutsX cutsJ => ?_⟩
  have free : (⇑E.oldFree : Fin k → Fin E.k) = ⇑U.oldFree := by
    funext j
    rw [← T.retained_original j, plainT.oldFree, Fin.cast_eq_self]
  constructor
  · apply N.roomAcross_of_roomIn ok _ (unit.mono fun _ h => h.1)
    rw [show (fun j => R.oldFree (X.oldFree j)) = E.oldFree from funext R.retained_original, free]
    exact rooms U.oldFree power (rootU cutsX cutsJ).1
  · rw [free]
    exact fixedRooms U.oldFree (rootU cutsX cutsJ).2

#print axioms admitted_single_thickness_local_member

end Hilbert16.CleanRoom.InductionCases
