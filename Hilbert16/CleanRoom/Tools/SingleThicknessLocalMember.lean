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
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AllExogenousProfile
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.FixedRegularContinuation
import Hilbert16.CleanRoom.Tools.MatchedThicknessPrefix
import Hilbert16.CleanRoom.Tools.PreparedThicknessData
import Hilbert16.CleanRoom.Tools.PreparedThicknessReadings
import Hilbert16.CleanRoom.Tools.RegularContinuationReceipt
import Hilbert16.CleanRoom.Tools.SingleThicknessActiveRoom
import Hilbert16.CleanRoom.Tools.SingleThicknessAssembly
import Hilbert16.CleanRoom.Tools.SingleThicknessJacobian
import Hilbert16.CleanRoom.Tools.SingleThicknessNoRecords
import Hilbert16.CleanRoom.Tools.SingleThicknessPositions
import Hilbert16.CleanRoom.Tools.SingleThicknessTail
import Hilbert16.CleanRoom.WidthScale
/-! # The complete local family for one pending thickness

The chosen active block, width and reference clock determine a
single exact-member construction. The thickness power depends on
the field tolerance. Its inverse, all prefix powers and its
available room are obtained before the record request. The simple
case has no record variables yet. Source: `05-elimination.tex:636–685,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected regular block and a fixed compatible starting
chart supply every requested field and derivative tolerance, on
a member independent of the requested empty record accuracy. -/
theorem single_thickness_local_member_with_kept
    (calculus : Packages.FormulaPacketClosure source)
    (B : Segment X X W) (L : Layout B 0 0) (i : Fin (X.d+1)) (δ : NumericalWidth)
    (prepared : PreparedThicknessReadings i δ B L)
    (p : Retention X J) (t v : ℕ → ℕ) (start : p.LiteralStart t) (hv : StrictMono v) (clock : t = B.index ∘ v)
    (w : StageWidth J) (reg : w.Regular J) (paid : w.moderateUnit J)
    (lower : ∀ nz : ¬ (X.slots i).core.tree.array.IsZero, ∃ N : ℕ,
      ∀ᶠ a in atTop, w.current J (J.anchors.point a) ^ N ≤ X.leadingSize i nz (t a))
    (small : ∀ (l : ℕ) (dim : W.n = l+1) (M : ℕ), ∀ᶠ a in atTop,
      |W.anchors.point (v a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))| ≤ w.current J (J.anchors.point a) ^ M)
    (pw : ℕ) (room : RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
      (frozenSlice p.free J.anchors.point) J.field.core.realDomain)
    (receipt : RegularContinuationReceipt B p (w.current J ∘ J.anchors.point)) (M order : ℕ) :
    ∃ D : PrefixData J, ∀ accuracy : ℕ,
      Reached source fun E => ∃ (C : Segment X J E) (e : ℕ) (N : Layout C e 0),
        MeasuredMember i B [.thickness] L.records p t w M (max order 2) accuracy D C N ∧ PendingFloor C w B.changes.length ∧ C.retention.LiteralStart C.clock ∧ J.AnchorsKept E C.earlier := by
  obtain ⟨K,U,C,S,g,s,v',l,dim,back,power,ret,time,length,active,structC,keepC,gs,ins,quiet,quietPrelude,structS,dimU,zero,
    hits,kept,exponent,⟨j,named⟩,regV,width,normal,tiny,backRead,backJet,hpower,roomU,charges⟩ :=
    matched_thickness_prefix_of_receipt calculus B L i δ prepared p t v start hv clock w reg paid lower small pw room receipt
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
  obtain ⟨Tag',d',Z,D,H',T,ok,plainT,hitsT,⟨O,V,steps⟩,kept',valid',back',field,rooms,_,charges',ratio⟩ :=
    H.single_thickness_tail Q hits kept valid i nz (fun x hx => normal x hx nz) back backRead calculus w reg v' regV j named
      width tiny pwr (by dsimp [pwr]; omega) M (by dsimp [pwr]; omega) charges
  let E := H'.endpoint
  let R := Q.extend T
  have dimE : J.n = E.n := dimU
  let floor : ThicknessFloor (U.d+1) l U.m U.k := ⟨v',pwr,by dsimp [pwr]; omega⟩
  let tail : List (Change U.m U.k) := [.select,.select,.narrow O V]
  have tailQuiet : tail.filterMap Change.shape = [] := rfl
  have shape := C.single_thickness_positions S T ins.2.2.1 structC active keepC quiet positive l dimU (0 : Space l) floor tail steps tailQuiet
  have names (j : Fin (X.d+1)) :
      (g.slot (Fin.castLE (Nat.succ_le_succ B.earlier.d_le) j)).val = (C.retention.slot j).val := by
    rw [ret,g.slot_eq_cast gs.count,p.slot_eq_cast start.count]
    rfl
  obtain ⟨keeps,pending⟩ := Segment.single_thickness_keeps_active_after_room B plain C S T length quiet quietPrelude g s gs.starts ins names w v'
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
  refine ⟨profile,fun accuracy => E.reached _ ⟨R,R.retention.addedCount,N,?_⟩⟩
  have exo : N.ExogenousAnchorsKept := by
    filter_upwards [kept'] with a eq j
    exact congrFun eq (N.exogenous j)
  have member := single_thickness_no_records (L := L) i M (max order 2) plain clock' reg regular keep field control exo pending accuracy
  have literal : R.retention.LiteralStart R.clock := by
    change C.retention.LiteralStart C.clock
    rw [ret,time]
    exact start
  exact ⟨member.1,member.2,literal,kept'⟩

/-- The same local family with its measured member and pending
floor, using the fixed compatible completion. -/
theorem single_thickness_local_member_of_receipt
    (calculus : Packages.FormulaPacketClosure source)
    (B : Segment X X W) (L : Layout B 0 0) (i : Fin (X.d+1)) (δ : NumericalWidth)
    (prepared : PreparedThicknessReadings i δ B L)
    (p : Retention X J) (t v : ℕ → ℕ) (start : p.LiteralStart t) (hv : StrictMono v) (clock : t = B.index ∘ v)
    (w : StageWidth J) (reg : w.Regular J) (paid : w.moderateUnit J)
    (lower : ∀ nz : ¬ (X.slots i).core.tree.array.IsZero, ∃ N : ℕ,
      ∀ᶠ a in atTop, w.current J (J.anchors.point a) ^ N ≤ X.leadingSize i nz (t a))
    (small : ∀ (l : ℕ) (dim : W.n = l+1) (M : ℕ), ∀ᶠ a in atTop,
      |W.anchors.point (v a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))| ≤ w.current J (J.anchors.point a) ^ M)
    (pw : ℕ) (room : RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
      (frozenSlice p.free J.anchors.point) J.field.core.realDomain)
    (receipt : RegularContinuationReceipt B p (w.current J ∘ J.anchors.point)) (M order : ℕ) :
    ∃ D : PrefixData J, ∀ accuracy : ℕ,
      Reached source fun E => ∃ (C : Segment X J E) (e : ℕ) (N : Layout C e 0),
        MeasuredMember i B [.thickness] L.records p t w M (max order 2) accuracy D C N ∧ PendingFloor C w B.changes.length ∧ C.retention.LiteralStart C.clock := by
  obtain ⟨D,family⟩ := single_thickness_local_member_with_kept calculus B L i δ prepared p t v start hv clock w reg paid lower small pw room receipt M order
  refine ⟨D,fun accuracy => ?_⟩
  apply Reached.elim (family accuracy)
  intro E hE
  obtain ⟨C,e,N,member,pending,literal,_⟩ := hE
  exact E.reached _ ⟨C,e,N,member,pending,literal⟩

#print axioms single_thickness_local_member_with_kept

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The fixed continuation theorem gives the local receipt for the
single-thickness family on its chosen starting chart. -/
theorem single_thickness_local_member (replay : FixedRegularContinuation source)
    (calculus : Packages.FormulaPacketClosure source)
    (B : Segment X X W) (L : Layout B 0 0) (i : Fin (X.d+1)) (δ : NumericalWidth)
    (prepared : PreparedThicknessReadings i δ B L)
    (p : Retention X J) (t v : ℕ → ℕ) (start : p.LiteralStart t) (hv : StrictMono v) (clock : t = B.index ∘ v)
    (w : StageWidth J) (reg : w.Regular J) (paid : w.moderateUnit J)
    (lower : ∀ nz : ¬ (X.slots i).core.tree.array.IsZero, ∃ N : ℕ,
      ∀ᶠ a in atTop, w.current J (J.anchors.point a) ^ N ≤ X.leadingSize i nz (t a))
    (small : ∀ (l : ℕ) (dim : W.n = l+1) (M : ℕ), ∀ᶠ a in atTop,
      |W.anchors.point (v a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))| ≤ w.current J (J.anchors.point a) ^ M)
    (pw : ℕ) (room : RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
      (frozenSlice p.free J.anchors.point) J.field.core.realDomain) (M order : ℕ) :
    ∃ D : PrefixData J, ∀ accuracy : ℕ,
      Reached source fun E => ∃ (C : Segment X J E) (e : ℕ) (N : Layout C e 0),
        MeasuredMember i B [.thickness] L.records p t w M (max order 2) accuracy D C N ∧ PendingFloor C w B.changes.length ∧ C.retention.LiteralStart C.clock := by
  have unit : ∀ᶠ a in atTop, 0 < (w.current J ∘ J.anchors.point) a ∧ (w.current J ∘ J.anchors.point) a ≤ 1 := by
    filter_upwards [reg.vanishes.1,reg.vanishes.2.eventually (gt_mem_nhds zero_lt_one)] with a ha hb
    exact ⟨ha,hb.le⟩
  have data := prepared.1
  have block := data.1
  obtain ⟨plain,_,regular,_,_,_,_,_,_⟩ := block
  have receipt := replay X W J B plain regular.1 data.2.1 data.2.2.1 data.2.2.2.1 p t v start.starts hv clock
    (w.current J ∘ J.anchors.point) pw unit reg.vanishes.2 room
  exact single_thickness_local_member_of_receipt calculus B L i δ prepared p t v start hv clock w reg paid lower small pw room receipt M order

#print axioms single_thickness_local_member_of_receipt
#print axioms single_thickness_local_member

end Hilbert16.CleanRoom.InductionCases
