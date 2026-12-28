import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AdmittedThicknessMember
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.BlockRoom
import Hilbert16.CleanRoom.Tools.CenterRecordAtInitial
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.FrontStoreAnchor
import Hilbert16.CleanRoom.Tools.RetestsStagesFront
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The coarse family of a thickness from its lower family

The active block of the thickness is fixed first. On every chart which
replays it, the width is stored, the zero section is taken, and the
lower family is called on that section with the pulled back width.
Its members are lifted at the fixed thickness profile.
Source: `05-elimination.tex:636–673,870–909,931–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination LiftRequest
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The geometry of the thickness on every chart which replays its
active block by a weak closed start in pairing form: a matched regular
prefix, a zero section on which the lower family is admitted with the
pulled back width by such a start, and a lift of each lower member at a
common mode, width and placement. -/
def ThicknessGeometry {X I V : Endpoint source} (i : Fin (X.d+1)) (δ : NumericalWidth)
    (B : Segment X I V) (center : ActiveCenter source) (refs : Fin center.count ↪ Fin (I.n+I.k))
    (plan : List (PendingStep I.m I.k)) (clock : ℕ → ℕ) (θ : NumericalWidth) (clock₁ : ℕ → ℕ) : Prop :=
  ∀ (J : Endpoint source) (p : Retention I J) (v : ℕ → ℕ), StrictMono v → p.Admitted (clock ∘ v) →
    p.ClosedThroughFront (clock ∘ v) false →
    ∀ w : StageWidth J, w.Regular J → w.moderateUnit J →
      ComparableLogs (w.current J ∘ J.anchors.point) (δ.value ∘ B.clock ∘ clock ∘ v) →
      StageWidth.hasRoom w (fun j => p.free (B.retention.free j)) →
      ∀ tolerance order : ℕ,
        ∃ (Y K : Endpoint source) (A₀ : Segment X X Y) (G : Segment X J K) (data : PrefixData J) (pw : ℕ)
          (matched : AdmittedThicknessPrefix B A₀ G p (clock ∘ v) w data refs pw)
          (U : Endpoint source) (q : Retention center.augmented U) (v' : ℕ → ℕ) (u : StageWidth U),
          StrictMono v' ∧ q.Admitted (clock₁ ∘ v') ∧ q.ClosedThroughFront (clock₁ ∘ v') false ∧
          u.Regular U ∧ u.moderateUnit U ∧
          ComparableLogs (u.current U ∘ U.anchors.point) (θ.value ∘ center.block.clock ∘ clock₁ ∘ v') ∧
          StageWidth.hasRoom u (fun j => q.free (center.block.retention.free j)) ∧
          ∀ (e : ℕ) (fixed : PrefixData U) (accuracy : ℕ → ℕ) (E : ℕ → Endpoint source)
            (C : ∀ a, Segment center.physical U (E a)) (L : ∀ a, Layout (C a) e center.count)
            (start : ℕ → ℕ),
            (∀ a, MeasuredMember center.slot center.block center.pending center.references q (clock₁ ∘ v') u
              ((tolerance+3)*(2*center.multiple)) (max order 2+1) (accuracy a) fixed (C a) (L a) (start a)) →
            (∀ a, List.Forall₂ (Shape.extended q.node q.free) center.block.shape
              (((C a).changes.take (start a)).filterMap Change.shape)) →
            ∃ R : ∀ a, LiftRequest Y K (L a),
              (∀ a, AdmittedThicknessLift (R a) matched i u plan tolerance) ∧
              (∀ a, (R a).mode=(R 0).mode) ∧ (∀ a, (R a).width=(R 0).width) ∧
              (∀ a, (R a).retention=(R 0).retention)

/-- The thickness geometry on selected free slices of the active chart and
of its center section. -/
def ThicknessGeometryOn [flag : Retention.StoreFlag] {X I V : Endpoint source} (i : Fin (X.d+1)) (δ : NumericalWidth)
    (B : Segment X I V) (center : ActiveCenter source) (refs : Fin center.count ↪ Fin (I.n+I.k))
    (plan : List (PendingStep I.m I.k)) (clock : ℕ → ℕ) (θ : NumericalWidth) (clock₁ : ℕ → ℕ)
    {f : ℕ} (held : Fin f → Fin X.k) (heldLower : Fin f → Fin center.physical.k) : Prop :=
  ∀ (J : Endpoint source) (p : Retention I J) (v : ℕ → ℕ), StrictMono v → p.Admitted (clock ∘ v) →
    p.ClosedThroughFront (clock ∘ v) false → p.Anchored →
    ∀ w : StageWidth J, w.Regular J → w.moderateUnit J →
      ComparableLogs (w.current J ∘ J.anchors.point) (δ.value ∘ B.clock ∘ clock ∘ v) →
      StageWidth.hasRoom w (fun j => p.free (B.retention.free (held j))) →
      ∀ tolerance order : ℕ,
        ∃ (Y K : Endpoint source) (A₀ : Segment X X Y) (G : Segment X J K) (data : PrefixData J) (pw : ℕ)
          (matched : AdmittedThicknessPrefix B A₀ G p (clock ∘ v) w data refs pw)
          (U : Endpoint source) (q : Retention center.augmented U) (v' : ℕ → ℕ) (u : StageWidth U),
          StrictMono v' ∧ q.Admitted (clock₁ ∘ v') ∧ q.ClosedThroughFront (clock₁ ∘ v') false ∧ q.Anchored ∧
          u.Regular U ∧ u.moderateUnit U ∧
          ComparableLogs (u.current U ∘ U.anchors.point) (θ.value ∘ center.block.clock ∘ clock₁ ∘ v') ∧
          StageWidth.hasRoom u (fun j => q.free (center.block.retention.free (heldLower j))) ∧
          (X.history.chain.cutsKeepSlices → Y.history.chain.cutsKeepSlices ∧ K.history.chain.cutsKeepSlices) ∧
          ∀ (e : ℕ) (fixed : PrefixData U) (accuracy : ℕ → ℕ) (E : ℕ → Endpoint source)
            (C : ∀ a, Segment center.physical U (E a)) (L : ∀ a, Layout (C a) e center.count)
            (start : ℕ → ℕ),
            (∀ a, MeasuredMember center.slot center.block center.pending center.references q (clock₁ ∘ v') u
              ((tolerance+3)*(2*center.multiple)) (max order 2+1) (accuracy a) fixed (C a) (L a) (start a)) →
            (∀ a, List.Forall₂ (Shape.extended q.node q.free) center.block.shape
              (((C a).changes.take (start a)).filterMap Change.shape)) →
            ∃ R : ∀ a, LiftRequest Y K (L a),
              (∀ a, AdmittedThicknessLift (R a) matched i u plan tolerance) ∧
              (∀ a, (R a).mode=(R 0).mode) ∧ (∀ a, (R a).width=(R 0).width) ∧
              (∀ a, (R a).retention=(R 0).retention)

/-- The number of exogenous inputs of a measured member is the number of
inputs of its start chart which are not retained from the active chart. -/
theorem MeasuredMember.exogenous_count {X I V J E : Endpoint source} {e r st : ℕ}
    {i : Fin (X.d+1)} {B : Segment X I V} {plan : List (PendingStep I.m I.k)}
    {refs : Fin r ↪ Fin (I.n+I.k)} {p : Retention I J} {s : ℕ → ℕ} {w : StageWidth J}
    {M order accuracy : ℕ} {D : PrefixData J} {C : Segment X J E} {L : Layout C e r}
    (h : MeasuredMember i B plan refs p s w M order accuracy D C L st) :
    e = Nat.card {j : Fin (J.n+J.k) // j ∉ range p.position} := by
  obtain ⟨_,_,_,_,exo,_⟩ := h
  calc e = Nat.card (Fin e) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    _ = Nat.card (range L.exogenous) := Nat.card_congr (Equiv.ofInjective _ L.exogenous.injective)
    _ = _ := Nat.card_congr (Equiv.subtypeEquivRight exo)

set_option maxHeartbeats 4000000 in
/-- The coarse family of the thickness follows from the active block,
the lower family on every admitted chart, and the geometry of the
thickness. -/
theorem coarse_family_of_thickness_geometry (calculus : Packages.FormulaPacketClosure source)
    {X I V : Endpoint source} (i : Fin (X.d+1)) (δ : NumericalWidth)
    (B : Segment X I V) (center : ActiveCenter source) (refs : Fin center.count ↪ Fin (I.n+I.k))
    (plan : List (PendingStep I.m I.k)) (clock : ℕ → ℕ) (θ : NumericalWidth) (clock₁ : ℕ → ℕ)
    (passive : B.retention.Passive) (closed : B.retention.Closed B.clock) (quiet : B.retention.NoQuietStores)
    (late : B.retention.LateAddedAlong clock) (last : B.retention.LastKind) (references : References B refs)
    (initial : ∃ v : ℕ → ℕ, StrictMono v ∧ clock = I.indexAt V B.earlier ∘ v ∧ I.AnchorsKeptAlong V B.earlier v)
    (blockRoom : ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn (I.anchors.point ∘ clock) (δ.value ∘ B.clock ∘ clock) pw
      (frozenSlice B.retention.free (I.anchors.point ∘ clock)) I.field.core.realDomain)
    (startRoom : B.retention.StartRoomAlong clock (δ.value ∘ B.clock ∘ clock))
    (lower : ∀ (J : Endpoint source) (p : Retention center.augmented J) (v : ℕ → ℕ),
      StrictMono v → p.Admitted (clock₁ ∘ v) → p.ClosedThroughFront (clock₁ ∘ v) false →
      ∀ w : StageWidth J, w.Regular J → w.moderateUnit J →
        ComparableLogs (w.current J ∘ J.anchors.point) (θ.value ∘ center.block.clock ∘ clock₁ ∘ v) →
        StageWidth.hasRoom w (fun j => p.free (center.block.retention.free j)) →
        ∀ M order : ℕ, ∃ D : PrefixData J, ∀ accuracy : ℕ, Reached source fun E =>
          ∃ (C : Segment center.physical J E) (e : ℕ) (L : Layout C e center.count) (front : ℕ),
            C.WidthFront w front ∧
            MeasuredMember center.slot center.block center.pending center.references p (clock₁ ∘ v) w M
              (max order 2) accuracy D C L (center.block.changes.length + front) ∧
            L.RecordError (C.hitScale (w.current J ∘ J.anchors.point))
              (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy ∧
            List.Forall₂ (Shape.extended p.node p.free) center.block.shape
              ((C.changes.take (center.block.changes.length + front)).filterMap Change.shape))
    (geometry : ThicknessGeometry i δ B center refs plan clock θ clock₁) :
    CoarseFamily X i δ := by
  classical
  apply I.reached
  apply V.reached
  refine ⟨B,center.count,refs,plan,clock,passive,closed,quiet,late,last,references,initial,
    blockRoom,startRoom,?_⟩
  intro J p v hv admitted closedP w regular moderate comparable room M order
  obtain ⟨Y,K,A₀,G,data,pw,matched,U,q,v',u,hv',qadm,qclosed,ureg,umod,ucomp,uroom,lift⟩ :=
    geometry J p v hv admitted closedP w regular moderate comparable room M (max order 2)
  have orders : max (max (max order 2) 2 + 1) 2 = max (max order 2) 2 + 1 := by omega
  obtain ⟨fixed,members⟩ := lower U q v' hv' qadm qclosed u ureg umod ucomp uroom
    ((M+3)*(2*center.multiple)) (max (max order 2) 2 + 1)
  let base := max 1 (fixed.powers 0).availableSource + 1
  have largeBase : max 1 (fixed.powers 0).availableSource < 2*(4*base) := by omega
  let e₀ := Nat.card {j : Fin (U.n+U.k) // j ∉ range q.position}
  have choice : ∀ a : ℕ, ∃ (E : Endpoint source) (C : Segment center.physical U E)
      (L : Layout C e₀ center.count) (start : ℕ),
      MeasuredMember center.slot center.block center.pending center.references q (clock₁ ∘ v') u
        ((M+3)*(2*center.multiple)) (max (max order 2) 2+1) (2*(4*(a+base))) fixed C L start ∧
      L.RecordError (C.hitScale (u.current U ∘ U.anchors.point))
        (fun b j => U.anchors.point (U.indexAt E C.earlier b) (L.records j)) (2*(4*(a+base))) ∧
      List.Forall₂ (Shape.extended q.node q.free) center.block.shape
        ((C.changes.take start).filterMap Change.shape) := by
    intro a
    apply Reached.elim (members (2*(4*(a+base))))
    rintro E ⟨C,e,L,front,_,member,error,first⟩
    rw [orders] at member
    have count := member.exogenous_count
    subst count
    exact ⟨E,C,L,_,member,error,first⟩
  choose E C L start hm using choice
  obtain ⟨R,geom,sameMode,sameWidth,sameRetention⟩ :=
    lift e₀ fixed (fun a => 2*(4*(a+base))) E C L start (fun a => (hm a).1) (fun a => (hm a).2.2)
  have one : 1 ≤ max order 2 := le_trans (by norm_num) (le_max_right order 2)
  obtain ⟨D,produce⟩ := matched.measured_family calculus E C L R geom ureg largeBase (fun a => (hm a).1)
    (fun a => (hm a).2.1) sameMode sameWidth sameRetention one
  refine ⟨D,fun accuracy => ?_⟩
  apply Reached.elim (produce accuracy)
  rintro Z ⟨Q,M',member,first⟩
  exact Z.reached _ ⟨Q,e₀,M',0,Or.inl rfl,member,member.record_error_at_initial_along matched.aligned matched.start
    matched.initialClock,first⟩

#print axioms MeasuredMember.exogenous_count
#print axioms coarse_family_of_thickness_geometry

end Hilbert16.CleanRoom
