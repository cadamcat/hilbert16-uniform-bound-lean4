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
import Hilbert16.CleanRoom.Tools.BoundedCompositeBlock
import Hilbert16.CleanRoom.Tools.BoundedCompositeFamily
import Hilbert16.CleanRoom.Tools.CenterRecordAtInitial
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.CoarseFamilyThicknessGlue
import Hilbert16.CleanRoom.Tools.CompositeMembersAcross
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.FrontStoreAllow
import Hilbert16.CleanRoom.Tools.FrontStoreAnchor
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.StoredThicknessMeasurements
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The stored thickness family across the added free inputs

The lower family fixes its room power before the record request. The stored
prefix, selected zero section and replay give the higher family with the
same order of choices. Source: `05-elimination.tex:636–673,870–1036`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

variable {source : RootCertificate P A}

set_option maxHeartbeats 6000000 in
/-- Compose the stored thickness geometry with the measured lower family. -/
theorem coarse_family_of_stored_geometry_onSlices
    (calculus : Packages.FormulaPacketClosure source) {X I V : Endpoint source} (i : Fin (X.d+1)) (δ : NumericalWidth)
    (B : Segment X I V) (center : ActiveCenter source) (refs : Fin center.count ↪ Fin (I.n+I.k))
    (plan : List (PendingStep I.m I.k)) (clock : ℕ → ℕ) (θ : NumericalWidth) (clock₁ : ℕ → ℕ)
    (cuts : X.history.chain.cutsKeepSlices) (block : B.CoarseBlock δ clock) (references : References B refs)
    (lower : ∀ (J : Endpoint source) (p : Retention center.augmented J) (v : ℕ → ℕ), StrictMono v →
      p.Admitted (clock₁ ∘ v) → p.ClosedThroughFront (flag := .allow) (clock₁ ∘ v) false → p.Anchored →
      ∀ w : StageWidth J, w.Regular J → w.moderateUnit J →
        ComparableLogs (w.current J ∘ J.anchors.point) (θ.value ∘ center.block.clock ∘ clock₁ ∘ v) →
        StageWidth.hasRoom w J.oldFree →
        CoarseMembersAcross center.slot center.block center.references center.pending clock₁ p v w)
    (geometry : ThicknessGeometryOn (flag := .allow) i δ B center refs plan clock θ clock₁ X.oldFree center.physical.oldFree) :
    CoarseFamilyAcross X i δ := by
  classical
  apply I.reached
  apply V.reached
  refine ⟨B,center.count,refs,plan,clock,block,references,?_⟩
  intro J p v hv admitted closedP anchored w regular moderate comparable room M order
  have roomIn : StageWidth.hasRoom w (fun j => p.free (B.retention.free (X.oldFree j))) := by
    simpa only [B.retention.oldFree, p.oldFree] using room
  obtain ⟨Y,K,A₀,G,data,pw,matched,U,q,v',u,hv',qadm,qclosed,qAnchor,ureg,umod,ucomp,uroom,slices,lift⟩ :=
    geometry J p v hv admitted closedP anchored w regular moderate comparable roomIn M (max order 2)
  have belowRoom : StageWidth.hasRoom u U.oldFree := by
    simpa only [center.block.retention.oldFree, q.oldFree] using uroom
  have orders : max (max (max order 2) 2 + 1) 2 = max (max order 2) 2 + 1 := by omega
  obtain ⟨fixed,π₀,members⟩ := lower U q v' hv' qadm qclosed qAnchor u ureg umod ucomp belowRoom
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
        ((C.changes.take start).filterMap Change.shape) ∧
      L.RoomAcrossAdded (C.hitScale (u.current U ∘ U.anchors.point)) π₀ ∧
      L.RecordsAcrossAdded (C.hitScale (u.current U ∘ U.anchors.point)) π₀ (2*(4*(a+base))) ∧
      RoomIn E.anchors.point (fun _ => 1) 0 (frozenSlice E.oldFree E.anchors.point) E.field.core.realDomain := by
    intro a
    apply Reached.elim (members (2*(4*(a+base))))
    rintro E ⟨C,e,L,front,_,member,error,first,room,records,fixedRoom⟩
    rw [orders] at member
    have count := member.exogenous_count
    subst count
    exact ⟨E,C,L,_,member,error,first,room,records,fixedRoom⟩
  choose E C L start hm using choice
  obtain ⟨R,geom,sameMode,sameWidth,sameRetention⟩ :=
    lift e₀ fixed (fun a => 2*(4*(a+base))) E C L start (fun a => (hm a).1) (fun a => (hm a).2.2.1)
  have one : 1 ≤ max order 2 := le_trans (by norm_num) (le_max_right order 2)
  obtain ⟨D,π,produce⟩ := thicknessMeasurementsOnSlices source (order := max order 2) calculus matched (slices cuts).1 (slices cuts).2 E C L R geom ureg largeBase
    (fun a => (hm a).1) (fun a => (hm a).2.1) (fun a => (hm a).2.2.2.2.2)
    sameMode sameWidth sameRetention one π₀ (fun a => ⟨(hm a).2.2.2.1, (hm a).2.2.2.2.1⟩)
  refine ⟨D,π,fun accuracy => ?_⟩
  apply Reached.elim (produce accuracy)
  rintro Z ⟨Q,M',member,first,room,records,fixedRoom⟩
  exact Z.reached _ ⟨Q,e₀,M',0,Or.inl rfl,member,member.record_error_at_initial_along matched.aligned matched.start
    matched.initialClock,first,room,records,fixedRoom⟩

#print axioms coarse_family_of_stored_geometry_onSlices

end Hilbert16.CleanRoom
