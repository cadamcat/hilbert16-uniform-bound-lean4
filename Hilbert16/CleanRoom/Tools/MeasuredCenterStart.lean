import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.MeasuredCenterNear
import Hilbert16.CleanRoom.Tools.MeasuredMemberNear
import Hilbert16.CleanRoom.Tools.OutputNear
/-! # Measured centers read at their start anchors

The measured center of a promotion lift with its record accuracy read at the
records of its own start anchors: the reading which the calibration of the
grouped request and the conditioned lift take. A measured member bounded near
its anchors is such a center. A measured center whose records are accurate
against the references of the start of the block at the clock of its start is
one too, since its records are the retained references of its start.
Source: `05-elimination.tex:636–673,818–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

variable {X I V J E : Endpoint source}

/-- The measured center of a promotion lift on a realization of the start of a
block, with its record accuracy at the records of its own start anchors.
Source: `05-elimination.tex:636–673,818–869,984–1015`. -/
def MeasuredCenterStart (i : Fin (X.d + 1)) (B : Segment X I V)
    (plan : List (PendingStep I.m I.k))
    (refs : Fin r ↪ Fin (I.n + I.k)) (p : Retention I J) (s : ℕ → ℕ)
    (w : StageWidth J) (M order accuracy : ℕ) (powers : Powers)
    (C : Segment X J E) (L : Layout C e r) (start : ℕ := B.changes.length) : Prop :=
  let ρ := w.current J ∘ J.anchors.point
  ∃ ok : L.Regular,
    KeepsActive B plan p s w C start ∧
    L.consumes ∧
    (∀ i, L.records i = p.position (refs i)) ∧
    (∀ j, j ∈ range L.exogenous ↔ j ∉ range p.position) ∧
    C.OutputNear (C.outputSlot i ok.1.slots) w M ∧
    C.Hits ∧ C.chargesAtHits ρ ∧
    L.Bounds (C.hitScale ρ) order powers (some accuracy) ∧
    L.ExogenousAnchorsKept ∧
    L.RecordError (C.hitScale ρ) (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy

/-- A measured member bounded near its anchors is a measured center read at its
start anchors, with the powers of its profile. -/
theorem MeasuredMemberNear.centerStart {i : Fin (X.d+1)} {B : Segment X I V}
    {plan : List (PendingStep I.m I.k)} {refs : Fin r ↪ Fin (I.n+I.k)} {p : Retention I J} {s : ℕ → ℕ}
    {w : StageWidth J} {M order accuracy : ℕ} {D : PrefixData J} {C : Segment X J E} {L : Layout C e r}
    {st : ℕ} (h : MeasuredMemberNear i B plan refs p s w M order accuracy D C L st)
    (positive : ∀ᶠ a in atTop, 0 ≤ C.hitScale (w.current J ∘ J.anchors.point) a) :
    MeasuredCenterStart i B plan refs p s w M order accuracy (D.powers D.shape.length) C L st := by
  obtain ⟨ok,keeps,consume,records,extra,field,controlled,kept,error⟩ := h
  exact ⟨ok,keeps,consume,records,extra,field,controlled.1,
    fun γ mem => controlled.2.1.moderate_at_hit positive γ mem,controlled.2.2.2.2,kept,error⟩

/-- A measured center whose records are accurate against the references of the
start of the block at the clock of a start of the realization is a measured
center read at its start anchors: its records are the retained references. -/
theorem MeasuredCenterNear.toStart {i : Fin (X.d+1)} {B : Segment X I V}
    {plan : List (PendingStep I.m I.k)} {refs : Fin r ↪ Fin (I.n+I.k)} {p : Retention I J} {s hit : ℕ → ℕ}
    {w : StageWidth J} {M order accuracy : ℕ} {powers : Powers} {C : Segment X J E} {L : Layout C e r}
    (h : MeasuredCenterNear i B plan refs p s hit w M order accuracy powers C L) (starts : p.Starts s)
    (startError : L.RecordError (C.hitScale (w.current J ∘ J.anchors.point))
      (fun a j => I.anchors.point (s (J.indexAt E C.earlier a)) (refs j)) accuracy) :
    MeasuredCenterStart i B plan refs p s w M order accuracy powers C L := by
  obtain ⟨ok,keeps,consume,records,extra,field,hits,charges,bounds,kept,_⟩ := h
  refine ⟨ok,keeps,consume,records,extra,field,hits,charges,bounds,kept,?_⟩
  obtain ⟨K,hK,err⟩ := startError
  refine ⟨K,hK,?_⟩
  filter_upwards [err, (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually starts.project_anchors]
    with a ha hp
  have same : (fun j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) =
      (fun j => I.anchors.point (s (J.indexAt E C.earlier a)) (refs j)) := by
    funext j
    rw [records j, ← hp, p.project_eq]
    exact (coordinateSelector_apply _ _ _).symm
  rw [same]
  exact ha

#print axioms MeasuredMemberNear.centerStart
#print axioms MeasuredCenterNear.toStart

end Hilbert16.CleanRoom
