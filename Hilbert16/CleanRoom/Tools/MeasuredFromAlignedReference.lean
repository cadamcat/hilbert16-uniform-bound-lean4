import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.EmptyRecords
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.CenterRecordAtInitial
import Hilbert16.CleanRoom.Tools.KeptExogenousReferences
/-! # The measured member at its aligned completed references

An actual member on a matched chart has the same root indices as
the completed active block. The completed references are already
its initial reference inputs. Thus accuracy at the selected initial
record tuple gives the required measured-record error exactly.
Source: `05-elimination.tex:636–673,838–845,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e count : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V J E : Endpoint source} {i : Fin (X.d+1)}
  {B : Segment X I V} {refs : Fin count ↪ Fin (I.n+I.k)} {plan : List (PendingStep I.m I.k)}
  {p : Retention I J} {s : ℕ → ℕ} {w : StageWidth J}
  {D : PrefixData J} {C : Segment X J E} {L : Layout C e count} {M order accuracy : ℕ}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected old and final root indices agree, and the record
values of the actual completed block are the retained initial
reference values of the new member. -/
theorem KeepsActive.aligned_reference (keeps : KeepsActive B plan p s w C)
    (aligned : ∀ v' : ℕ → ℕ, s = I.indexAt V B.earlier ∘ v' → I.AnchorsKeptAlong V B.earlier v') (start : p.Starts s)
    (v : ℕ → ℕ) (hv : StrictMono v) (clock : s = I.indexAt V B.earlier ∘ v)
    (records : ∀ i, L.records i = p.position (refs i)) :
    ∃ (q : ℕ → ℕ), StrictMono q ∧ (∀ᶠ a in atTop, V.index (q a) = E.index a) ∧
      ∀ᶠ a in atTop, (fun j => I.inputAt V B.earlier (V.anchors.point (q a)) (refs j)) =
        (fun j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) := by
  let q := v ∘ J.indexAt E C.earlier
  have hq := hv.comp (Endpoint.indexAt_strictMono C.earlier)
  have clockEq (a : ℕ) : I.indexAt V B.earlier (q a) = s (J.indexAt E C.earlier a) := by rw [clock]; rfl
  have time : ∀ᶠ a in atTop, V.index (q a) = E.index a := by
    filter_upwards [hq.tendsto_atTop.eventually B.reference_clock,C.reference_clock] with a old new
    change X.index (B.clock (I.indexAt V B.earlier (q a))) = V.index (q a) at old
    change X.index (C.clock (J.indexAt E C.earlier a)) = E.index a at new
    rw [keeps.1,Function.comp_apply] at new
    rw [clockEq] at old
    exact old.symm.trans new
  refine ⟨q,hq,time,?_⟩
  have alq : ∀ᶠ a in atTop, I.inputAt V B.earlier (V.anchors.point (q a)) =
      I.anchors.point (I.indexAt V B.earlier (q a)) :=
    (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually (aligned v clock)
  filter_upwards [alq,(Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually start.project_anchors]
    with a old initial
  funext j
  rw [old,clockEq,records]
  have read := congrFun initial (refs j)
  rw [p.project_eq] at read
  exact read.symm

/-- Supply the measured member from actual field bounds, controls,
consumption, and the record error on the selected initial chart. -/
theorem measured_member_of_aligned_reference
    (valid : L.Regular) (keeps : KeepsActive B plan p s w C) (consumes : L.consumes)
    (aligned : ∀ v' : ℕ → ℕ, s = I.indexAt V B.earlier ∘ v' → I.AnchorsKeptAlong V B.earlier v') (start : p.Starts s)
    (v : ℕ → ℕ) (hv : StrictMono v) (clock : s = I.indexAt V B.earlier ∘ v)
    (records : ∀ i, L.records i = p.position (refs i))
    (extra : ∀ j, j ∈ range L.exogenous ↔ j ∉ range p.position)
    (field : ∀ x ∈ E.field.core.realDomain,
      let r := w.current J (C.atStart x)
      0 < r ∧ |(E.slots (C.outputSlot i valid.1.slots)).value x| ≤ r ^ M)
    (controlled : L.Controlled D (w.current J ∘ J.anchors.point) order (some accuracy))
    (exogenous : L.ExogenousAnchorsKept)
    (error : L.RecordError (C.hitScale (w.current J ∘ J.anchors.point))
      (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy) :
    MeasuredMember i B plan refs p s w M order accuracy D C L := by
  obtain ⟨q,hq,time,equal⟩ := keeps.aligned_reference aligned start v hv clock records
  obtain ⟨K,hK,bound⟩ := error
  refine ⟨valid,keeps,consumes,records,extra,field,controlled,exogenous,q,time,K,hK,?_⟩
  filter_upwards [bound,equal] with a hb he
  rwa [he]

#print axioms KeepsActive.aligned_reference
#print axioms measured_member_of_aligned_reference

end Hilbert16.CleanRoom
