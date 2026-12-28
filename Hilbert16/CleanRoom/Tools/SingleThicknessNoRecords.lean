import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.EmptyRecords
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.SingleThicknessAssembly
import Hilbert16.CleanRoom.WidthScale
/-! # One thickness has no record accuracy loss

After the fixed controlled member is constructed, its absence of
consumed records means that the same member suffices for every
record accuracy. The reference clock still agrees with the completed
active block. Source: `05-elimination.tex:636–685,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X W J E : Endpoint source}
  {B : Segment X X W} {C : Segment X J E} {e : ℕ}
  {L : Layout B 0 0} {N : Layout C e 0} {p : Retention X J}
  {s v : ℕ → ℕ} {w : StageWidth J} {D : PrefixData J}

/-- The measured member with no records is paid by the controlled
member at the fixed powers, including its actual reference clock. -/
theorem single_thickness_no_records (i : Fin (X.d+1)) (M order : ℕ)
    (plain : B.Plain) (clock : s = X.indexAt W B.earlier ∘ v)
    (reg : w.Regular J) (valid : N.Regular)
    (keeps : KeepsActive B [.thickness] p s w C)
    (field : ∀ x ∈ E.field.core.realDomain,
      let r := w.current J (C.atStart x)
      0 < r ∧ |(E.slots (C.outputSlot i valid.1.slots)).value x| ≤ r ^ M)
    (controlled : N.Controlled D (w.current J ∘ J.anchors.point) order none)
    (kept : N.ExogenousAnchorsKept) (pending : PendingFloor C w B.changes.length) :
    ∀ accuracy : ℕ, MeasuredMember i B [.thickness] L.records p s w M order accuracy D C N ∧
      PendingFloor C w B.changes.length := by
  intro accuracy
  let q := v ∘ J.indexAt E C.earlier
  have pos : ∀ᶠ a in atTop, 0 ≤ C.hitScale (w.current J ∘ J.anchors.point) a :=
    (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually
      (reg.vanishes.1.mono fun _ h => h.le)
  have retainedPosition : C.retention.position = p.position := by
    funext j
    induction j using Fin.addCases with
    | left j =>
      simp only [Retention.position,Fin.addCases_left]
      rw [keeps.2.2.2.1 j,plain.1]
      rfl
    | right j =>
      simp only [Retention.position,Fin.addCases_right]
      rw [keeps.2.2.1 j,plain.1]
      rfl
  have extra (j : Fin (J.n+J.k)) : j ∈ range N.exogenous ↔ j ∉ range p.position := by
    rw [← retainedPosition, ← N.added]
    constructor
    · exact Or.inr
    · rintro (⟨j,_⟩ | he)
      · exact Fin.elim0 j
      · exact he
  have matched : ∀ᶠ a in atTop, W.index (q a) = E.index a := by
    filter_upwards [C.reference_clock] with a ha
    rw [B.earlier.index_eq]
    change X.index (X.indexAt W B.earlier (v (J.indexAt E C.earlier a))) = _
    unfold Segment.index at ha
    rw [keeps.1,plain.2,Function.id_comp,clock] at ha
    exact ha
  refine ⟨⟨valid,keeps,N.consumes_empty,fun j => Fin.elim0 j,extra,field,
      controlled.empty_records pos accuracy,kept,q,matched,N.recordError_empty pos _ accuracy⟩,pending⟩

#print axioms single_thickness_no_records

end Hilbert16.CleanRoom.InductionCases
