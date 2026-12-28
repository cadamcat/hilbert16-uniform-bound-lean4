import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PassiveResidualLayout
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetestedRecordStores
/-! # The recorded layout with one fresh free input

The new residual is exogenous to the retained calculations. Its
free position stays independent through every old change, and
the stored ordinary records come from the common selection.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–249,818–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E J K D : Endpoint source} {B : Segment X I E} (L : Layout B 0 r)

/-- The extra free position is kept in every shape that does
not consume it as its own promotion residual. -/
theorem free_residual_trace {M K : ℕ} (cs : List (Change M K)) (j : Fin K)
    (fresh : ∀ {l : ℕ} {b : Space l} {p : Promotion l M K},
      Shape.promotion b p ∈ cs.filterMap Change.shape → p.residual ≠ .free j) :
    Change.preserves cs (.free j.val) (.free j.val) := by
  apply Change.preserves_of_each
  intro sh member
  cases sh with
  | affine => exact Or.inl ⟨j.val,rfl,rfl⟩
  | promotion b p =>
    refine ⟨trivial,?_,rfl⟩
    intro eq
    apply fresh member
    cases hx : p.residual with
    | bounded i => simp [InputPlace.residual,hx] at eq
    | free i =>
      have same : j.val = i.val := by simpa [InputPlace.residual,hx] using eq
      exact congrArg Residual.free (Fin.ext same.symm)
  | _ => exact ⟨trivial,rfl⟩

/-- The selected common member reads the old layout and adds one
free residual, retaining all stored ordinary outputs. -/
def on_retested_free_record_cut (C : Segment X J K) (S : Segment E K D)
    (p : Retention I J) (q : Retention E D) (dim : I.n = J.n)
    (j : Fin J.k) (j' : Fin D.k) (same : j.val = j'.val)
    (startFresh : j ∉ range p.free) (endFresh : j' ∉ range q.free)
    (startSize : J.n + J.k = I.n + I.k + 1) (endSize : D.n + D.k = E.n + E.k + 1)
    (positions : (C.extend S.suffix).retention.position = p.position ∘ B.retention.position)
    (oldFree : ∀ a, (C.extend S.suffix).oldFree a = q.free (B.oldFree a))
    (fresh : ∀ {l : ℕ} {b : Space l} {p : Promotion l J.m J.k},
      Shape.promotion b p ∈ (C.extend S.suffix).shape → p.residual ≠ .free j)
    (stored : B.earlier.StoresOrdinary) (hits : S.Hits)
    (reference : ∀ x ∈ D.field.core.realDomain,
      p.project ((C.extend S.suffix).atStart x) = B.atStart (S.input x)) : Layout (C.extend S.suffix) 1 r := by
  apply L.addPassive_of_stores p q (Fin.natAdd J.n j) (Fin.natAdd D.n j')
    ((Retention.position_free_not_range j).mpr startFresh) ((Retention.position_free_not_range j').mpr endFresh)
    startSize endSize positions oldFree
  · rw [InputPlace.ofIndex_right,InputPlace.ofIndex_right,← same]
    exact free_residual_trace (C.extend S.suffix).changes j fresh
  · exact B.retested_record_stores C S p dim stored hits reference

#print axioms free_residual_trace
#print axioms on_retested_free_record_cut

end Hilbert16.CleanRoom.Layout
