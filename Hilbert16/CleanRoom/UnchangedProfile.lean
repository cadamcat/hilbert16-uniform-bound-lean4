import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.EmptyRecords
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SingleProfile
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UnchangedLayout
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The uniform profile without a coordinate replacement

A selection and restriction leave the physical coordinates and all
passive additions independent. The square is the identity. Its
available source power works at every intervening boundary, and
the same chart suffices at every record accuracy.
Source: `05-elimination.tex:636–673,682–705`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X J E : Endpoint source}
  {C : Segment X J E} {ρ : ℕ → ℝ}

def unchangedProfile (C : Segment X J E) (pw : ℕ) : PrefixData J :=
  C.singleProfile (fun _ => Powers.start pw) (fun _ => [])
    (fun _ => List.ofFn C.retention.extra)

theorem unchanged_controlled (calculus : Packages.FormulaPacketClosure source)
    (same : J.SameInputs E) (empty : C.shape = []) (hits : C.Hits)
    (full : C.noRestriction) (paid : C.chargesAtHits ρ)
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (units : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (power : 1 ≤ pw)
    (room : RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
      E.field.core.realDomain) (order : ℕ) :
    (C.unchangedLayout same empty).Controlled (C.unchangedProfile pw) ρ order none := by
  let L := C.unchangedLayout same empty
  let D := C.unchangedProfile pw
  have bounds : L.Bounds (C.hitScale ρ) order (Powers.start pw) none :=
    L.boundsAt_identity (time := id) (point := L.anchor) order
      (C.unchangedLayout_square same empty) (Eventually.of_forall (L.assemble_anchor hits)) room
  have agree : D.agrees C := C.singleProfile_agrees_of_sites _ _ _ (C.admitted_sites_of_calculus calculus)
  have generators : C.GeneratorsAt E ρ D := C.singleProfile_generators _ _ _ paid
  refine ⟨hits, ?_, List.ofFn_zero, rfl, bounds⟩
  refine L.prefix_of_active calculus.2.2.2 lim units agree full
    (Eventually.of_forall hits.fixed_inputs) generators power ⟨rfl, rfl, rfl⟩
    le_rfl List.ofFn_zero rfl bounds ?_
  intro j hj positive
  have le := (C.boundaries_mono hj.le).2
  rw [C.structuralIndex_last, empty, List.length_nil] at le
  exact False.elim (positive.not_ge le)

theorem regular_on_cut {U : Set (Space J.n)} {W : Set (Space J.k)}
    (same : J.SameInputs E) (empty : C.shape = []) (hits : C.Hits)
    (steps : C.changes = [.select, .narrow U W]) :
    (C.unchangedLayout same empty).Regular := by
  refine ⟨hits, ?_, ?_, ?_, Eventually.of_forall fun a => ?_⟩
  · intro l
    simp [steps]
  · intro j c hc
    have mem := List.mem_of_getElem? hc
    rw [steps] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> trivial
  · rw [steps]
    rfl
  · rw [C.unchangedLayout_square same empty, fderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩

#print axioms unchanged_controlled
#print axioms regular_on_cut

end Hilbert16.CleanRoom.Segment
