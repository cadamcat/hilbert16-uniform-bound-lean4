import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # Reading the layout of a completed prefix

The same original free values center all the squares. This uses only
the retained free part of the final hit, so it also applies before a
transverse correction. The segment at each boundary is uniquely
determined by the full calculation.
Source: `05-elimination.tex:334–352,383–400,413–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  (C : Segment X I E)

theorem assemble_atBoundary (j : ℕ) (L : Layout (C.atBoundary j) e r) (a : ℕ)
    (fixed : ∀ i, C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
      X.anchors.point (C.index a) (Fin.natAdd X.n i)) :
    let Z := C.stage j
    let tail := C.stage_earlier j
    let q := C.hitAt Z tail a
    L.assemble (Z.indexAt E tail a) (fun l => q (L.perm (Fin.castAdd X.k l))) = q := by
  dsimp only
  funext l
  obtain ⟨l, rfl⟩ := L.perm.surjective l
  simp only [Layout.assemble, Equiv.symm_apply_apply]
  refine Fin.addCases (fun i => Fin.append_left _ _ _) (fun i => ?_) l
  rw [Fin.append_right, C.atBoundary_index, L.old]
  refine (fixed i).symm.trans ?_
  rw [← C.atBoundary_read j]
  obtain ⟨hk, flow⟩ := Endpoint.inputAt_free (C.earlier_stage j)
  simpa only [Fin.cast_cast, Fin.cast_eq_self, atStart, hitAt, oldFree, atBoundary] using
    flow (C.hitAt (C.stage j) (C.stage_earlier j) a) (Fin.cast hk (C.retention.free i))

theorem completed_iff_layout {D : PrefixData I} {ρ : ℕ → ℝ} {order : ℕ} (j : ℕ)
    (fixed : ∀ᶠ a in atTop, ∀ i,
      C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i)) :
    C.Completed j ρ order D ↔
      ∃ (e r : ℕ) (L : Layout (C.atBoundary j) e r),
        List.ofFn L.records = D.recordOrder (C.structuralIndex j) ∧
        List.ofFn L.exogenous = D.exogenousOrder (C.structuralIndex j) ∧
        L.forwardAt ((C.stage j).indexAt E (C.stage_earlier j))
          (fun a l => C.hitAt (C.stage j) (C.stage_earlier j) a (L.perm (Fin.castAdd X.k l)))
          (C.hitScale ρ) order (D.powers (C.structuralIndex j)) := by
  constructor
  · rintro ⟨B, tail, retain, clock, steps, _, e, r, L, _, records, extra, bounds⟩
    obtain rfl := C.atBoundary_unique j B retain clock steps
    exact ⟨e, r, L, records, extra, bounds⟩
  · rintro ⟨e, r, L, records, extra, bounds⟩
    obtain ⟨tail, through⟩ := C.through_atBoundary j
    exact ⟨C.atBoundary j, tail, rfl, rfl, rfl, through, e, r, L,
      fixed.mono (C.assemble_atBoundary j L), records, extra, bounds⟩

#print axioms assemble_atBoundary
#print axioms completed_iff_layout

end Hilbert16.CleanRoom.Segment
