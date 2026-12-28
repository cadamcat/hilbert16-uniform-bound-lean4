import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
import Hilbert16.CleanRoom.Tools.KeepsFromReads
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The start room at the corrected hits

A calculation which keeps a room about its final anchors has the same room
about the start reading of its final anchors, the corrected hits: the start
reads the free inputs of the end exactly, the old free inputs are the same on
both charts, and the free domain of the end lies in that of the start.
Source: `05-elimination.tex:233–245,383–401,425–432,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A calculation which keeps a room about its final anchors has that room
about its corrected hits, read on its start. -/
theorem Segment.KeepsRoom.startRoom_at_hits {X I E : Endpoint source} {C : Segment X I E} {ρ : ℕ → ℝ}
    (h : C.KeepsRoom ρ) :
    ∃ (c : ℝ) (power : ℕ), 0 < c ∧ ∀ᶠ a in atTop, ∀ u : Space I.k,
      dist u (I.field.freeInput (C.atStart (E.anchors.point a))) < c * C.hitScale ρ a ^ power →
      (∀ j, u (I.oldFree j) = I.field.freeInput (C.atStart (E.anchors.point a)) (I.oldFree j)) →
      segment ℝ (fun j => I.field.freeInput (C.atStart (E.anchors.point a)) (C.retention.free j))
        (fun j => u (C.retention.free j)) ⊆ X.field.core.freeDomain →
      u ∈ I.field.core.freeDomain := by
  obtain ⟨c, power, hc, ev⟩ := h
  have hk : I.k = E.k := C.sameFree
  obtain ⟨hk', old⟩ := C.earlier.oldFree
  refine ⟨c, power, hc, ?_⟩
  filter_upwards [ev] with a ha u near fixed seg
  have read (j : Fin I.k) :
      I.field.freeInput (C.atStart (E.anchors.point a)) j =
        E.field.freeInput (E.anchors.point a) (Fin.cast hk j) :=
    C.earlier.read_free hk (E.anchors.point a) j
  let x : Space E.k := fun j => u (Fin.cast hk.symm j)
  have endFree : E.field.freeInput (E.anchors.point a) =
      fun j => I.field.freeInput (C.atStart (E.anchors.point a)) (Fin.cast hk.symm j) := by
    funext j
    rw [read, Fin.cast_cast, Fin.cast_eq_self]
  have hx : x ∈ E.field.core.freeDomain := by
    apply ha x
    · rw [endFree]
      change dist (fun j => u (Fin.cast hk.symm j))
        (fun j => I.field.freeInput (C.atStart (E.anchors.point a)) (Fin.cast hk.symm j)) < _
      rw [dist_comp_cast]
      exact near
    · intro j
      rw [← old j]
      change u (Fin.cast hk.symm (Fin.cast hk' (I.oldFree j))) =
        E.field.freeInput (E.anchors.point a) (Fin.cast hk' (I.oldFree j))
      rw [Fin.cast_cast, Fin.cast_eq_self, fixed j, read]
    · have left : (fun j => E.field.freeInput (E.anchors.point a) (C.oldFree j)) =
          fun j => I.field.freeInput (C.atStart (E.anchors.point a)) (C.retention.free j) := by
        funext j
        rw [read]
        rfl
      have right : (fun j => x (C.oldFree j)) = fun j => u (C.retention.free j) := by
        funext j
        change u (Fin.cast hk.symm (Fin.cast C.sameFree (C.retention.free j))) = _
        rw [Fin.cast_cast, Fin.cast_eq_self]
      rw [left, right]
      exact seg
  have back := C.earlier.free_mem hk hx
  convert back using 1
  funext j
  change u j = u (Fin.cast hk.symm (Fin.cast hk j))
  rw [Fin.cast_cast, Fin.cast_eq_self]

#print axioms Segment.KeepsRoom.startRoom_at_hits

end Hilbert16.CleanRoom
