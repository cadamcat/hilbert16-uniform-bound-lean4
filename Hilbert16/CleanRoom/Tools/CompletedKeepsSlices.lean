import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The free slices of a replay at completed references

The actual references track the old anchors in the free inputs and
have exactly their original free coordinates. A cut replayed on these
references still keeps a smaller slice of one fixed radius.
Source: `05-elimination.tex:233–245,383–401,624–626`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U V E I J D : Endpoint source}

/-- When a cut is made at the pulled-back hits, it keeps a smaller slice
because the hits fix the original free coordinates and track the old anchors. -/
theorem FieldsAt.keepsSlicesAt (read : U.Earlier E) {s : ℕ → ℕ} (hs : StrictMono s)
    (fields : U.FieldsAt V (U.inputAt E read ∘ E.anchors.point ∘ s) (U.indexAt E read ∘ s))
    {i : Instruction} (cut : U.KeepsSlicesAt i) : V.KeepsSlicesAt i := by
  obtain ⟨B', H', rfl, free, points, _⟩ := fields
  intro O W eq
  have kept := cut O W eq
  obtain ⟨R, hR, late⟩ := kept
  have tracked := read.tracks_anchors
  have small : ∀ᶠ a in atTop, dist (U.field.freeInput (B'.point a))
      (U.field.freeInput (U.anchors.point (U.indexAt E read (s a)))) < R / 2 := by
    filter_upwards [hs.tendsto_atTop.eventually (tracked.2.2 _ (half_pos hR))] with a ha
    rw [points, dist_pi_lt_iff (half_pos hR)]
    intro j
    rw [Real.dist_eq]
    exact ha j
  refine ⟨R / 2, half_pos hR, ?_⟩
  filter_upwards [(tracked.1.comp hs.tendsto_atTop).eventually late, small] with a hKeep hsmall v hv
  apply hKeep
  refine ⟨hv.1, ?_, fun j => ?_⟩
  · exact (dist_triangle _ _ _).trans_lt ((add_lt_add hv.2.1 hsmall).trans_eq (add_halves _))
  · have eqOld := hv.2.2 j
    change v (H'.oldFree j) = U.field.freeInput (B'.point a) (H'.oldFree j) at eqOld
    rw [free] at eqOld
    rw [eqOld, points]
    exact read.transported_fixed (s a) j

/-- Replaying the suffix at the pulled-back hits preserves the slice condition
of the completed history, provided that the new start keeps its slices. -/
theorem Earlier.cutsKeepSlices_completed_suffix (newStart : J.Earlier D)
    (instructions : D.instructions = J.instructions ++ E.instructions.drop I.path.length)
    (stages : ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
      (E.atStep (I.path.length + j)).FieldsAt (D.atStep (J.path.length + j))
        ((E.atStep (I.path.length + j)).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s)
        ((E.atStep (I.path.length + j)).indexAt E (E.atStep_earlier _) ∘ s))
    (old : E.history.chain.cutsKeepSlices) (new : J.history.chain.cutsKeepSlices) :
    D.history.chain.cutsKeepSlices := by
  apply newStart.cutsKeepSlices_after new
  intro j ins ge h
  let l := j - J.path.length
  have jEq : j = J.path.length + l := by dsimp [l]; omega
  have len : J.instructions.length = J.path.length := List.length_map _
  have oldIns : E.instructions[I.path.length + l]? = some ins := by
    rw [instructions, List.getElem?_append_right (by omega), len, List.getElem?_drop] at h
    simpa only [l, Nat.add_comm] using h
  have lt : l < (E.instructions.drop I.path.length).length := by
    apply (List.getElem?_eq_some_iff.mp (by
      rw [List.getElem?_drop]
      exact oldIns : (E.instructions.drop I.path.length)[l]? = some ins)).choose
  obtain ⟨s, hs, reads⟩ := stages l lt.le
  have oldNext := E.atStep_earlier (I.path.length + l + 1)
  have oldKept := ((E.each_actual _ _ oldIns).cutsKeepSlices_before (oldNext.cutsKeepSlices_before old)).2
  rw [jEq]
  exact reads.keepsSlicesAt (E.atStep_earlier _) hs oldKept

#print axioms FieldsAt.keepsSlicesAt
#print axioms Earlier.cutsKeepSlices_completed_suffix

end Hilbert16.CleanRoom.Endpoint
