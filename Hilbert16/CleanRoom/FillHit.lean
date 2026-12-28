import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # Placing a transported hit in the common independent coordinates

Keep the new ordinary inputs of a lifted anchor and replace the common
inputs by the center hit. Its displacement is bounded by the displacement
of the hit from the indexed center anchor. The original free inputs do
not move.
Source: `05-elimination.tex:233–245,387–400,425–435,1009–1010`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination


variable {T : Type} {m k n e : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I J D W : Endpoint source}

namespace CommonInputs

variable (p : CommonInputs J W e)

/-- Fill the common inputs of x with y. -/
def replaceCommon (x : Space (W.n + W.k)) (y : Space (J.n + J.k)) :=
  fill p.ordinary (Fin.cast p.free.symm) x y

theorem project_replaceCommon (x : Space (W.n + W.k)) (y : Space (J.n + J.k)) :
    p.project (p.replaceCommon x y) = y := by
  rw [project_eq_select]
  exact select_fill p.ordinary.injective (Fin.cast_injective _) x y

theorem replaceCommon_free (x : Space (W.n + W.k)) (y : Space (J.n + J.k)) (j : Fin W.k) :
    p.replaceCommon x y (Fin.natAdd W.n j) = y (Fin.natAdd J.n (Fin.cast p.free j)) := by
  have eq := congrFun (p.project_replaceCommon x y) (Fin.natAdd J.n (Fin.cast p.free j))
  simpa only [project, Fin.append_right, Fin.cast_cast, Fin.cast_eq_self] using eq

theorem dist_replaceCommon (x : Space (W.n + W.k)) (y : Space (J.n + J.k)) :
    dist (p.replaceCommon x y) x ≤ dist y (p.project x) := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun l => ?_
  rw [project_eq_select]
  unfold replaceCommon fill
  split_ifs with h
  · have d := dist_le_pi_dist y (select p.ordinary (Fin.cast p.free.symm) x) h.choose
    simpa only [select, coordinateSelector_apply, h.choose_spec] using d
  · rw [dist_self]
    exact dist_nonneg

variable (h : J.Earlier D) (time : ℕ → ℕ)

/-- Place the actual center input in the common coordinates. -/
def placedHit (i : ℕ) :=
  p.replaceCommon (W.anchors.point i) (J.inputAt D h (D.anchors.point (time i)))

theorem placedHit_tracks (ht : Tendsto time atTop atTop)
    (aligned : ∀ᶠ i in atTop, p.project (W.anchors.point i) =
      J.anchors.point (J.indexAt D h (time i))) :
    Tracks W.anchors.point W.b (p.placedHit h time) id := by
  refine Tracks.of_sub W.anchors.ordinary_converges ?_
  have sm := (h.tracks_anchors.tendsto_sub J.anchors.ordinary_converges).comp ht
  refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using sm.norm)
  filter_upwards [aligned] with i hi
  have d := p.dist_replaceCommon (W.anchors.point i) (J.inputAt D h (D.anchors.point (time i)))
  rw [hi, dist_eq_norm, dist_eq_norm] at d
  exact d

theorem placedHit_fixed (hIJ : I.Earlier J) (hIW : I.Earlier W)
    (aligned : ∀ᶠ i in atTop, p.project (W.anchors.point i) =
      J.anchors.point (J.indexAt D h (time i))) :
    ∀ᶠ i in atTop, ∀ j, p.placedHit h time i (Fin.natAdd W.n (W.oldFree j)) =
      W.anchors.point i (Fin.natAdd W.n (W.oldFree j)) := by
  obtain ⟨_, oldJ⟩ := hIJ.oldFree
  obtain ⟨_, oldW⟩ := hIW.oldFree
  have matchFree (j : Fin k) : Fin.cast p.free (W.oldFree j) = J.oldFree j := by
    rw [← oldJ j, ← oldW j, Fin.cast_cast]
  filter_upwards [aligned] with i hi j
  rw [placedHit, replaceCommon_free, matchFree, h.transported_fixed, ← hi]
  have e : Fin.cast p.free.symm (J.oldFree j) = W.oldFree j := by
    rw [← matchFree, Fin.cast_cast, Fin.cast_eq_self]
  rw [project, Fin.append_right, e]

end CommonInputs

#print axioms CommonInputs.project_replaceCommon
#print axioms CommonInputs.replaceCommon_free
#print axioms CommonInputs.dist_replaceCommon
#print axioms CommonInputs.placedHit_tracks
#print axioms CommonInputs.placedHit_fixed

end Hilbert16.CleanRoom
