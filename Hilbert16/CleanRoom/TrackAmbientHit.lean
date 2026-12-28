import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixHitRoom
import Hilbert16.CleanRoom.ReferenceRoom
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The physical coordinate at the corrected center hit

Restore the physical coordinate of the reference anchor and use the
transported hit in all other slots. The resulting points track the
ambient anchors, with exactly the free inputs of the final hit. Hence
the power balls from the center layout are available at these points.
Source: `05-elimination.tex:389–400,425–435,495–506,1009–1010`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

theorem ambientHit_free (i : ℕ) (j : Fin I.k) :
    R.ambientHit i (Fin.natAdd I.n j) =
      I.inputAt D (R.augmented.2.2.2.1.trans C.earlier) (D.anchors.point i) (Fin.natAdd I.n j) := by
  obtain ⟨hk, flow⟩ := Endpoint.inputAt_free R.augmented.2.2.2.1
  have eq := flow (R.hit i) (Fin.cast hk j)
  simp only [Fin.cast_cast, Fin.cast_eq_self] at eq
  rw [Endpoint.inputAt_trans, Function.comp_apply, ambientHit, Fin.append_right]
  exact eq.symm

theorem ambientHit_ordinary (i : ℕ) (j : Fin I.n) :
    R.ambientHit i (Fin.castAdd I.k j) =
      if j.val = J.n then I.anchors.point (R.referenceIndex i) (Fin.castAdd I.k j)
      else I.inputAt D (R.augmented.2.2.2.1.trans C.earlier)
        (D.anchors.point i) (Fin.castAdd I.k j) := by
  obtain ⟨_, _, _, lower, _⟩ := Endpoint.restrict_inputAt R.augmented.2.2.2.1 R.augmented.2.2.2.2
  rw [ambientHit, Fin.append_left]
  by_cases hj : j.val = J.n
  · have eq : Fin.cast R.augmented.1 j = Fin.last J.n := Fin.ext hj
    rw [if_pos hj, eq, Fin.lastCases_last, physicalWidth]
    have same : Fin.cast R.augmented.1.symm (Fin.last J.n) = j := Fin.ext hj.symm
    rw [same]
  · have hn := R.augmented.1
    have lt : j.val < J.n := by omega
    let l := (⟨j.val, lt⟩ : Fin J.n)
    have eq : Fin.cast R.augmented.1 j = Fin.castSucc l := Fin.ext rfl
    rw [if_neg hj, eq, Fin.lastCases_castSucc, Endpoint.inputAt_trans, Function.comp_apply]
    exact (lower (R.hit i) (Fin.castAdd I.k j) (Fin.castAdd J.k l) (.inl ⟨lt, rfl⟩)).symm

/-- At the physical coordinate use the ambient anchor limit, and at
every other coordinate use the prefix map of the center history. -/
theorem ambientHit_tracks : Tracks I.anchors.point I.b R.ambientHit R.referenceIndex := by
  have hID := R.augmented.2.2.2.1.trans C.earlier
  have tr := hID.tracks_anchors
  rw [show R.referenceIndex = I.indexAt D hID from funext R.referenceIndex_eq]
  refine ⟨tr.1, tendsto_pi_nhds.mpr fun j => ?_, fun ε hε => ?_⟩
  · simp only [R.ambientHit_ordinary, R.referenceIndex_eq]
    by_cases hj : j.val = J.n
    · simp only [if_pos hj]
      exact tendsto_pi_nhds.mp (I.anchors.ordinary_converges.comp tr.1) j
    · simp only [if_neg hj]
      exact tendsto_pi_nhds.mp tr.2.1 j
  · filter_upwards [tr.2.2 ε hε] with i hi j
    rw [R.ambientHit_free]
    exact hi j

/-- The ambient room about the corrected hit, including centers with
adjustments of extra free inputs. -/
theorem ambientHit_room (hC : C.Hits) {ρ : ℕ → ℝ} {order : ℕ} {powers : Powers}
    {accuracy : Option ℕ} (bounds : L.Bounds ρ order powers accuracy)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) {pw : ℕ} (hpw : powers.availableSource ≤ pw) :
    RoomIn R.ambientHit ρ pw (frozenSlice (fun j => R.retention.free j) R.ambientHit)
      I.field.core.realDomain := by
  refine L.prefix_hit_room hC bounds unit (R.augmented.2.2.2.1.trans C.earlier)
    R.ambientHit_tracks.2.1 R.ambientHit_free _ ?_ hpw
  exact fun j => ⟨Fin.cast R.center.2.1.symm j, R.free_inputs j⟩

#print axioms ambientHit_free
#print axioms ambientHit_ordinary
#print axioms ambientHit_tracks
#print axioms ambientHit_room

end Hilbert16.CleanRoom.LiftRequest
