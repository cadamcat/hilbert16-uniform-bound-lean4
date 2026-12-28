import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftOpenSelect
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.TrackAmbientHit
/-! # The prescribed physical point of the ambient lift

The transverse coordinate is read at the corresponding original
anchor. The other coordinates come from the completed center hit.
Projection therefore gives all original inputs at the same index.
Source: `05-elimination.tex:233–245,383–400,425–435,1009–1012`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

theorem Retention.Starts.project_anchors {p : Retention X I} {s : ℕ → ℕ} (h : p.Starts s) :
    ∀ᶠ i in atTop, p.project (I.anchors.point i) = X.anchors.point (s i) := by
  rcases h with ⟨eq, same, clock⟩ | ⟨matched, _⟩
  · subst I
    rw [eq_of_heq same, clock]
    exact Eventually.of_forall fun i => Retention.identity_project X _
  · exact matched.1.2.1

namespace LiftRequest

variable (R : LiftRequest X I L)

theorem project_ambient_hit (hits : C.Hits) :
    ∀ᶠ i in atTop, R.retention.project (R.ambientHit i) =
      X.anchors.point (R.clock (R.referenceIndex i)) := by
  filter_upwards [R.referenceIndex_strictMono.tendsto_atTop.eventually
    R.starts.project_anchors] with i anchor
  have clock : R.clock (R.referenceIndex i) = X.indexAt Y R.center.2.2.2.1 (C.index i) :=
    R.aligned i
  have onSection := Endpoint.restrict_anchors R.center.2.2.2.1 R.center.2.2.2.2 (C.index i)
  funext j
  induction j using Fin.addCases with
  | left j =>
    obtain ⟨l, rfl⟩ := (finCongr R.center.1.symm).surjective j
    simp only [finCongr_apply]
    induction l using Fin.lastCases with
    | last =>
      rw [← anchor, Retention.project, Retention.project, Fin.append_left, Fin.append_left,
        R.ambientHit_ordinary, if_pos R.transverse_input]
    | cast l =>
      let u := Fin.cast R.center.1.symm l.castSucc
      have read := onSection (Fin.castAdd X.k u) (Fin.castAdd Y.k l) (.inl ⟨l.isLt, rfl⟩)
      have pos : Fin.cast R.augmented.1 (R.retention.ordinary u) =
          (C.retention.ordinary l).castSucc := Fin.ext (R.lower_inputs l)
      rw [clock, read, ← hits.exact_hit, Segment.input, Retention.project,
        Retention.project, Fin.append_left, Fin.append_left, ambientHit, Fin.append_left,
        pos, Fin.lastCases_castSucc]
      rfl
  | right j =>
    let l := Fin.cast R.center.2.1 j
    have read := onSection (Fin.natAdd X.n j) (Fin.natAdd Y.n l) (.inr (by
      have dim := R.center.1
      simp only [l, Fin.val_natAdd, Fin.val_cast]
      omega))
    have pos : Fin.cast R.augmented.2.1 (R.retention.free j) = C.retention.free l := by
      apply Fin.ext
      simpa only [l, Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast] using R.free_inputs l
    rw [clock, read, ← hits.exact_hit, Segment.input, Retention.project,
      Retention.project, Fin.append_right, Fin.append_right, ambientHit, Fin.append_right, pos]
    rfl

end LiftRequest

#print axioms Retention.Starts.project_anchors
#print axioms LiftRequest.project_ambient_hit

end Hilbert16.CleanRoom
