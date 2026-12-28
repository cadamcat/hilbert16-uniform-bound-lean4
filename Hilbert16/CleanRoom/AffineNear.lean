import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrozenFree
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryPullback
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveSteps
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.ReorderNear
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
/-! # Comparisons through an affine change of the ordinary inputs

An affine change reads the inputs through a fixed affine map, so every
coordinate of its input map grows with no loss. Rooms and comparisons on
the frozen balls about the anchors pass to the chart after the move,
read through its input map.
Source: `05-elimination.tex:254–262,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A₀ : PacketRegimeWitness P.core}
  {source : RootCertificate P A₀}

namespace StageHistory

variable {Tag : Type} {M K D N : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (D + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- An affine change of the ordinary inputs carries the rooms and the
comparisons about the anchors to the chart after the move, read through
its affine input map. -/
theorem affine_near (changes : H.OrdinaryChanges) (c' : Space N) (L : Space N ≃L[ℝ] Space N) :
    ∃ (Y' : Fin (D + 1) → RealPacketField Tag G N c')
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (S : Segment H.endpoint H.endpoint H'.endpoint),
      S.retention = Retention.identity H.endpoint ∧ S.Plain ∧
      S.changes = [.affine c c' L] ∧
      H.endpoint.indexAt H'.endpoint S.earlier = id ∧
      H.endpoint.inputAt H'.endpoint S.earlier = affinePacketInput K c c' L ∧
      H.endpoint.AnchorsKept H'.endpoint S.earlier ∧
      (∀ i, ∀ x ∈ (Y' i).core.realDomain,
        affinePacketInput K c c' L x ∈ (Y i).core.realDomain ∧
        (Y' i).value x = (Y i).value (affinePacketInput K c c' L x)) ∧
      (∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn B.point ρ pw (frozenSlice free B.point) (Y 0).core.realDomain →
        RoomIn B'.point ρ pw (frozenSlice free B'.point) (Y' 0).core.realDomain) ∧
      ∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw order accuracy : ℕ)
        (f g : Space (N + K) → ℝ), 1 ≤ order →
        (∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1) →
        NearIn B.point ρ pw (frozenSlice free B.point) order accuracy (fun _ => f) (fun _ => g) →
        NearIn B'.point ρ pw (frozenSlice free B'.point) order accuracy
          (fun _ x => f (affinePacketInput K c c' L x))
          (fun _ x => g (affinePacketInput K c c' L x)) := by
  obtain ⟨ok, points⟩ := H.affine_step changes c' L
  let Mv := Move.affine c c' L
  have expands : H.endpoint.instructions ++ (Change.affine c c' L : Change M K).instructions =
      (H.move Mv ok points).endpoint.instructions := by
    rw [H.move_instructions Mv ok points]
    rfl
  let S := Segment.single (H.move_earlier Mv ok points) rfl rfl _ expands
  have idx := H.move_indexAt Mv ok points S.earlier
  have inp : H.endpoint.inputAt (H.move Mv ok points).endpoint S.earlier =
      affinePacketInput K c c' L :=
    H.move_inputAt Mv ok points S.earlier
  have inv : ∀ a, Mv.input K (Mv.sample K B.point a) = B.point a :=
    Move.input_sample_affine _ _ _ B.point
  have kept := H.move_anchorsKept Mv ok points inv S.earlier
  refine ⟨_, _, H.move Mv ok points, S, rfl, Segment.single_plain _ _ _ _ _, rfl, idx, inp, kept,
    fun i x hx => Move.actual (M := Mv) (Y := Y) ok i hx, ?_, ?_⟩
  · intro k' free ρ pw unit room
    have into := Endpoint.frozen_into_of S.earlier kept free free (fun _ => rfl)
    refine H.roomIn_move Mv ok points inv room (into.mono fun i hi y hy => ?_) unit
    have e := hi y hy
    rw [inp, idx] at e
    exact e
  · intro k' free ρ pw order accuracy f g one unit near
    have grow : ∀ l, GrowDIn (H.move Mv ok points).endpoint.anchors.point
        (ρ ∘ H.endpoint.indexAt (H.move Mv ok points).endpoint S.earlier) pw
        (frozenSlice free (H.move Mv ok points).endpoint.anchors.point) order 0
        (fun _ x => H.endpoint.inputAt (H.move Mv ok points).endpoint S.earlier x l) := by
      intro l
      rw [inp]
      exact GrowDIn.affine_coord _ _ _ l
    have pulled := NearIn.pullback S.earlier kept near grow one (frozenSlice_convex _ _)
      (Eventually.of_forall fun i => frozenSlice_anchor _ _ i)
      (Endpoint.frozen_into_of S.earlier kept free free (fun _ => rfl)) le_rfl unit
    rw [idx, inp] at pulled
    exact pulled

end StageHistory

#print axioms StageHistory.affine_near

end Hilbert16.CleanRoom
