import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.CarriedTools
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FillHit
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PowerMovePrefix
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectAdjustment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableSlice
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # Selecting the corrected physical hits

After the inverse calculation the proposed points lie in the same cut
power ball as the independent anchors. They determine an actual
continuation of the history, with the old free inputs unchanged, and
the previously proved estimates persist at the selected indices.
Source: `05-elimination.tex:184–200,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N n k r pw : ℕ} {a x : ℕ → Space N} {ρ : ℕ → ℝ}

theorem PowerMove.sub_tendsto (move : PowerMove a x ρ pw)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    Tendsto (fun i => x i - a i) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [move ε hε, unit] with i hi hu
  rw [dist_zero_right, ← dist_eq_norm]
  exact hi.trans_le (mul_le_of_le_one_right hε.le (pow_le_one₀ hu.1.le hu.2))

namespace Segment

variable {Tag : Type} {m : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  (V : Segment X I E)

theorem retained_original (j : Fin k) : V.oldFree (X.oldFree j) = E.oldFree j := by
  obtain ⟨_, eq⟩ := V.earlier.oldFree
  rw [oldFree, V.retention.oldFree]
  exact eq j

set_option maxHeartbeats 1500000 in
theorem select_correction {y : ℕ → Space (E.n + E.k)}
    (move : PowerMove E.anchors.point y ρ pw)
    (fixed : ∀ᶠ i in atTop, y i ∈ frozenSlice V.oldFree E.anchors.point i)
    (room : RoomIn E.anchors.point ρ pw (frozenSlice V.oldFree E.anchors.point)
      E.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    {p : ℕ → Prop} (condition : ∀ᶠ i in atTop, p i) :
    ∃ (s : ℕ → ℕ) (B' : PacketRegimeWitness E.field.core) (H' : StageHistory source E.slots B')
      (S : Segment E E H'.endpoint),
      StrictMono s ∧ B'.point = y ∘ s ∧ (S.retention = Retention.identity E ∧ S.clock = id) ∧ S.changes = [.select, .adjust] ∧
      E.indexAt H'.endpoint S.earlier = s ∧ E.inputAt H'.endpoint S.earlier = id ∧
      (∀ i, p (s i)) ∧
      E.StableThrough H'.endpoint V.oldFree (ρ ∘ s) pw ∧
      RoomIn B'.point (ρ ∘ s) pw (frozenSlice V.oldFree B'.point) E.field.core.realDomain := by
  have track := Tracks.of_sub E.anchors.ordinary_converges (move.sub_tendsto unit)
  have cut := move.room fixed room
  have inside := cut.centers (frozenSlice_anchor _ _) (unit.mono fun _ h => h.1)
  have orig : ∀ᶠ i in atTop, ∀ j, y i (Fin.natAdd E.n (E.oldFree j)) =
      E.anchors.point i (Fin.natAdd E.n (E.oldFree j)) := by
    filter_upwards [fixed] with i hi j
    rw [← V.retained_original j]
    exact hi _
  obtain ⟨s, B', H', S, hs, points, plain, ch, idx, inp, kept, steps⟩ :=
    E.history.select_adjustment_path track condition inside orig
  refine ⟨s, B', H', S, hs, points, plain, ch, idx, inp, kept, ?_, ?_⟩
  · let G := (E.history.subsequence s hs).endpoint
    have h := E.history.subsequence_earlier s hs
    obtain ⟨g, step, read, clock⟩ := steps hs
    have same : E.history.endpoint.AnchorsKept G h := by
      unfold Endpoint.AnchorsKept
      rw [E.history.subsequence_inputAt s hs h, E.history.subsequence_indexAt s hs h]
      exact Eventually.of_forall fun _ => rfl
    have pos := hs.tendsto_atTop.eventually (unit.mono fun _ h => h.1)
    have first : E.StableThrough G V.oldFree (ρ ∘ s) pw :=
      Endpoint.StableThrough.single (Endpoint.Earlier.Stable.of_kept same pos)
        (Endpoint.one_step_length (E.history.subsequence_instructions s hs)).le pos
    have second : g.Stable V.oldFree (ρ ∘ s) pw := by
      unfold Endpoint.Earlier.Stable Endpoint.Earlier.Small
      rw [clock, read]
      change PowerMove (E.anchors.point ∘ s) B'.point (ρ ∘ s) pw ∧
        ∀ᶠ i in atTop, B'.point i ∈ frozenSlice V.oldFree E.anchors.point (s i)
      rw [points]
      exact ⟨move.reindex hs.tendsto_atTop, hs.tendsto_atTop.eventually fixed⟩
    have all : G.StableThrough H'.endpoint V.oldFree (ρ ∘ s) pw :=
      Endpoint.StableThrough.single second (Endpoint.one_step_length step).le pos
    have later : E.StableThrough H'.endpoint V.oldFree ((ρ ∘ s) ∘ G.indexAt H'.endpoint g) pw :=
      first.trans g rfl (by rw [clock]; exact all)
        (room.comp hs.tendsto_atTop) (hs.tendsto_atTop.eventually unit)
    rw [clock] at later
    intro U start last dim
    exact later start last dim
  · rw [points]
    exact cut.comp hs.tendsto_atTop

end Segment

#print axioms PowerMove.sub_tendsto
#print axioms Segment.retained_original
#print axioms Segment.select_correction

end Hilbert16.CleanRoom
