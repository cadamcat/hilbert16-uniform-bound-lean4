import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
/-! # Selecting and correcting a sequence of anchors

If a sequence tracks the chart anchors in the real domain and keeps
every original free input, it gives the anchors of a continuation after
a subsequence and an adjustment. These two steps change no chart input
and introduce no new slot.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:43–48,387–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

namespace StageHistory

variable (H : StageHistory source Y B)

/-- The selected stage is the penultimate stage, and the adjustment
preserves the input map and the selected indices. -/
theorem select_adjustment_path {x : ℕ → Space (n + k)} (track : Tracks B.point b x id)
    {p : ℕ → Prop} (condition : ∀ᶠ i in atTop, p i)
    (inside : ∀ᶠ i in atTop, x i ∈ (Y 0).core.realDomain)
    (fixed : ∀ᶠ i in atTop, ∀ j, x i (Fin.natAdd n (H.oldFree j)) =
      B.point i (Fin.natAdd n (H.oldFree j))) :
    ∃ (s : ℕ → ℕ) (B' : PacketRegimeWitness (Y 0).core) (H' : StageHistory source Y B')
      (S : Segment H.endpoint H.endpoint H'.endpoint),
      StrictMono s ∧ B'.point = x ∘ s ∧ (S.retention = Retention.identity H.endpoint ∧ S.clock = id) ∧ S.changes = [.select, .adjust] ∧
      H.endpoint.indexAt H'.endpoint S.earlier = s ∧ H.endpoint.inputAt H'.endpoint S.earlier = id ∧
      (∀ i, p (s i)) ∧ ∀ hs : StrictMono s,
        let G := (H.subsequence s hs).endpoint
        ∃ g : G.Earlier H'.endpoint, H'.endpoint.instructions = G.instructions ++ [.adjust] ∧
          G.inputAt H'.endpoint g = id ∧ G.indexAt H'.endpoint g = id := by
  obtain ⟨s, hs, reg, keep⟩ := track.select_regime inside (fixed.and condition)
  let G := H.subsequence s hs
  let δ (i : ℕ) := x (s i) - B.point (s i)
  have small : Tendsto δ atTop (𝓝 0) := (track.tendsto_sub B.ordinary_converges).comp hs.tendsto_atTop
  have same (i : ℕ) (j : Fin k₀) : δ i (Fin.natAdd n (G.oldFree j)) = 0 :=
    sub_eq_zero.mpr ((keep i).1 j)
  have eq : (fun i => (reindex B s hs).point i + δ i) = x ∘ s := by
    funext i
    change B.point (s i) + (x (s i) - B.point (s i)) = x (s i)
    abel
  have ok : RegimeAt (Y 0).core (fun i => (reindex B s hs).point i + δ i) := eq.symm ▸ reg
  let H' := G.adjust δ small same ok
  have h := H.subsequence_earlier s hs
  have g := G.adjust_earlier δ small same ok
  have last := (Endpoint.at_last_step (D := G.endpoint) (E := H'.endpoint)
    (i := .adjust) (f := id) (s := id) rfl).choose_spec
  let V := Segment.single h rfl rfl .select (H.subsequence_instructions s hs).symm
  let W := Segment.single g rfl rfl .adjust (G.adjust_instructions δ small same ok).symm
  refine ⟨s, ok.choose, H', V.extend W, hs, ok.choose_spec.trans eq, ⟨rfl, rfl⟩, rfl, ?_, ?_, fun i => (keep i).2, ?_⟩
  · rw [Endpoint.indexAt_trans h g, H.subsequence_indexAt s hs h, last.2]
    rfl
  · rw [Endpoint.inputAt_trans h g, H.subsequence_inputAt s hs h, last.1]
    rfl
  · exact fun _ => ⟨g, G.adjust_instructions δ small same ok, last⟩

/-- A tracking sequence gives an actual continuation with the identity
input map, at the selected original indices. -/
theorem select_adjustment {x : ℕ → Space (n + k)} (track : Tracks B.point b x id)
    (inside : ∀ᶠ i in atTop, x i ∈ (Y 0).core.realDomain)
    (fixed : ∀ᶠ i in atTop, ∀ j, x i (Fin.natAdd n (H.oldFree j)) =
      B.point i (Fin.natAdd n (H.oldFree j))) :
    ∃ (s : ℕ → ℕ) (B' : PacketRegimeWitness (Y 0).core) (H' : StageHistory source Y B')
      (S : Segment H.endpoint H.endpoint H'.endpoint),
      StrictMono s ∧ B'.point = x ∘ s ∧ (S.retention = Retention.identity H.endpoint ∧ S.clock = id) ∧ S.changes = [.select, .adjust] ∧
      H.endpoint.indexAt H'.endpoint S.earlier = s ∧ H.endpoint.inputAt H'.endpoint S.earlier = id := by
  obtain ⟨s, B', H', S, hs, points, plain, ch, idx, inp, _⟩ :=
    H.select_adjustment_path track (Eventually.of_forall fun _ => True.intro) inside fixed
  exact ⟨s, B', H', S, hs, points, plain, ch, idx, inp⟩

end StageHistory

#print axioms StageHistory.select_adjustment_path
#print axioms StageHistory.select_adjustment

end Hilbert16.CleanRoom
