import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StableAdjustment
import Hilbert16.CleanRoom.StablePrefix
/-! # Exact inputs on the selected continuation

The image equations can be imposed on a tail. Reindexing before
the final adjustment makes them exact at every selected anchor.
The step changes neither the input functions nor the retained slots.
Source: `05-elimination.tex:35–48,184–200,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E O : Endpoint source}
  {ρ : ℕ → ℝ} {y : ℕ → Space (E.n + E.k)}

theorem exact_at_selection (V : Segment X I E)
    {B' : PacketRegimeWitness E.field.core} (H' : StageHistory source E.slots B')
    (S : Segment E E H'.endpoint) (s : ℕ → ℕ)
    (idx : E.indexAt H'.endpoint S.earlier = s) (inp : E.inputAt H'.endpoint S.earlier = id)
    (points : B'.point = y ∘ s)
    (eq : ∀ i, V.input (y (s i)) = X.anchors.point (V.index (s i))) :
    ∀ a, (V.extend S).input (H'.endpoint.anchors.point a) = X.anchors.point ((V.extend S).index a) := by
  intro a
  rw [V.extend_input, V.extend_index, idx]
  change V.input (E.inputAt H'.endpoint S.earlier (B'.point a)) = _
  rw [inp, points]
  exact eq a

theorem select_exact (V : Segment X I E)
    (move : PowerMove E.anchors.point y (V.hitScale ρ) pw)
    (fixed : ∀ᶠ i in atTop, y i ∈ frozenSlice V.oldFree E.anchors.point i)
    (room : RoomIn E.anchors.point (V.hitScale ρ) pw (frozenSlice V.oldFree E.anchors.point)
      E.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 < V.hitScale ρ i ∧ V.hitScale ρ i ≤ 1)
    (hit : ∀ᶠ i in atTop, V.input (y i) = X.anchors.point (V.index i)) :
    ∃ (s : ℕ → ℕ) (B' : PacketRegimeWitness E.field.core) (H' : StageHistory source E.slots B')
      (S : Segment E E H'.endpoint),
      StrictMono s ∧ B'.point = y ∘ s ∧ (S.retention = Retention.identity E ∧ S.clock = id) ∧ S.changes = [.select, .adjust] ∧
      E.indexAt H'.endpoint S.earlier = s ∧ E.inputAt H'.endpoint S.earlier = id ∧
      (∀ a, (V.extend S).input (H'.endpoint.anchors.point a) = X.anchors.point ((V.extend S).index a)) ∧
      RoomIn B'.point ((V.extend S).hitScale ρ) pw (frozenSlice V.oldFree B'.point)
        E.field.core.realDomain ∧
      ∀ {O : Endpoint source} (hk : I.k = O.k),
        O.StableThrough E (fun j => Fin.cast hk (V.retention.free j)) (V.hitScale ρ) pw →
        O.StableThrough H'.endpoint (fun j => Fin.cast hk (V.retention.free j))
          ((V.extend S).hitScale ρ) pw := by
  obtain ⟨s, B', H', S, hs, points, plain, ch, idx, inp, eq, stable, cut⟩ :=
    V.select_correction move fixed room unit hit
  refine ⟨s, B', H', S, hs, points, plain, ch, idx, inp,
    V.exact_at_selection H' S s idx inp points eq, ?_, ?_⟩
  · rw [hitScale, Endpoint.indexAt_trans V.earlier S.earlier, idx]
    exact cut
  · intro O hk prior
    rw [hitScale, Endpoint.indexAt_trans V.earlier S.earlier]
    have dim := hk.symm.trans V.sameFree
    intro U start last hU
    exact prior.trans S.earlier dim (by rw [idx]; exact stable) room unit start last hU

#print axioms exact_at_selection
#print axioms select_exact

end Hilbert16.CleanRoom.Segment
