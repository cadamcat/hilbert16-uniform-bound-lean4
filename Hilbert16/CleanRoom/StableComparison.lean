import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.FrozenSegment
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PowerMovePrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedComparison
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableSlice
/-! # Independent tests at corrected points

Transport an independent comparison and its admitted ball to the
actual image of the final hit. Begin at the placed reference point
so that no estimate is imposed on the placement itself. In a solved
block the two freeze maps
are evaluated on the respective sides of the very same suffix map.
Source: `05-elimination.tex:319–332,383–400,425–435,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k d pw order accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I O W W' E : Endpoint source}
  (V : Segment X I E) {ρ : ℕ → ℝ}

theorem stable_hit (hk : I.k = O.k)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free j)) (V.hitScale ρ) pw)
    (start : O.Earlier W) (tail : W.Earlier E) :
    PowerMove (W.anchors.point ∘ W.indexAt E tail) (V.hitAt W tail) (V.hitScale ρ) pw ∧
    ∀ᶠ i in atTop, V.hitAt W tail i ∈ V.frozen W (W.indexAt E tail i) := by
  obtain ⟨dim, _⟩ := Endpoint.inputAt_free start
  have move := stable start tail dim
  refine ⟨move.1, ?_⟩
  have fits (j : Fin X.k) : (V.retention.free j).val < W.k := (Fin.cast (hk.trans dim) (V.retention.free j)).isLt
  filter_upwards [move.2] with i hi
  rw [V.frozen_eq_frozenSlice W fits]
  exact hi

theorem stable_box (hk : I.k = O.k)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free j)) (V.hitScale ρ) pw)
    (start : O.Earlier W) (tail : W.Earlier E) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in atTop, V.boxAt W (V.hitAt W tail i) (c / 2 * V.hitScale ρ i ^ pw) ⊆
      V.box W (W.indexAt E tail i) (c * V.hitScale ρ i ^ pw) := by
  obtain ⟨move, fixed⟩ := V.stable_hit hk stable start tail
  filter_upwards [move.balls hc, fixed] with i hi hf x hx
  refine ⟨hi hx.1, ?_⟩
  rw [← V.freezeAt_eq _ hf]
  exact hx.2

theorem stable_graph_freeze (hk : I.k = O.k)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free j)) (V.hitScale ρ) pw)
    (start : O.Earlier W) (lifted : W.Earlier W') (tail : W'.Earlier E) :
    ∀ᶠ i in atTop,
      V.freezeAt W (W.inputAt W' lifted (V.hitAt W' tail i)) =
        V.freeze W (W.indexAt W' lifted (W'.indexAt E tail i)) := by
  obtain ⟨_, fixed⟩ := V.stable_hit hk stable start (lifted.trans tail)
  filter_upwards [fixed] with i hi
  have eq := V.freezeAt_eq _ hi
  rwa [hitAt, Endpoint.inputAt_trans lifted tail, Endpoint.indexAt_trans lifted tail] at eq

theorem stable_comparison (init : I.Earlier O) (hk : I.k = O.k)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free j)) (V.hitScale ρ) pw)
    (start : O.Earlier W) (tail : W.Earlier E)
    {U : Set (Space (W.n + W.k))} {f g : Space (W.n + W.k) → Space d}
    (old : CloseOn W.anchors.point (ρ ∘ I.indexAt W (init.trans start)) pw order accuracy
      (fun a => V.freeze W a ⁻¹' U) (fun a => f ∘ V.freeze W a) (fun a => g ∘ V.freeze W a)) :
    CloseOn (V.hitAt W tail) (V.hitScale ρ) pw order accuracy
      (fun i => V.freezeAt W (V.hitAt W tail i) ⁻¹' U)
      (fun i => f ∘ V.freezeAt W (V.hitAt W tail i))
      (fun i => g ∘ V.freezeAt W (V.hitAt W tail i)) := by
  obtain ⟨move, fixed⟩ := V.stable_hit hk stable start tail
  exact V.selected_comparison (init.trans start) tail old move fixed

#print axioms stable_hit
#print axioms stable_box
#print axioms stable_graph_freeze
#print axioms stable_comparison

end Hilbert16.CleanRoom.Segment
