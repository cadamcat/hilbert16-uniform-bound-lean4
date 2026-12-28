import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.FrozenSegment
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # Comparisons after selection and correction

A later point fixes the same retained free coordinates and lies within
a vanishing fraction of the initial power radius. Compare both maps
at independent inputs around this new point. The derivatives are
unchanged because freezing acts on precisely the retained coordinates.
Source: `05-elimination.tex:241–245,383–400,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N d order accuracy pw : ℕ}

theorem CloseOn.select_move {a q : ℕ → Space N} {ρ : ℕ → ℝ}
    {s : ℕ → ℕ} (ht : Tendsto s atTop atTop)
    {adm adm' : ℕ → Set (Space N)} {f g f' g' : ℕ → Space N → Space d}
    (old : CloseOn a ρ pw order accuracy adm f g)
    (move : PowerMove (a ∘ s) q (ρ ∘ s) pw)
    (same : ∀ᶠ i in atTop, adm' i = adm (s i) ∧ f' i = f (s i) ∧ g' i = g (s i)) :
    CloseOn q (ρ ∘ s) pw order accuracy adm' f' g' := by
  obtain ⟨c, K, hc, hK, ev⟩ := old
  refine ⟨c / 2, K, half_pos hc, hK, ?_⟩
  filter_upwards [ht.eventually ev, move.balls hc, same] with i hi hb he x hx
  rw [he.1, he.2.1, he.2.2]
  exact hi x (hb hx)

namespace Segment

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E W : Endpoint source}
  (V : Segment X I E)

theorem freezeAt_eq (a : ℕ) {q : Space (W.n + W.k)}
    (fixed : q ∈ V.frozen W a) : V.freezeAt W q = V.freeze W a := by
  classical
  funext x i
  have eq := congrFun (show V.freeze W a q = q from fixed) i
  unfold freeze at eq
  by_cases h : ∃ j, i.val = W.n + (V.retention.free j).val
  · simp only [ite_eq_left h] at eq
    simp only [freezeAt, freeze, ite_eq_left h, eq]
  · simp only [freezeAt, freeze, ite_eq_right h]

theorem selected_comparison (start : I.Earlier W) (tail : W.Earlier E)
    {ρ : ℕ → ℝ} {U : Set (Space (W.n + W.k))} {f g : Space (W.n + W.k) → Space d}
    (old : CloseOn W.anchors.point (ρ ∘ I.indexAt W start) pw order accuracy
      (fun a => V.freeze W a ⁻¹' U) (fun a => f ∘ V.freeze W a) (fun a => g ∘ V.freeze W a))
    (move : PowerMove (W.anchors.point ∘ W.indexAt E tail) (V.hitAt W tail) (V.hitScale ρ) pw)
    (fixed : ∀ᶠ i in atTop, V.hitAt W tail i ∈ V.frozen W (W.indexAt E tail i)) :
    CloseOn (V.hitAt W tail) (V.hitScale ρ) pw order accuracy
      (fun i => V.freezeAt W (V.hitAt W tail i) ⁻¹' U)
      (fun i => f ∘ V.freezeAt W (V.hitAt W tail i))
      (fun i => g ∘ V.freezeAt W (V.hitAt W tail i)) := by
  have clock : V.hitScale ρ = (ρ ∘ I.indexAt W start) ∘ W.indexAt E tail :=
    congrArg (fun s => ρ ∘ s) (Endpoint.indexAt_trans start tail)
  rw [clock] at move ⊢
  refine old.select_move (Endpoint.indexAt_strictMono tail).tendsto_atTop move ?_
  filter_upwards [fixed] with i hi
  rw [V.freezeAt_eq _ hi]
  exact ⟨rfl, rfl, rfl⟩

end Segment

#print axioms CloseOn.select_move
#print axioms Segment.freezeAt_eq
#print axioms Segment.selected_comparison

end Hilbert16.CleanRoom
