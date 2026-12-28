import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.JetPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SelectedComparison
/-! # The correction of a later chart at every earlier input

The derivatives of the prefix input map are bounded on an admitted
cut ball. A sufficiently small correction therefore remains small when
read at the earlier chart. The anchor indices compose in the same order
as the two suffix maps.
Source: `05-elimination.tex:319–332,383–400,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N M pw : ℕ} {a b : ℕ → Space N} {ρ : ℕ → ℝ}

theorem PowerMove.map {slice : ℕ → Set (Space N)} {f : Space N → Space M}
    (move : PowerMove a b ρ pw)
    (fixed : ∀ᶠ i in atTop, b i ∈ slice i) (center : ∀ᶠ i in atTop, a i ∈ slice i)
    (convex : ∀ i, Convex ℝ (slice i))
    (jets : ∀ l, GrowDIn a ρ pw slice 1 0 (fun _ x => f x l))
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    PowerMove (f ∘ a) (f ∘ b) ρ pw := by
  have maps : MapsRegions a ρ pw slice (f ∘ a) pw (fun _ => univ) (fun _ => f) :=
    MapsRegions.of_growDIn le_rfl jets convex (center.mono fun _ h => ⟨h, rfl⟩)
      (Eventually.of_forall fun _ _ _ => mem_univ _) le_rfl unit
  intro c hc
  obtain ⟨d, hd, ev⟩ := maps c hc
  filter_upwards [ev, move d hd, fixed] with i hi close hf
  exact (hi (b i) ⟨close, hf⟩).1

namespace Endpoint

variable {T : Type} {m k n k' : ℕ} {F : FlagSignature m k} {b₀ : Space n}
  {P : RealPacketField T F n b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U W E : Endpoint source}

def Earlier.Small (tail : W.Earlier E) (ρ : ℕ → ℝ) (pw : ℕ) : Prop :=
  PowerMove (W.anchors.point ∘ W.indexAt E tail) (W.inputAt E tail ∘ E.anchors.point) ρ pw

theorem Earlier.Small.of_kept {tail : W.Earlier E} (kept : W.AnchorsKept E tail)
    (pos : ∀ᶠ i in atTop, 0 < ρ i) : tail.Small ρ pw := by
  intro c hc
  filter_upwards [kept, pos] with i hi hp
  simp only [Function.comp_apply, hi, dist_self]
  exact mul_pos hc (pow_pos hp _)

theorem Earlier.Small.trans {h : U.Earlier W} {tail : W.Earlier E}
    (prior : h.Small ρ pw) (move : tail.Small (ρ ∘ W.indexAt E tail) pw)
    (free : Fin k' → Fin W.k)
    (room : RoomIn W.anchors.point ρ pw (frozenSlice free W.anchors.point) W.field.core.realDomain)
    (fixed : ∀ᶠ i in atTop, W.inputAt E tail (E.anchors.point i) ∈
      frozenSlice free W.anchors.point (W.indexAt E tail i))
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    (h.trans tail).Small (ρ ∘ W.indexAt E tail) pw := by
  let s := W.indexAt E tail
  have tend : Tendsto s atTop atTop := (indexAt_strictMono tail).tendsto_atTop
  have jets := h.growDIn room (unit.mono fun _ h => ⟨h.1.le, h.2⟩) 1
  have projected : PowerMove (U.inputAt W h ∘ (W.anchors.point ∘ s))
      (U.inputAt W h ∘ (W.inputAt E tail ∘ E.anchors.point)) (ρ ∘ s) pw := by
    refine PowerMove.map (slice := frozenSlice free W.anchors.point ∘ s) move fixed
      (Eventually.of_forall fun i => frozenSlice_anchor _ _ (s i))
      (fun i => frozenSlice_convex _ _ (s i)) ?_ (tend.eventually unit)
    intro l
    obtain ⟨c, K, hc, hK, bound⟩ := jets l
    exact ⟨c, K, hc, hK, tend.eventually bound⟩
  unfold Small
  rw [inputAt_trans h tail, indexAt_trans h tail]
  exact (PowerMove.reindex prior tend).trans projected

end Endpoint

#print axioms PowerMove.map
#print axioms Endpoint.Earlier.Small.of_kept
#print axioms Endpoint.Earlier.Small.trans

end Hilbert16.CleanRoom
