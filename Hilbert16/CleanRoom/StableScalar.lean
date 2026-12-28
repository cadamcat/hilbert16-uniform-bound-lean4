import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.FrozenSegment
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PackedTrialFreeze
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StableComparison
import Hilbert16.CleanRoom.StablePrefix
/-! # A scalar estimate at a corrected hit

The selected input of a later anchor lies on the same frozen
slice and moves by a vanishing fraction of the comparison radius.
Every scalar derivative on the smaller ball can be taken after
freezing at that selected input.
Source: `05-elimination.tex:319–332,383–400,425–435,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k pw order accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I O E W : Endpoint source}
  (V : Segment X I E) {ρ : ℕ → ℝ} {hk : I.k = O.k}
  {f g : Space (W.n + W.k) → ℝ}

theorem stable_scalar (init : I.Earlier O)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free j)) (V.hitScale ρ) pw)
    (start : O.Earlier W) (tail : W.Earlier E) (dim : I.k = W.k)
    {U : Set (Space (W.n + W.k))}
    (room : RoomIn W.anchors.point (ρ ∘ I.indexAt W (init.trans start)) pw
      (frozenSlice (fun j => Fin.cast dim (V.retention.free j)) W.anchors.point) U)
    (close : NearIn W.anchors.point (ρ ∘ I.indexAt W (init.trans start)) pw
      (frozenSlice (fun j => Fin.cast dim (V.retention.free j)) W.anchors.point)
      order accuracy (fun _ => f) (fun _ => g))
    (units : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ I.indexAt W (init.trans start)) i) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop,
      ∀ x ∈ V.boxAt W (V.hitAt W tail i) (c * V.hitScale ρ i ^ pw),
        x ∈ U ∧ ∀ l ≤ order,
          ‖iteratedFDeriv ℝ l ((f - g) ∘ V.freezeAt W (V.hitAt W tail i)) x‖ ≤
            K * V.hitScale ρ i ^ accuracy := by
  obtain ⟨c, K, hc, hK, near⟩ := close
  obtain ⟨d, hd, ev⟩ := room
  have move := V.stable_box hk stable start tail (lt_min hc hd)
  have clock : V.hitScale ρ = (ρ ∘ I.indexAt W (init.trans start)) ∘ W.indexAt E tail :=
    congrArg (fun s => ρ ∘ s) (Endpoint.indexAt_trans (init.trans start) tail)
  have time := (Endpoint.indexAt_strictMono tail).tendsto_atTop
  have free (j) : (V.retention.free j).val < W.k := (Fin.cast dim (V.retention.free j)).isLt
  refine ⟨min c d / 2, K, half_pos (lt_min hc hd), hK, ?_⟩
  filter_upwards [move, time.eventually near, time.eventually ev, time.eventually units]
    with i hm hn hi hp x hx
  have mem := hm hx
  have slice : x ∈ V.frozen W (W.indexAt E tail i) := mem.2
  rw [V.frozen_eq_frozenSlice W free] at slice
  have inBall : x ∈ region W.anchors.point (ρ ∘ I.indexAt W (init.trans start)) pw
      (frozenSlice (fun j => Fin.cast dim (V.retention.free j)) W.anchors.point)
      (min c d) (W.indexAt E tail i) := by
    refine ⟨?_, slice⟩
    rw [clock] at mem
    exact mem.1
  have scale := pow_nonneg hp pw
  obtain ⟨sf, sg, jets⟩ := hn x (mem_region_of_le scale (min_le_left _ _) inBall)
  refine ⟨hi (mem_region_of_le scale (min_le_right _ _) inBall), fun l hl => ?_⟩
  let z := V.hitAt W tail i
  have center : V.freezeAt W z 0 + V.freezeLinear W x = x :=
    (V.freezeAt_affine W z x).symm.trans hx.2
  have read : (f - g) ∘ V.freezeAt W z = fun y => (f - g) (V.freezeAt W z 0 + V.freezeLinear W y) :=
    funext fun y => congrArg (f - g) (V.freezeAt_affine W z y)
  have smooth : ContDiffAt ℝ l (f - g) (V.freezeAt W z 0 + V.freezeLinear W x) := by
    rw [center]
    exact (sf.sub sg).of_le (by exact_mod_cast hl)
  rw [read, clock]
  exact (norm_iteratedFDeriv_comp_affine_le _ _ smooth (V.norm_freezeLinear_le W)).trans (by
    rw [center]
    exact jets l hl)

#print axioms stable_scalar

end Hilbert16.CleanRoom.Segment
