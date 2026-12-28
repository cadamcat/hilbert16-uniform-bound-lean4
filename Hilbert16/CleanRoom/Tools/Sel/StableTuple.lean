import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableTuple
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.FrozenSegment
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.StableComparison
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
/-! # Analytic argument tuples at corrected hits, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:319–332,383–400,425–435,508–526`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k s pw order accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I O E W : Endpoint source}
  (V : Segment X I E) {ρ : ℕ → ℝ} {hk : I.k = O.k}
  {f g : Space (W.n + W.k) → Space s}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem stable_tuple_sel (init : I.Earlier O)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free (fr j))) (V.hitScale ρ) pw)
    (start : O.Earlier W) (tail : W.Earlier E) (dim : I.k = W.k)
    {U : Set (Space (W.n + W.k))}
    (room : RoomIn W.anchors.point (ρ ∘ I.indexAt W (init.trans start)) pw
      (frozenSlice (fun j => Fin.cast dim (V.retention.free (fr j))) W.anchors.point) U)
    (close : ∀ j, NearIn W.anchors.point (ρ ∘ I.indexAt W (init.trans start)) pw
      (frozenSlice (fun j => Fin.cast dim (V.retention.free (fr j))) W.anchors.point)
      order accuracy (fun _ x => f x j) (fun _ x => g x j))
    (units : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ I.indexAt W (init.trans start)) i) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop,
      ∀ x ∈ V.boxAtSel fr W (V.hitAt W tail i) (c * V.hitScale ρ i ^ pw),
        x ∈ U ∧ ∀ l ≤ order,
          ‖iteratedFDeriv ℝ l ((complexify s ∘ (f - g)) ∘ V.freezeAtSel fr W (V.hitAt W tail i)) x‖ ≤
            K * V.hitScale ρ i ^ accuracy := by
  obtain ⟨c, K, hc, hK, near⟩ := NearIn.uniform close units
  obtain ⟨d, hd, ev⟩ := room
  have move := V.stable_box_sel hk stable start tail (lt_min hc hd)
  have clock : V.hitScale ρ = (ρ ∘ I.indexAt W (init.trans start)) ∘ W.indexAt E tail :=
    congrArg (fun s => ρ ∘ s) (Endpoint.indexAt_trans (init.trans start) tail)
  have time := (Endpoint.indexAt_strictMono tail).tendsto_atTop
  have free (j) : (V.retention.free (fr j)).val < W.k := (Fin.cast dim (V.retention.free (fr j))).isLt
  refine ⟨min c d / 2, K, half_pos (lt_min hc hd), hK, ?_⟩
  filter_upwards [move, time.eventually near, time.eventually ev, time.eventually units]
    with i hm hn hi hp x hx
  have mem := hm hx
  have slice : x ∈ V.frozenSel fr W (W.indexAt E tail i) := mem.2
  rw [V.frozen_eq_frozenSlice_sel W free] at slice
  have inBall : x ∈ region W.anchors.point (ρ ∘ I.indexAt W (init.trans start)) pw
      (frozenSlice (fun j => Fin.cast dim (V.retention.free (fr j))) W.anchors.point)
      (min c d) (W.indexAt E tail i) := by
    refine ⟨?_, slice⟩
    rw [clock] at mem
    exact mem.1
  have scale := pow_nonneg hp pw
  have jets := hn x (mem_region_of_le scale (min_le_left _ _) inBall)
  refine ⟨hi (mem_region_of_le scale (min_le_right _ _) inBall), fun l hl => ?_⟩
  let z := V.hitAt W tail i
  have center : V.freezeAtSel fr W z 0 + V.freezeLinearSel fr W x = x :=
    (V.freezeAt_affine_sel W z x).symm.trans hx.2
  let F := complexify s ∘ (f - g)
  have read : F ∘ V.freezeAtSel fr W z = fun y => F (V.freezeAtSel fr W z 0 + V.freezeLinearSel fr W y) :=
    funext fun y => congrArg F (V.freezeAt_affine_sel W z y)
  have smooth : ContDiffAt ℝ l (f - g) x := by
    apply contDiffAt_pi.mpr
    intro j
    exact ((jets j).1.sub (jets j).2.1).of_le (by exact_mod_cast hl)
  have smooth' : ContDiffAt ℝ l F (V.freezeAtSel fr W z 0 + V.freezeLinearSel fr W x) := by
    rw [center]
    exact (complexify s).contDiff.contDiffAt.comp _ smooth
  rw [read, clock]
  exact (norm_iteratedFDeriv_comp_affine_le _ _ smooth' (Segment.norm_freezeLinearSel_le (C := V) (fr := fr) W)).trans (by
    rw [center]
    exact complex_derivative_bound smooth (mul_nonneg hK.le (pow_nonneg hp _))
      (fun j => (jets j).2.2 _ hl))

end Hilbert16.CleanRoom.Segment

#print axioms Hilbert16.CleanRoom.Segment.stable_tuple_sel
