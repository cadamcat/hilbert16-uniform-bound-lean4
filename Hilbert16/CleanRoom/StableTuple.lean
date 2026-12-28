import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.FrozenSegment
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PackedTrialFreeze
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StableComparison
import Hilbert16.CleanRoom.StablePrefix
/-! # Analytic argument tuples at corrected hits

The selected input of a later anchor lies on the same frozen
slice and moves by a vanishing fraction of the comparison radius.
Each tuple of real arguments is read in its complex domain after
freezing at that selected input.
Source: `05-elimination.tex:319–332,383–400,425–435,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem complex_derivative_bound {N s l : ℕ} {u : Space N → Space s} {x : Space N}
    (smooth : ContDiffAt ℝ l u x) {K : ℝ} (pos : 0 ≤ K)
    (jets : ∀ i, ‖iteratedFDeriv ℝ l (fun y => u y i) x‖ ≤ K) :
    ‖iteratedFDeriv ℝ l (complexify s ∘ u) x‖ ≤ K := by
  have bound : ‖complexify s‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [complexify_apply, Complex.norm_real]
    exact norm_le_pi_norm z i
  exact ((complexify s).norm_iteratedFDeriv_comp_left smooth le_rfl).trans
    ((mul_le_of_le_one_left (norm_nonneg _) bound).trans (norm_iteratedFDeriv_pi_le smooth pos jets))

variable {T : Type} {m n k s pw order accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I O E W : Endpoint source}
  (V : Segment X I E) {ρ : ℕ → ℝ} {hk : I.k = O.k}
  {f g : Space (W.n + W.k) → Space s}

theorem stable_tuple (init : I.Earlier O)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free j)) (V.hitScale ρ) pw)
    (start : O.Earlier W) (tail : W.Earlier E) (dim : I.k = W.k)
    {U : Set (Space (W.n + W.k))}
    (room : RoomIn W.anchors.point (ρ ∘ I.indexAt W (init.trans start)) pw
      (frozenSlice (fun j => Fin.cast dim (V.retention.free j)) W.anchors.point) U)
    (close : ∀ j, NearIn W.anchors.point (ρ ∘ I.indexAt W (init.trans start)) pw
      (frozenSlice (fun j => Fin.cast dim (V.retention.free j)) W.anchors.point)
      order accuracy (fun _ x => f x j) (fun _ x => g x j))
    (units : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ I.indexAt W (init.trans start)) i) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop,
      ∀ x ∈ V.boxAt W (V.hitAt W tail i) (c * V.hitScale ρ i ^ pw),
        x ∈ U ∧ ∀ l ≤ order,
          ‖iteratedFDeriv ℝ l ((complexify s ∘ (f - g)) ∘ V.freezeAt W (V.hitAt W tail i)) x‖ ≤
            K * V.hitScale ρ i ^ accuracy := by
  obtain ⟨c, K, hc, hK, near⟩ := NearIn.uniform close units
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
  have jets := hn x (mem_region_of_le scale (min_le_left _ _) inBall)
  refine ⟨hi (mem_region_of_le scale (min_le_right _ _) inBall), fun l hl => ?_⟩
  let z := V.hitAt W tail i
  have center : V.freezeAt W z 0 + V.freezeLinear W x = x :=
    (V.freezeAt_affine W z x).symm.trans hx.2
  let F := complexify s ∘ (f - g)
  have read : F ∘ V.freezeAt W z = fun y => F (V.freezeAt W z 0 + V.freezeLinear W y) :=
    funext fun y => congrArg F (V.freezeAt_affine W z y)
  have smooth : ContDiffAt ℝ l (f - g) x := by
    apply contDiffAt_pi.mpr
    intro j
    exact ((jets j).1.sub (jets j).2.1).of_le (by exact_mod_cast hl)
  have smooth' : ContDiffAt ℝ l F (V.freezeAt W z 0 + V.freezeLinear W x) := by
    rw [center]
    exact (complexify s).contDiff.contDiffAt.comp _ smooth
  rw [read, clock]
  exact (norm_iteratedFDeriv_comp_affine_le _ _ smooth' (V.norm_freezeLinear_le W)).trans (by
    rw [center]
    exact complex_derivative_bound smooth (mul_nonneg hK.le (pow_nonneg hp _))
      (fun j => (jets j).2.2 _ hl))

#print axioms complex_derivative_bound
#print axioms stable_tuple

end Hilbert16.CleanRoom.Segment
