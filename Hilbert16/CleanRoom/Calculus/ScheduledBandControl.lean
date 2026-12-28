import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledBandGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledBandRegion
import Hilbert16.CleanRoom.Calculus.ScheduledLogDefect
import Hilbert16.CleanRoom.Calculus.ScheduledSlabEstimate
import Hilbert16.Separation.RateDefects
/-! # The estimates on the actual slab

The error in the angular logarithm and the numerical lower
bounds hold on the entire real interval. Both defects are
controlled by a common exponential envelope in the real coordinate.
Source: `03-separation.tex:337–415,435–499,1355–1374`,
`04-calculus.tex:407–489,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {s : Bool} {j : Fin m}
  {a b' K start : ℝ} {f : ℂ → ℂ}

theorem bandSlab_controls (positive : 0 < j.val) (past : T.geometry.commonStart < a)
    (time : ∀ u ∈ Icc a b', BandClock T u start)
    (smooth : ∀ z ∈ (bandSlab T.geometry s j a b').points, ContDiffAt ℝ 1 f z)
    (defect : ∀ z ∈ (bandSlab T.geometry s j a b').points,
      Real.exp ((T.geometry.determination s j).logarithm j z).re * ‖pathDefect f z‖ ≤ K)
    (logarithm : ∀ z ∈ (T.geometry.room s j).belowSide, z.re ∈ Icc a b' →
      let L := (T.geometry.determination s j).logarithm j
      0 ≤ (L z).re → Real.exp (L z).re * ‖pathDefect L z‖ ≤ K) :
    (bandSlab T.geometry s j a b').Controls f (centeredLog T.geometry s j)
      (T.path.referenceLog j) K start := by
  let B := bandSlab T.geometry s j a b'
  have clock (z) (hz : z ∈ B.points) := time z.re hz.1
  have room (z) (hz : z ∈ B.points) := (bandSlab_points T.geometry s j past hz).1
  refine ⟨fun z hz => ⟨(clock z hz).late, (clock z hz).strip (room z hz)⟩, smooth, ?_,
    fun z hz => (clock z hz).decay (room z hz) (norm_nonneg _) (defect z hz), ?_,
    fun z hz => centeredLog_angle T.geometry s j (room z hz)
      (bandSlab_above T.geometry s j positive past hz).le (clock z hz).accurate, ?_⟩
  · intro z hz
    let D := T.geometry.determination s j
    have read := (D.logarithm_smooth j).contDiffAt (D.domain_open.mem_nhds
      (T.geometry.domain_inside s j (room z hz)))
    exact (read.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).sub contDiffAt_const
  · intro z hz
    rw [centeredLog_defect]
    exact (clock z hz).decay (room z hz) (norm_nonneg _)
      (logarithm z (bandSlab_points T.geometry s j past hz) hz.1
        ((clock z hz).nonnegative.trans ((clock z hz).real_le_log (room z hz))))
  · intro z hz
    rw [centeredLog_re]
    exact (clock z hz).log_le (room z hz) le_rfl

#print axioms bandSlab_controls

end Hilbert16.CleanRoom.Route
