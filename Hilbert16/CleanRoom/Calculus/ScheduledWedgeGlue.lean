import Hilbert16.Blueprint.CoupledCover
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeSeams
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.Pending.StateGlueLocal
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
/-! # The defect of the glued band functions

In each closed interior the gluing preserves the germ. In an
open collar both pieces and the derivative of the cutoff enter.
The cutoff term costs the difference on this one collar, so no
derivative estimates of an additional packet are required.
Source: `03-separation.tex:270–294,379–411,435–481`,
`04-calculus.tex:34–77,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {s : Bool} {j p : Fin m}
  {H : RateThreshold m} {z : ℂ} {D K : ℝ}

theorem cutoffCost {v χ : ℂ} {x u : ℝ} (le : u ≤ x)
    (gap : ‖v‖ ≤ Real.exp (-((D + 1) * x))) (slope : ‖χ‖ ≤ 2 * Real.exp (D * x)) :
    ‖v‖ * ‖χ‖ ≤ 2 * Real.exp (-u) := by
  refine (mul_le_mul gap slope (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) two_pos.le

theorem gluedDefect (σ : StateSeams T H p) (f : Fin m → ℂ → ℂ)
    (inside : z ∈ coupledDomain T.geometry s p) (pos : 0 ≤ K)
    (regular : ∀ j, j ≤ p → z ∈ (T.geometry.room s j).belowSide →
      ContDiffAt ℝ 1 (f j) z ∧ ‖pathDefect (f j) z‖ ≤ K * Real.exp (-z.re))
    (join : ∀ j (hj : j < p), z ∈ (T.geometry.room s j).collar →
      ‖f ⟨j.val + 1, by omega⟩ z - f j z‖ * ‖pathDefect (σ.rule s j hj).value z‖ ≤
        2 * Real.exp (-z.re)) :
    ContDiffAt ℝ 1 (σ.glue s f) z ∧ ‖pathDefect (σ.glue s f) z‖ ≤ (2 * K + 2) * Real.exp (-z.re) := by
  have pure (j) (hj : j ≤ p) (hit : z ∈ coupledClosedInterior T.geometry s j p) :=
    regular j hj ⟨hit.1, (coupledClosedInterior_below_own_side T.geometry hj hit inside).le⟩
  have corners (j) (hj : j < p) (hit : z ∈ (T.geometry.room s j).collar) :
      z ∈ (T.geometry.room s j).belowSide ∧
        z ∈ (T.geometry.room s ⟨j.val + 1, by omega⟩).belowSide := by
    obtain ⟨a, b, c⟩ := collar_inward_next T.geometry (by omega : j.val + 1 < m) hit
    exact ⟨⟨hit.1, b.le⟩, a, c.le⟩
  constructor
  · apply σ.glue_contDiffAt s f inside (fun j hj hit => (pure j hj hit).1)
    intro j hj hit
    obtain ⟨a, b⟩ := corners j hj hit
    exact ⟨(regular j hj.le a).1, (regular _ (Fin.le_def.mpr (by simp only; omega)) b).1⟩
  rcases coupled_domain_closed_cover T.geometry s p z inside with ⟨j, hj, hit⟩ | ⟨j, hj, hit⟩
  · rw [pathDefect_congr ((σ.glue_local s f).1 j hj z hit)]
    exact (pure j hj hit).2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · obtain ⟨a, b⟩ := corners j hj hit
    obtain ⟨ha, pa⟩ := regular j hj.le a
    obtain ⟨hb, pb⟩ := regular ⟨j.val + 1, by omega⟩ (Fin.le_def.mpr (by simp only; omega)) b
    have smooth := ((σ.rule s j hj).smooth.contDiffAt
      ((inner_collar_isOpen T.geometry s j (by omega)).mem_nhds hit)).differentiableAt (by simp)
    obtain ⟨left, right⟩ := seamNorms σ hj hit
    rw [pathDefect_congr ((σ.glue_local s f).2.1 j hj z hit)]
    exact (norm_pathDefect_interpolation_le smooth (ha.differentiableAt (by simp))
      (hb.differentiableAt (by simp)) left right pa pb (join _ hj hit)).trans_eq (by ring)

#print axioms cutoffCost
#print axioms gluedDefect

end Hilbert16.CleanRoom.Route
