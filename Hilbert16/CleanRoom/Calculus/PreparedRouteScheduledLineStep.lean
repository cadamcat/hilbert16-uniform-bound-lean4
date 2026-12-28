import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.CenterExpansion
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.CleanRoom.TaylorSlope
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # Comparison of the physical displacement and the derivative coordinate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PreparedCenterLine

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Q : RealPacketField Tag F n b} {W : PacketRegimeWitness Q.core}
  {j : Fin n} {p l : ℕ} {samples : ℕ → ℝ} (C : PreparedCenterLine Q W j p l samples)

theorem transverse_error (high : 1 < p) :
    ∃ K : ℝ, ∀ᶠ a in atTop, |C.transverse a -
      ambientJet (List.replicate p (Fin.castAdd k j)) Q.value (C.center a) * C.step a| ≤
        K * |C.step a| ^ 2 := by
  obtain ⟨K, bound⟩ := C.bound
  refine ⟨K, ?_⟩
  filter_upwards [bound] with a ha
  let z := Fin.castAdd k j
  let line := coordinateLine z (C.center a) 1
  let G := Q.value ∘ line
  have analytic : AnalyticOnNhd ℝ line univ := by
    intro x _
    unfold line coordinateLine
    fun_prop
  have op := Q.core.realDomain_open.preimage
    (continuous_iff_continuousAt.mpr fun t => (analytic t (mem_univ t)).continuousAt)
  have read (i : ℕ) (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) (C.step a)) :
      iteratedDeriv i G t = ambientJet (List.replicate i z) Q.value (line t) :=
    VisibleCenter.line_derivative Q.value z _ _ i (Q.analytic _ (C.segment a t ht))
  have start (i : ℕ) : iteratedDeriv i G 0 = ambientJet (List.replicate i z) Q.value (C.center a) := by
    simpa only [line, coordinateLine, zero_smul, add_zero] using read i 0 left_mem_uIcc
  have gap := (start (p-1)).trans (C.gap a)
  have approx := VisibleCenter.derivative_remainder op
    (f := G) (fun t ht => (Q.analytic _ ht).comp (analytic t (mem_univ t))) high
    (x := C.step a) (fun t ht => C.segment a t ht) gap (K := K)
    (fun t ht => (read (p+1) t ht).symm ▸ ha t ht)
  rw [start, read _ _ right_mem_uIcc, sub_zero, show line (C.step a) = W.point (C.clock a)
    from C.actual a] at approx
  exact approx

/-- The nonzero limiting derivative compares the change in the
independent coordinate to the actual transverse value, including
samples where both are zero. Source: `05-elimination.tex:710–724,750–771`. -/
theorem step_bound (high : 1 < p) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ a in atTop, |C.step a| ≤ M * |C.transverse a| := by
  obtain ⟨K, err⟩ := C.transverse_error high
  obtain ⟨g, nz, top⟩ := C.top
  let d (a : ℕ) := ambientJet (List.replicate p (Fin.castAdd k j)) Q.value (C.center a)
  let r := |g| / 2
  have pos : 0 < r := half_pos (abs_pos.mpr nz)
  have tends : Tendsto (fun a => |d a| - K * |C.step a|) atTop (𝓝 |g|) := by
    simpa only [d, abs_zero, mul_zero, sub_zero] using top.abs.sub (C.small.abs.const_mul K)
  refine ⟨r⁻¹, inv_pos.mpr pos, ?_⟩
  filter_upwards [err, tends.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr nz)))] with a h lower
  let B := if C.step a = 0 then d a else C.transverse a / C.step a
  obtain ⟨eq, estimate⟩ := VisibleCenter.divided_difference (C.transverse a) (d a) (C.step a) K h
  have le : r ≤ |B| := by
    have diff := abs_sub_abs_le_abs_sub (d a) B
    rw [abs_sub_comm (d a)] at diff
    exact lower.le.trans (sub_le_iff_le_add.mpr
      (by rw [add_comm]; exact sub_le_iff_le_add.mp (diff.trans estimate)))
  rw [eq, abs_mul, ← div_eq_inv_mul, le_div_iff₀ pos, mul_comm _ r]
  exact mul_le_mul_of_nonneg_right le (abs_nonneg _)

#print axioms transverse_error
#print axioms step_bound

end Hilbert16.CleanRoom.PreparedCenterLine
