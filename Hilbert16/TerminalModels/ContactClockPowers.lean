import Mathlib.Topology.MetricSpace.Basic
import Hilbert16.TerminalModels.ContactAnalyticFields
/-! # Exact contact Euler powers with fixed complex room -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Filter Metric
open scoped Topology

def contactComplexPower (q : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((q : ℂ) * Complex.log (1 + s))

theorem contactComplexPower_zero (q : ℝ) : contactComplexPower q 0 = 1 := by
  simp [contactComplexPower]

theorem contactComplexPower_analytic (q : ℝ) {s : ℂ} (hs : 0 < (1 + s).re) :
    AnalyticAt ℂ (contactComplexPower q) s :=
  (analyticAt_const.mul ((analyticAt_const.add analyticAt_id).clog (Or.inl hs))).cexp

theorem contactComplexPower_real (q s : ℝ) (hs : 0 < 1 + s) :
    contactComplexPower q (s : ℂ) = ((1 + s) ^ q : ℝ) := by
  unfold contactComplexPower
  have hlog : Complex.log (1 + (s : ℂ)) = (Real.log (1 + s) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log hs.le]
  rw [hlog, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hs]
  rw [mul_comm q]

/-- Each fixed old exponent has one larger complex clock room and one
bound before the relative contact width is chosen. -/
theorem exists_contact_power_room (q : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ s ∈ ball (0 : ℂ) δ, ‖contactComplexPower q s‖ < 2 := by
  have hcont := (contactComplexPower_analytic q (s := 0) (by simp)).continuousAt
  have hnear : ∀ᶠ s : ℂ in 𝓝 0, ‖contactComplexPower q s‖ < 2 :=
    hcont.norm.eventually (gt_mem_nhds (by simp [contactComplexPower_zero]))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), min_le_right _ _, ?_⟩
  intro s hs
  exact hball (ball_subset_ball (min_le_left _ _) hs)

def contactPowerRoom (q : ℝ) : ℝ := Classical.choose (exists_contact_power_room q)

theorem contactPowerRoom_spec (q : ℝ) :
    0 < contactPowerRoom q ∧ contactPowerRoom q ≤ 1 / 4 ∧
      ∀ s ∈ ball (0 : ℂ) (contactPowerRoom q), ‖contactComplexPower q s‖ < 2 :=
  Classical.choose_spec (exists_contact_power_room q)

/-- Every old generator becomes its field-only baseline times an analytic
power of the single new relative clock. Coefficient zero is retained. -/
theorem contact_profile_power_identity (b r baseline t : ℝ)
    (hbase : 0 < baseline) (ht : 0 < t) :
    b * (baseline + t) ^ r =
      (b * baseline ^ r) * (1 + t / baseline) ^ r := by
  have hsum : baseline + t = baseline * (1 + t / baseline) := by
    field_simp
  have hrelative : 0 < 1 + t / baseline := by positivity
  rw [hsum, Real.mul_rpow hbase.le hrelative.le]
  ring

/-- The exact Euler clock multiplier gives new leading time exponent one.
The old exponent occurs only in the fixed field-only amplitude and the
analytic relative-clock factor.
Source: 09-subdivision.tex:131–145. -/
theorem contact_euler_power_identity (A lam baseline t : ℝ)
    (hbase : 0 < baseline) (ht : 0 < t) :
    t / (baseline + t) * A * (baseline + t) ^ lam =
      (A * baseline ^ (lam - 1)) * t * (1 + t / baseline) ^ (lam - 1) := by
  have hsumpos : 0 < baseline + t := add_pos hbase ht
  calc
    _ = A * t * ((baseline + t) ^ lam / (baseline + t)) := by ring
    _ = A * t * (baseline + t) ^ (lam - 1) := by
      rw [Real.rpow_sub hsumpos, Real.rpow_one]
    _ = _ := by
      have hpow : (baseline + t) ^ (lam - 1) =
          baseline ^ (lam - 1) * (1 + t / baseline) ^ (lam - 1) := by
        simpa only [one_mul] using contact_profile_power_identity 1 (lam - 1) baseline t hbase ht
      rw [hpow]
      ring

#print axioms exists_contact_power_room
#print axioms contact_profile_power_identity
#print axioms contact_euler_power_identity

end Hilbert16.TerminalModels
