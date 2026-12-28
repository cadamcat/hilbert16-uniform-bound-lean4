import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MultiplicativeProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Divergent distances of multiplicative additive cuts

A fixed multiplicative cut remains far from both original action endpoints.
The original bound on the logarithmic correction suffices; no further
subsequence or limiting logarithmic parameter is needed.
Source: 06-additive.tex:146–168; 10-terminal.tex:517–555; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Original action distance of the new inner physical clock. -/
def multiplicativeLeftCut (q δ c : ℝ) : ℝ := c * q - q + δ * q * Real.log c

/-- Original action distance of the new outer action clock. -/
def multiplicativeRightCut (q Q δ c : ℝ) : ℝ := Q / c + δ * q * Real.log c - q

/-- The left action cut grows at least proportionally to the old inner
clock, uniformly over the original logarithmic parameter range.
Source: 06-additive.tex:146–168; 10-terminal.tex:540–555. -/
theorem multiplicative_left_cut_lower (q δ c : ℝ) (hq : 0 ≤ q)
    (hδ : |δ| ≤ 1 / 4) (hc : 1 < c) :
    (3 / 4 : ℝ) * (c - 1) * q ≤ multiplicativeLeftCut q δ c := by
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc.le
  have hlogle := Real.log_le_sub_one_of_pos hcpos
  have hdlog := mul_le_mul_of_nonneg_right (abs_le.mp hδ).1 hlog
  have hcoef : (3 / 4 : ℝ) * (c - 1) ≤ c - 1 + δ * Real.log c := by
    nlinarith only [hdlog, hlogle]
  have hh := mul_le_mul_of_nonneg_right hcoef hq
  dsimp only [multiplicativeLeftCut]
  nlinarith only [hh]

/-- Both multiplicative cuts and both of their distances to the old action
endpoints tend to infinity on the actual original admitted sequence.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–778. -/
theorem multiplicative_cut_distances_large
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (hratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1)
      atTop atTop) (c : ℝ) (hc : 1 < c) :
    Tendsto (fun n => multiplicativeLeftCut (C.layout (x n)).1 (C.layout (x n)).2.2.1 c)
        atTop atTop ∧
      Tendsto (fun n => additiveBActionLength C (x n) -
        multiplicativeLeftCut (C.layout (x n)).1 (C.layout (x n)).2.2.1 c) atTop atTop ∧
      Tendsto (fun n => multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1
        (C.layout (x n)).2.2.1 c) atTop atTop ∧
      Tendsto (fun n => additiveBActionLength C (x n) -
        multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1
          (C.layout (x n)).2.2.1 c) atTop atTop := by
  let q := fun n => (C.layout (x n)).1
  let Q := fun n => (C.layout (x n)).2.1
  let δ := fun n => (C.layout (x n)).2.2.1
  have hp (n : ℕ) : 0 < q n ∧ |δ n| ≤ 1 / 4 := by
    have hh := additiveB_admitted_action_ratio C (hx n)
    exact ⟨hh.1, hh.2.1.le⟩
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc.le
  have hgap : 0 < 1 - 1 / c := by
    have hh := (div_lt_one hcpos).mpr hc
    linarith only [hh]
  have hremainders : ∀ᶠ n in atTop,
      q n ≤ additiveBActionLength C (x n) - multiplicativeLeftCut (q n) (δ n) c ∧
      q n ≤ multiplicativeRightCut (q n) (Q n) (δ n) c ∧
      q n ≤ additiveBActionLength C (x n) - multiplicativeRightCut (q n) (Q n) (δ n) c := by
    filter_upwards [hratio.eventually_ge_atTop (c + 1 + Real.log c / 4),
      (hratio.atTop_div_const hcpos).eventually_ge_atTop (2 + Real.log c / 4),
      (hratio.const_mul_atTop hgap).eventually_ge_atTop (1 + Real.log c / 4)]
      with n hleft hright houter
    change c + 1 + Real.log c / 4 ≤ Q n / q n at hleft
    change 2 + Real.log c / 4 ≤ (Q n / q n) / c at hright
    change 1 + Real.log c / 4 ≤ (1 - 1 / c) * (Q n / q n) at houter
    have hqn : (C.layout (x n)).1 ≠ 0 := (hp n).1.ne'
    have hdlo := mul_le_mul_of_nonneg_right (abs_le.mp (hp n).2).1 hlog
    have hdhi := mul_le_mul_of_nonneg_right (abs_le.mp (hp n).2).2 hlog
    refine ⟨?_, ?_, ?_⟩
    · calc
        q n = 1 * q n := by ring
        _ ≤ (Q n / q n - c - δ n * Real.log c) * q n :=
          mul_le_mul_of_nonneg_right (by linarith only [hleft, hdhi]) (hp n).1.le
        _ = _ := by
          dsimp only [multiplicativeLeftCut, additiveBActionLength, q, Q, δ]
          field_simp [hqn]
          <;> ring
    · calc
        q n = 1 * q n := by ring
        _ ≤ ((Q n / q n) / c + δ n * Real.log c - 1) * q n :=
          mul_le_mul_of_nonneg_right (by linarith only [hright, hdlo]) (hp n).1.le
        _ = _ := by
          dsimp only [multiplicativeRightCut]
          field_simp [(hp n).1.ne', hcpos.ne']
          <;> ring
    · calc
        q n = 1 * q n := by ring
        _ ≤ ((1 - 1 / c) * (Q n / q n) - δ n * Real.log c) * q n :=
          mul_le_mul_of_nonneg_right (by linarith only [houter, hdhi]) (hp n).1.le
        _ = _ := by
          dsimp only [multiplicativeRightCut, additiveBActionLength, q, Q, δ]
          field_simp [hqn, hcpos.ne']
          <;> ring
  refine ⟨?_, tendsto_atTop_mono' atTop (hremainders.mono fun _ h => h.1) hq,
    tendsto_atTop_mono' atTop (hremainders.mono fun _ h => h.2.1) hq,
    tendsto_atTop_mono' atTop (hremainders.mono fun _ h => h.2.2) hq⟩
  apply tendsto_atTop_mono (fun n => multiplicative_left_cut_lower (q n) (δ n) c
    (hp n).1.le (hp n).2 hc)
  exact hq.const_mul_atTop (mul_pos (by norm_num) (sub_pos.mpr hc))

/-- The new inner clock and its independent action-clock ratio diverge
under the same fixed multiplicative change.
Source: 10-terminal.tex:517–533; 11-counting.tex:734–778. -/
theorem multiplicative_primary_clocks_large (q Q : ℕ → ℝ)
    (hq : Tendsto q atTop atTop)
    (hratio : Tendsto (fun n => Q n / q n) atTop atTop)
    (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n => c * q n) atTop atTop ∧
      Tendsto (fun n => (Q n / c) / (c * q n)) atTop atTop := by
  refine ⟨hq.const_mul_atTop hc, ?_⟩
  convert hratio.atTop_div_const (mul_pos hc hc) using 1
  funext n
  ring

end Hilbert16.RawPackets.AdditiveBActionNormalization
