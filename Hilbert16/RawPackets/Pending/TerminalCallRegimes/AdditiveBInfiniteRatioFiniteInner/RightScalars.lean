import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ActionIncrement
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ProfileGeometry
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Finite local scalar controls on the original right fraction

A single compact ratio selection precedes every fixed terminal cut. The
right physical inner clock diverges even when the original inner clock
has a finite limit.
Source: 10-terminal.tex:517–555; 11-counting.tex:734–750.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

private theorem subtract_constant_large {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) (T : ℝ) :
    Tendsto (fun n => f n - T) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hf.eventually_ge_atTop (b + T)] with n hn
  linarith only [hn]

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def rightStart (x : Space a) (k : ℕ) : ℝ := additiveBActionLength C x / (k : ℝ)

def rightActionLength (x : Space a) (k : ℕ) (T : ℝ) : ℝ :=
  additiveBActionLength C x - rightStart C x k - T

theorem right_physical_inner_large (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hL : Tendsto (fun n => additiveBActionLength C (x n)) atTop atTop)
    (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => additiveBActionPoint C (x n) (rightStart C (x n) k)) atTop atTop := by
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  apply tendsto_atTop_mono (fun n => ?_)
    ((hL.atTop_div_const hkp).const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 5))
  have hs : 0 ≤ rightStart C (x n) k := div_nonneg (action_length_positive C (hx n)).le hkp.le
  have hb := (original_action_point_bounds C (hx n) hs).1
  dsimp only [rightStart] at hb ⊢
  linarith only [hb, (additiveB_admitted_action_ratio C (hx n)).1]

theorem right_physical_ratio_large (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop)
    (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => additiveBActionPoint C (x n) (rightStart C (x n) k) /
      (C.layout (x n)).1) atTop atTop := by
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  have hLq : Tendsto (fun n => additiveBActionLength C (x n) / (C.layout (x n)).1)
      atTop atTop := by
    simpa only [additiveBActionLength, sub_div, div_self (additiveB_admitted_action_ratio C (hx _)).1.ne']
      using subtract_constant_large hr 1
  have hlarge := (hLq.atTop_div_const hkp).const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 5)
  apply tendsto_atTop_mono (fun n => ?_) hlarge
  have hq := (additiveB_admitted_action_ratio C (hx n)).1
  have hs : 0 ≤ rightStart C (x n) k := div_nonneg (action_length_positive C (hx n)).le hkp.le
  have hb := (original_action_point_bounds C (hx n) hs).1
  have hh : (4 / 5 : ℝ) * rightStart C (x n) k ≤ additiveBActionPoint C (x n) (rightStart C (x n) k) := by
    linarith only [hb, hq]
  have hd := div_le_div_of_nonneg_right hh hq.le
  convert hd using 1 <;> unfold rightStart <;> ring

/-- The local action ratio is bounded before choosing an original
terminal cut; one subsequence works for every later fixed cut. -/
theorem right_scalar_subsequence (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hL : Tendsto (fun n => additiveBActionLength C (x n)) atTop atTop)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ T : ℝ,
        Tendsto (fun n => rightActionLength C (x (σ n)) k T) atTop atTop ∧
        Tendsto (fun n => rightActionLength C (x (σ n)) k T /
          additiveBActionPoint C (x (σ n)) (rightStart C (x (σ n)) k)) atTop (𝓝 M) := by
  have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith only [hk₂]
  let μ := fun n => rightActionLength C (x n) k 0 /
    additiveBActionPoint C (x n) (rightStart C (x n) k)
  have hμ : ∀ n, μ n ∈ Icc (0 : ℝ) ((5 / 4 : ℝ) * k) := by
    intro n
    let L := additiveBActionLength C (x n)
    let v := additiveBActionPoint C (x n) (rightStart C (x n) k)
    have hLp : 0 < L := action_length_positive C (hx n)
    have hs : 0 ≤ rightStart C (x n) k := div_nonneg hLp.le hkp.le
    have hv : 0 < v := action_point_positive C (hx n) hs
    have hstart : rightStart C (x n) k ≤ L := div_le_self hLp.le (by linarith only [hk₂])
    have hb := (original_action_point_bounds C (hx n) hs).1
    have hprod := mul_le_mul_of_nonneg_right hb hkp.le
    have he : ((C.layout (x n)).1 + (4 / 5 : ℝ) * rightStart C (x n) k) * (k : ℝ) =
        (C.layout (x n)).1 * (k : ℝ) + (4 / 5 : ℝ) * L := by
      unfold rightStart L
      field_simp
      <;> ring
    rw [he] at hprod
    change 0 ≤ (L - rightStart C (x n) k - 0) / v ∧
      (L - rightStart C (x n) k - 0) / v ≤ (5 / 4 : ℝ) * k
    refine ⟨div_nonneg (by linarith only [hstart]) hv.le, (div_le_iff₀ hv).mpr ?_⟩
    have hqk := mul_pos (additiveB_admitted_action_ratio C (hx n)).1 hkp
    change ((C.layout (x n)).1 * (k : ℝ) + (4 / 5 : ℝ) * L) ≤ v * (k : ℝ) at hprod
    nlinarith only [hprod, hqk, hs]
  obtain ⟨M, hM, σ, hσ, hconv⟩ := isCompact_Icc.tendsto_subseq hμ
  refine ⟨σ, hσ, M, hM.1, ?_⟩
  intro T
  have hLσ := hL.comp hσ.tendsto_atTop
  have hc : 0 < 1 - 1 / (k : ℝ) := by
    have hh : 1 / (k : ℝ) < 1 := (div_lt_one hkp).mpr (by linarith only [hk₂])
    linarith only [hh]
  have hclock : Tendsto (fun n => rightActionLength C (x (σ n)) k T) atTop atTop := by
    convert subtract_constant_large (hLσ.atTop_mul_const hc) T using 1
    funext n
    dsimp only [rightActionLength, rightStart, Function.comp_apply]
    ring
  refine ⟨hclock, ?_⟩
  have hv := (right_physical_inner_large C x hx hL k (by omega)).comp hσ.tendsto_atTop
  have hcut : Tendsto (fun n => T / additiveBActionPoint C (x (σ n))
      (rightStart C (x (σ n)) k)) atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds.div_atTop hv
  convert hconv.sub hcut using 1
  · funext n
    dsimp only [μ, rightActionLength, Function.comp_apply]
    ring
  · simp only [sub_zero]

end Hilbert16.RawPackets.AdditiveBActionNormalization
