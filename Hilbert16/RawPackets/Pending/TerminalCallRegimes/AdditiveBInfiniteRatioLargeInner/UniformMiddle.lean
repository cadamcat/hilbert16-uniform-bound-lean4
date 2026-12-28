import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.AdditiveBWorkingRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OriginalTube
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.FastProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Oscillation
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.StateForcing
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # A uniform middle reference at a large additive inner clock

The reference state is selected using the original working room before
any accuracy or fixed action cut. The fast-tail and integrated forcing
bounds require no upper bound on the total clock ratio.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

private theorem half_rate_small (A ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ A * Real.exp (-T / 2) < ε := by
  have ht : Tendsto (fun t : ℝ => A * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul A
  obtain ⟨t, htpos, htε⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (ht.eventually (gt_mem_nhds hε))).exists
  refine ⟨2 * t, by positivity, ?_⟩
  convert htε using 1 <;> congr 1 <;> ring

private theorem large_inner_concentration {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (hsource : AdditiveBSourceRoom C) :
    ∃ q₀ A : ℝ, 0 < A ∧ ∃ D : ℝ, 0 < D ∧ ∀ x ∈ K.domain,
      q₀ < (C.layout x).1 →
      ∀ T : ℝ, 0 < T → 2 * T < additiveBActionLength C x →
        A * Real.exp (-T / 2) < S.profileRadius / 2 →
        ∀ u ∈ Icc T (additiveBActionLength C x - T),
          |additiveBActionState C x u -
            additiveBActionState C x (additiveBActionLength C x / 2)| ≤ D * Real.exp (-T / 2) ∧
          let (q, Q, δ, _, e, d, _, _) := C.layout x
          let v := additiveBActionPoint C x u
          ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ ≤ A * Real.exp (-T / 2) ∧
            ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖ ≤ A * Real.exp (-T / 2) := by
  obtain ⟨q₀, A, hA, hp⟩ := original_fast_profile_bounds C
  let B := 2 * (2 * S.field.bound / S.profileRadius)
  have hB : 0 < B := mul_pos (by norm_num)
    (div_pos (mul_pos (by norm_num) S.field.bound_positive) S.profileRadius_positive)
  refine ⟨q₀, A, hA, 8 * (B * A), by positivity, ?_⟩
  intro x hx hR T hT hL hsmall
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  let L := additiveBActionLength C x
  let E := fun u => additiveLeftProfiles S.left S.leftPower q δ (additiveBActionPoint C x u) e
  let H := fun u => additiveRightProfiles S.right S.rightPower q Q δ (additiveBActionPoint C x u) d
  have hmem (u : ℝ) (hu : u ∈ Icc T (L - T)) : u ∈ Icc (0 : ℝ) L :=
    ⟨hT.le.trans hu.1, hu.2.trans (sub_le_self _ hT.le)⟩
  have hp0 (u : ℝ) (hu : u ∈ Icc T (L - T)) :
      ‖E u‖ ≤ A * Real.exp (-u / 2) ∧ ‖H u‖ ≤ A * Real.exp (-(L - u) / 2) := by
    have hh := hp x hx hR u (hmem u hu)
    simpa only [hl] using hh
  have hpT (u : ℝ) (hu : u ∈ Icc T (L - T)) :
      ‖E u‖ ≤ A * Real.exp (-T / 2) ∧ ‖H u‖ ≤ A * Real.exp (-T / 2) := by
    have hh := hp0 u hu
    constructor
    · exact hh.1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hu.1])) hA.le)
    · exact hh.2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hu.2])) hA.le)
  have hbound (u : ℝ) (hu : u ∈ Icc T (L - T)) :
      |deriv (additiveBActionState C x) u| ≤
        (B * A) * (Real.exp (-u / 2) + Real.exp (-(L - u) / 2)) := by
    have hh := original_state_forcing C hsource hx (hmem u hu)
    simp only [hl] at hh
    have hb : |deriv (additiveBActionState C x) u| ≤ B * (‖E u‖ + ‖H u‖) :=
      hh ((hpT u hu).1.trans_lt hsmall) ((hpT u hu).2.trans_lt hsmall)
    calc
      _ ≤ B * (‖E u‖ + ‖H u‖) := hb
      _ ≤ B * (A * Real.exp (-u / 2) + A * Real.exp (-(L - u) / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hp0 u hu).1 (hp0 u hu).2) hB.le
      _ = _ := by ring
  have hd (u : ℝ) (hu : u ∈ Icc T (L - T)) :
      HasDerivAt (additiveBActionState C x) (deriv (additiveBActionState C x) u) u :=
    (additiveB_action_state_derivative C hx (hmem u hu)).differentiableAt.hasDerivAt
  have ho := half_rate_oscillation (additiveBActionState C x) (deriv (additiveBActionState C x))
    L T (B * A) (mul_pos hB hA).le hd hbound
  have hmid : L / 2 ∈ Icc T (L - T) := ⟨by linarith only [hL], by linarith only [hL]⟩
  intro u hu
  refine ⟨ho u hu (L / 2) hmid, ?_⟩
  simpa only [hl] using hpT u hu

/-- One state uniformly approximates the entire original middle after
fixed endpoint strips are removed. The state is chosen before the strips.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–767. -/
theorem large_inner_middle_reference {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ w : ℝ,
      |w - S.stateCenter| < S.stateRadius ∧
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
        ∀ᶠ n in atTop, 2 * T < additiveBActionLength C (x (σ n)) ∧
          ∀ u ∈ Icc T (additiveBActionLength C (x (σ n)) - T),
            let (q, Q, δ, _, e, d, _, _) := C.layout (x (σ n))
            let v := additiveBActionPoint C (x (σ n)) u
            |additiveBActionState C (x (σ n)) u - w| < ε ∧
              ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ < ε ∧
              ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖ < ε := by
  have hsource := (additiveB_workingRoom_iff_source C).mp workingRoom
  have hLpos (n : ℕ) : 0 < additiveBActionLength C (x n) := by
    have hp := additiveB_admitted_action_ratio C (hx n)
    have hh := (lt_div_iff₀ hp.1).mp hp.2.2
    change 0 < (C.layout (x n)).2.1 - (C.layout (x n)).1
    linarith only [hh, hp.1]
  have hL : Tendsto (fun n => additiveBActionLength C (x n)) atTop atTop := by
    simpa only [Nat.cast_one, div_one] using additiveB_action_fraction_tendsto C x hx hq 1 (by decide)
  obtain ⟨r, hr, hrS, hstate⟩ := hsource.2
  let m : ℕ → ℝ := fun n => additiveBActionState C (x n) (additiveBActionLength C (x n) / 2)
  have hmidroom (n : ℕ) : m n ∈ Icc (S.stateCenter - r) (S.stateCenter + r) := by
    have ht := action_time_mem C (hx n)
      (show additiveBActionLength C (x n) / 2 ∈ Icc (0 : ℝ) (additiveBActionLength C (x n)) from
        ⟨by linarith only [hLpos n], by linarith only [hLpos n]⟩)
    have hs := hstate (x n) (hx n) _ ht
    change |m n - S.stateCenter| ≤ r at hs
    exact ⟨by linarith only [(abs_le.mp hs).1], by linarith only [(abs_le.mp hs).2]⟩
  obtain ⟨w, hw, σ, hσ, hconv⟩ := isCompact_Icc.tendsto_subseq hmidroom
  refine ⟨σ, hσ, w, ?_, ?_⟩
  · exact (abs_le.mpr ⟨by linarith only [hw.1], by linarith only [hw.2]⟩).trans_lt hrS
  obtain ⟨q₀, A, hA, D, hD, hmiddle⟩ := large_inner_concentration C hsource
  intro ε hε
  obtain ⟨T₁, hT₁, hsmallA⟩ := half_rate_small A (min ε (S.profileRadius / 2))
    (lt_min hε (half_pos S.profileRadius_positive))
  obtain ⟨T₂, hT₂, hsmallD⟩ := half_rate_small D (ε / 2) (half_pos hε)
  let T := max T₁ T₂
  have hT : 0 < T := hT₁.trans_le (le_max_left _ _)
  have hAt : A * Real.exp (-T / 2) < min ε (S.profileRadius / 2) :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by have h := le_max_left T₁ T₂; dsimp only [T]; linarith only [h])) hA.le).trans_lt hsmallA
  have hDt : D * Real.exp (-T / 2) < ε / 2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by have h := le_max_right T₁ T₂; dsimp only [T]; linarith only [h])) hD.le).trans_lt hsmallD
  have hnear : ∀ᶠ n in atTop, |m (σ n) - w| < ε / 2 := by
    simpa only [Function.comp_apply, Real.dist_eq] using
      Metric.tendsto_nhds.mp hconv (ε / 2) (half_pos hε)
  refine ⟨T, hT, ?_⟩
  filter_upwards [(hq.comp hσ.tendsto_atTop).eventually_gt_atTop q₀,
    (hL.comp hσ.tendsto_atTop).eventually_gt_atTop (2 * T), hnear] with n hnR hnL hnw
  refine ⟨hnL, ?_⟩
  intro u hu
  have hb := hmiddle (x (σ n)) (hx (σ n)) hnR T hT hnL
    (hAt.trans_le (min_le_right _ _)) u hu
  rcases hl : C.layout (x (σ n)) with ⟨q, Q, δ, χ, e, d, z, η⟩
  simp only [hl] at hb ⊢
  refine ⟨?_, hb.2.1.trans_lt (hAt.trans_le (min_le_left _ _)),
    hb.2.2.trans_lt (hAt.trans_le (min_le_left _ _))⟩
  have he : |additiveBActionState C (x (σ n)) u - w| ≤
      |additiveBActionState C (x (σ n)) u - m (σ n)| + |m (σ n) - w| :=
    abs_sub_le _ _ _
  have ho : |additiveBActionState C (x (σ n)) u - m (σ n)| < ε / 2 := hb.1.trans_lt hDt
  linarith only [he, ho, hnw]

end Hilbert16.RawPackets.AdditiveBActionNormalization
