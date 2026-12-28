import Batteries.Tactic.OpenPrivate
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ProfileBounds
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # A uniform middle-state estimate at arbitrary additive clock ratios

The old forcing estimate is applied to exponentially small original fast
profiles. Integration retains the same fixed state tube and all signed
profile factors.
Source: 06-additive.tex:146–168; 10-terminal.tex:973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology
open private middle_state_forcing middle_oscillation from
  Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference

private theorem half_rate_oscillation (f f' : ℝ → ℝ) (L T A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ u ∈ Icc T (L - T), HasDerivAt f (f' u) u)
    (hb : ∀ u ∈ Icc T (L - T),
      |f' u| ≤ A * (Real.exp (-u / 2) + Real.exp (-(L - u) / 2))) :
    ∀ u ∈ Icc T (L - T), ∀ v ∈ Icc T (L - T),
      |f u - f v| ≤ 8 * A * Real.exp (-T / 2) := by
  have hmem (s : ℝ) (hs : s ∈ Icc (T / 2) (L / 2 - T / 2)) :
      2 * s ∈ Icc T (L - T) := by constructor <;> linarith only [hs.1, hs.2]
  have hd (s : ℝ) (hs : s ∈ Icc (T / 2) (L / 2 - T / 2)) :
      HasDerivAt (fun s => f (2 * s)) (2 * f' (2 * s)) s := by
    simpa only [Function.comp_def, mul_one, mul_comm (f' (2 * s)) 2] using
      (hf (2 * s) (hmem s hs)).comp s ((hasDerivAt_id s).const_mul 2)
  have hbound (s : ℝ) (hs : s ∈ Icc (T / 2) (L / 2 - T / 2)) :
      |2 * f' (2 * s)| ≤ (2 * A) * (Real.exp (-s) + Real.exp (-(L / 2 - s))) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hh := mul_le_mul_of_nonneg_left (hb (2 * s) (hmem s hs)) (by norm_num : (0 : ℝ) ≤ 2)
    have h1 : -(2 * s) / 2 = -s := by ring
    have h2 : -(L - 2 * s) / 2 = -(L / 2 - s) := by ring
    rw [h1, h2] at hh
    nlinarith only [hh]
  have ho := middle_oscillation (fun s => f (2 * s)) (fun s => 2 * f' (2 * s))
    (L / 2) (T / 2) (2 * A) (by positivity) hd hbound
  intro u hu v hv
  have hu' : u / 2 ∈ Icc (T / 2) (L / 2 - T / 2) := by
    constructor <;> linarith only [hu.1, hu.2]
  have hv' : v / 2 ∈ Icc (T / 2) (L / 2 - T / 2) := by
    constructor <;> linarith only [hv.1, hv.2]
  have hh := ho (u / 2) hu' (v / 2) hv'
  rw [show 2 * (u / 2) = u by ring, show 2 * (v / 2) = v by ring,
    show 4 * (2 * A) = 8 * A by ring, show -(T / 2) = -T / 2 by ring] at hh
  exact hh

/-- The growing middle interval has uniformly small original fast profiles
and small state oscillation. Its fixed constants do not require a bound on
the action ratio. -/
theorem additiveB_unbounded_middle_concentration
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (hsource : AdditiveBSourceRoom C) :
    ∃ A : ℝ, 0 < A ∧ ∃ D : ℝ, 0 < D ∧ ∀ x ∈ K.domain,
      ∀ T : ℝ, 0 < T → 2 * T < additiveBActionLength C x →
        A * Real.exp (-T / 2) < S.profileRadius / 2 →
        ∀ u ∈ Icc T (additiveBActionLength C x - T),
          |additiveBActionState C x u -
            additiveBActionState C x (additiveBActionLength C x / 2)| ≤ D * Real.exp (-T / 2) ∧
          let (q, Q, δ, _, e, d, _, _) := C.layout x
          let v := additiveBActionPoint C x u
          ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ ≤ A * Real.exp (-T / 2) ∧
            ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖ ≤ A * Real.exp (-T / 2) := by
  obtain ⟨A, hA, hp⟩ := additiveB_unbounded_profile_bounds C
  let B := 2 * (2 * S.field.bound / S.profileRadius)
  have hB : 0 < B := mul_pos (by norm_num)
    (div_pos (mul_pos (by norm_num) S.field.bound_positive) S.profileRadius_positive)
  refine ⟨A, hA, 8 * (B * A), by positivity, ?_⟩
  intro x hx T hT hL hsmall
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  let L := additiveBActionLength C x
  let E := fun u => additiveLeftProfiles S.left S.leftPower q δ (additiveBActionPoint C x u) e
  let H := fun u => additiveRightProfiles S.right S.rightPower q Q δ (additiveBActionPoint C x u) d
  have hmem (u : ℝ) (hu : u ∈ Icc T (L - T)) : u ∈ Icc (0 : ℝ) L :=
    ⟨hT.le.trans hu.1, hu.2.trans (sub_le_self _ hT.le)⟩
  have hp0 (u : ℝ) (hu : u ∈ Icc T (L - T)) :
      ‖E u‖ ≤ A * Real.exp (-u / 2) ∧ ‖H u‖ ≤ A * Real.exp (-(L - u) / 2) := by
    have hh := hp x hx u (hmem u hu)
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
    have hh := middle_state_forcing C hsource hx (hmem u hu)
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

end Hilbert16.RawPackets.AdditiveBActionNormalization
