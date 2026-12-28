import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.TerminalModels.StateEuler
/-! # Regular analytic linearizers for factored simple scalar roots -/

noncomputable section

namespace Hilbert16.TerminalModels

open scoped Topology
open Filter

variable {n : ℕ}

theorem analyticAt_zeroState (j : Fin n) (x : Fin n → ℝ) :
    AnalyticAt ℝ (zeroState j) x := by
  classical
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i => if i = j then 0 else ContinuousLinearMap.proj i
  have heq : zeroState j = L := by
    funext y i
    by_cases hi : i = j
    · subst i; simp [zeroState, L]
    · simp [zeroState, L, hi]
  rw [heq]
  exact L.analyticAt x

/-- A joint analytic unit in the factorization `f = z * u` gives a joint
analytic coordinate with derivative one along the whole root slice and
the exact linearization identity throughout an open neighborhood.
Source: 10-terminal.tex:199–211. -/
theorem analytic_simple_root_linearizer (u : (Fin n → ℝ) → ℝ)
    (j : Fin n) (hu : AnalyticAt ℝ u 0) (hu0 : u 0 ≠ 0) :
    ∃ ψ : (Fin n → ℝ) → ℝ, AnalyticAt ℝ ψ 0 ∧
      (∀ x, ψ x = 0 ↔ x j = 0) ∧
      ∀ᶠ x in 𝓝 0,
        fderiv ℝ ψ x (Pi.single j 1) * (x j * u x) =
          u (zeroState j x) * ψ x ∧
        fderiv ℝ ψ x (Pi.single j 1) ≠ 0 ∧
        (x j = 0 → fderiv ℝ ψ x (Pi.single j 1) = 1) := by
  let b := fun x => u (zeroState j x)
  let q := fun x => b x / u x - 1
  have hb : AnalyticAt ℝ b 0 := by
    apply AnalyticAt.comp (g := u) (f := zeroState j)
    · simpa [zeroState] using hu
    · exact analyticAt_zeroState j 0
  have hq : AnalyticAt ℝ q 0 := (hb.div hu hu0).sub analyticAt_const
  have hune : ∀ᶠ x in 𝓝 0, u x ≠ 0 := hu.continuousAt.eventually_ne hu0
  have hbne : ∀ᶠ x in 𝓝 0, b x ≠ 0 := hb.continuousAt.eventually_ne (by
    simpa [b, zeroState] using hu0)
  have hqzero : ∀ᶠ x in 𝓝 0, q (zeroState j x) = 0 := by
    filter_upwards [hbne] with x hx
    have hidem : zeroState j (zeroState j x) = zeroState j x := by
      ext i
      simp [zeroState]
    change u (zeroState j (zeroState j x)) / u (zeroState j x) - 1 = 0
    rw [hidem, div_self hx, sub_self]
  obtain ⟨H, hH, hHslice, hEuler⟩ := analytic_state_euler_primitive q j hq hqzero
  let ψ := fun x : Fin n → ℝ => x j * Real.exp (H x)
  have hproj : AnalyticAt ℝ (fun x : Fin n → ℝ => x j) 0 :=
    (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).analyticAt 0
  have hψ : AnalyticAt ℝ ψ 0 := hproj.mul hH.rexp'
  have hderiv : ∀ᶠ x in 𝓝 0,
      fderiv ℝ ψ x (Pi.single j 1) =
        Real.exp (H x) + x j * Real.exp (H x) * fderiv ℝ H x (Pi.single j 1) := by
    filter_upwards [hH.eventually_analyticAt] with x hx
    have hd := ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt).mul
      hx.differentiableAt.hasFDerivAt.exp
    rw [show fderiv ℝ ψ x = _ from hd.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul]
    ring
  have hHzero : H 0 = 0 := by simpa [zeroState] using hHslice 0
  have hd0 : fderiv ℝ ψ 0 (Pi.single j 1) = 1 := by
    simpa [hHzero] using hderiv.self_of_nhds
  have hderivcont : ContinuousAt (fun x => fderiv ℝ ψ x (Pi.single j 1)) 0 :=
    (hψ.fderiv.continuousAt).clm_apply continuousAt_const
  have hdne : ∀ᶠ x in 𝓝 0, fderiv ℝ ψ x (Pi.single j 1) ≠ 0 :=
    hderivcont.eventually_ne (by rw [hd0]; norm_num)
  refine ⟨ψ, hψ, ?_, ?_⟩
  · intro x
    simp [ψ, Real.exp_ne_zero]
  · filter_upwards [hderiv, hEuler, hune, hdne] with x hd hE hux hnonzero
    refine ⟨?_, hnonzero, ?_⟩
    · rw [hd]
      have hmul : (1 + x j * fderiv ℝ H x (Pi.single j 1)) * u x = b x := by
        rw [← hE]
        dsimp [q]
        field_simp
        ring
      dsimp [ψ]
      calc
        (Real.exp (H x) + x j * Real.exp (H x) * fderiv ℝ H x (Pi.single j 1)) *
            (x j * u x) =
          x j * Real.exp (H x) *
            ((1 + x j * fderiv ℝ H x (Pi.single j 1)) * u x) := by ring
        _ = u (zeroState j x) * (x j * Real.exp (H x)) := by rw [hmul]; ring
    · intro hxzero
      have hz : zeroState j x = x := by
        ext i
        by_cases hi : i = j
        · subst i; simp [zeroState, hxzero]
        · simp [zeroState, hi]
      have hHx : H x = 0 := by simpa only [hz] using hHslice x
      simp [hd, hxzero, hHx]

#print axioms analytic_simple_root_linearizer

end Hilbert16.TerminalModels
