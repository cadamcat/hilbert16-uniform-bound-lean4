import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.ZeroTargets.DetPositivity
/-
Zero subtrees: determination logarithm gaps diverge on room rays.

Mathematical names only. On a band room the determination logarithms track
the path reference logarithms up to the vanishing modulus, while earlier
minus later reference logs diverge. Hence earlier minus later
determination real parts diverge along the room's real ray: deeper scales
are little-o of shallower ones at determination level, absorbing fixed
multiples in the growth transfer. Source: 03-separation.tex:1335–1407.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Vanishing moduli are eventually bounded by one. -/
theorem error_le_one_eventually {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) :
    ∀ᶠ u in atTop, G.error.value u ≤ 1 := by
  have h : ∀ᶠ u in atTop, G.error.value u < 1 :=
    G.error.tends_zero.eventually (eventually_lt_nhds zero_lt_one)
  filter_upwards [h] with u hu using hu.le

/-- Determination scales are bounded by path scales up to an error factor. -/
theorem detScale_le_pathScale_exp_err {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j i : Fin m)
    (hji : j ≤ i) (u : ℝ)
    (hr : (((u : ℝ)) : ℂ) ∈ (G.room sign j).domain)
    (herr : G.error.value u ≤ 1) :
    (((G.determination sign j).scale i (((u : ℝ)) : ℂ)).re)
      ≤ Real.exp 1 * P.scale i u := by
  have h2 : |((G.determination sign j).logarithm i (((u : ℝ)) : ℂ)).re
      - P.referenceLog i u| ≤ G.error.value u := by
    have h := G.angular_real sign j i _ hji hr
    rwa [Complex.ofReal_re] at h
  have happ2 := (abs_le.mp h2).2
  have hpath : P.scale i u = Real.exp (P.referenceLog i u) := rfl
  calc (((G.determination sign j).scale i (((u : ℝ)) : ℂ)).re)
      ≤ ‖(G.determination sign j).scale i (((u : ℝ)) : ℂ)‖ :=
        le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
    _ = Real.exp (((G.determination sign j).logarithm i (((u : ℝ)) : ℂ)).re) := by
        show ‖Complex.exp _‖ = _
        rw [Complex.norm_exp]
    _ ≤ Real.exp (P.referenceLog i u + G.error.value u) := by
        apply Real.exp_le_exp.mpr
        linarith
    _ = Real.exp (P.referenceLog i u) * Real.exp (G.error.value u) := by
        rw [Real.exp_add]
    _ ≤ Real.exp (P.referenceLog i u) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr herr) (Real.exp_pos _).le
    _ = Real.exp 1 * P.scale i u := by
        rw [hpath]
        ring

/-- Path scales are bounded by determination scales up to an error factor. -/
theorem pathScale_le_detScale_exp_err {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j i : Fin m)
    (hji : j ≤ i) (u : ℝ)
    (hr : (((u : ℝ)) : ℂ) ∈ (G.room sign j).domain)
    (herr : G.error.value u ≤ 1) :
    P.scale i u
      ≤ Real.exp 1 * (((G.determination sign j).scale i (((u : ℝ)) : ℂ)).re) := by
  have h2 : |((G.determination sign j).logarithm i (((u : ℝ)) : ℂ)).re
      - P.referenceLog i u| ≤ G.error.value u := by
    have h := G.angular_real sign j i _ hji hr
    rwa [Complex.ofReal_re] at h
  have hle : P.referenceLog i u
      ≤ (((G.determination sign j).logarithm i (((u : ℝ)) : ℂ)).re)
        + G.error.value u := by
    have hlow := (abs_le.mp h2).1
    linarith
  have hpath : P.scale i u = Real.exp (P.referenceLog i u) := rfl
  have him0 := detScale_im_eq_zero_on_ray G sign j i hji _ hr (Complex.ofReal_im u)
  have hlog : (G.determination sign j).logarithm i (((u : ℝ)) : ℂ)
      = (((((G.determination sign j).logarithm i (((u : ℝ)) : ℂ)).re : ℝ)) : ℂ) := by
    apply Complex.ext
    · rfl
    · rw [him0]
      rfl
  have hsc : (G.determination sign j).scale i (((u : ℝ)) : ℂ)
      = Complex.exp (((((G.determination sign j).logarithm i (((u : ℝ)) : ℂ)).re : ℝ)) : ℂ) :=
    congrArg Complex.exp hlog
  have hre : (((G.determination sign j).scale i (((u : ℝ)) : ℂ)).re)
      = Real.exp (((G.determination sign j).logarithm i (((u : ℝ)) : ℂ)).re) := by
    rw [hsc, ← Complex.ofReal_exp, Complex.ofReal_re]
  calc P.scale i u = Real.exp (P.referenceLog i u) := hpath
    _ ≤ Real.exp ((((G.determination sign j).logarithm i (((u : ℝ)) : ℂ)).re)
        + G.error.value u) := by
        apply Real.exp_le_exp.mpr
        linarith [hle]
    _ = Real.exp (((G.determination sign j).logarithm i (((u : ℝ)) : ℂ)).re)
        * Real.exp (G.error.value u) := by
        rw [Real.exp_add]
    _ ≤ Real.exp (((G.determination sign j).logarithm i (((u : ℝ)) : ℂ)).re)
        * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr herr) (Real.exp_pos _).le
    _ = Real.exp 1 * (((G.determination sign j).scale i (((u : ℝ)) : ℂ)).re) := by
        rw [← hre]
        ring

end Hilbert16.ZeroTargets
