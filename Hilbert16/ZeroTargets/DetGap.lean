import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.Blueprint.FlagGeometry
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

/-- Earlier-minus-later determination real parts diverge on room rays. -/
theorem detLog_re_gap_tendsto_atTop {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    {i l : Fin m} (hji : j ≤ i) (hjl : j ≤ l) (h : i < l)
    (hroom : ∀ᶠ u in atTop, (((u : ℝ)) : ℂ) ∈ (G.room sign j).domain) :
    Tendsto (fun u => (((G.determination sign j).logarithm i (((u : ℝ)) : ℂ)).re
      - ((G.determination sign j).logarithm l (((u : ℝ)) : ℂ)).re)) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have hgap : ∀ᶠ u in atTop, b + 2 ≤ P.referenceLog i u - P.referenceLog l u :=
    (G.gap_diverges i l h).eventually (eventually_ge_atTop (b + 2))
  have herr : ∀ᶠ u in atTop, G.error.value u < 1 :=
    G.error.tends_zero.eventually (eventually_lt_nhds zero_lt_one)
  filter_upwards [hgap, herr, hroom] with u hg he hr
  have hi := G.angular_real sign j i _ hji hr
  have hl := G.angular_real sign j l _ hjl hr
  rw [Complex.ofReal_re] at hi hl
  have e1 := (abs_le.mp hi).1
  have e2 := (abs_le.mp hl).2
  linarith

#print axioms detLog_re_gap_tendsto_atTop

/-- Deeper determination scales are little-o of shallower ones on room rays. -/
theorem detScale_ratio_tendsto_zero {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    {i l : Fin m} (hji : j ≤ i) (hjl : j ≤ l) (h : i < l)
    (hroom : ∀ᶠ u in atTop, (((u : ℝ)) : ℂ) ∈ (G.room sign j).domain) :
    Tendsto (fun u => ‖(G.determination sign j).scale l (((u : ℝ)) : ℂ)‖
      / ‖(G.determination sign j).scale i (((u : ℝ)) : ℂ)‖) atTop (𝓝 0) := by
  have hgap := detLog_re_gap_tendsto_atTop G sign j hji hjl h hroom
  have hexp : ∀ u, ‖(G.determination sign j).scale l (((u : ℝ)) : ℂ)‖
      / ‖(G.determination sign j).scale i (((u : ℝ)) : ℂ)‖
      = Real.exp (-((((G.determination sign j).logarithm i (((u : ℝ)) : ℂ)).re
        - ((G.determination sign j).logarithm l (((u : ℝ)) : ℂ)).re))) := by
    intro u
    show ‖Complex.exp ((G.determination sign j).logarithm l (((u : ℝ)) : ℂ))‖
      / ‖Complex.exp ((G.determination sign j).logarithm i (((u : ℝ)) : ℂ))‖ = _
    rw [Complex.norm_exp, Complex.norm_exp, div_eq_mul_inv, ← Real.exp_neg,
      ← Real.exp_add]
    congr 1
    ring
  have heq : (fun u => ‖(G.determination sign j).scale l (((u : ℝ)) : ℂ)‖
      / ‖(G.determination sign j).scale i (((u : ℝ)) : ℂ)‖)
      = Real.exp ∘ (fun u => -((((G.determination sign j).logarithm i
        (((u : ℝ)) : ℂ)).re
        - ((G.determination sign j).logarithm l (((u : ℝ)) : ℂ)).re))) :=
    funext hexp
  rw [heq]
  apply Real.tendsto_exp_atBot.comp
  rw [← tendsto_neg_atTop_iff]
  simpa using hgap

#print axioms detScale_ratio_tendsto_zero

/-- Deeper scales are small multiples of shallower ones on room rays. -/
theorem detScale_multiplied_littleo {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    {i l : Fin m} (hji : j ≤ i) (hjl : j ≤ l) (h : i < l)
    (ε : ℝ) (hε : 0 < ε)
    (hroom : ∀ᶠ u in atTop, (((u : ℝ)) : ℂ) ∈ (G.room sign j).domain) :
    ∀ᶠ u in atTop, (((G.determination sign j).scale l (((u : ℝ)) : ℂ)).re)
      ≤ ε * (((G.determination sign j).scale i (((u : ℝ)) : ℂ)).re) := by
  have hratio := detScale_ratio_tendsto_zero G sign j hji hjl h hroom
  have hev : ∀ᶠ u in atTop, ‖(G.determination sign j).scale l (((u : ℝ)) : ℂ)‖
      / ‖(G.determination sign j).scale i (((u : ℝ)) : ℂ)‖ < ε :=
    hratio.eventually (eventually_lt_nhds hε)
  filter_upwards [hev, hroom] with u hlt hrm
  have eql : (((G.determination sign j).scale l (((u : ℝ)) : ℂ)).re)
      = ‖(G.determination sign j).scale l (((u : ℝ)) : ℂ)‖ :=
    detScale_re_eq_norm_on_ray G sign j l hjl _ hrm (Complex.ofReal_im u)
  have eqi : (((G.determination sign j).scale i (((u : ℝ)) : ℂ)).re)
      = ‖(G.determination sign j).scale i (((u : ℝ)) : ℂ)‖ :=
    detScale_re_eq_norm_on_ray G sign j i hji _ hrm (Complex.ofReal_im u)
  have posi : 0 < ‖(G.determination sign j).scale i (((u : ℝ)) : ℂ)‖ := by
    rw [← eqi]
    exact detScale_pos_on_ray G sign j i hji _ hrm (Complex.ofReal_im u)
  rw [eql, eqi]
  exact le_of_lt ((div_lt_iff₀ posi).mp hlt)

#print axioms detScale_multiplied_littleo

/-- Vanishing moduli are eventually bounded by one. -/
theorem error_le_one_eventually {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) :
    ∀ᶠ u in atTop, G.error.value u ≤ 1 := by
  have h : ∀ᶠ u in atTop, G.error.value u < 1 :=
    G.error.tends_zero.eventually (eventually_lt_nhds zero_lt_one)
  filter_upwards [h] with u hu using hu.le

#print axioms error_le_one_eventually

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

#print axioms detScale_le_pathScale_exp_err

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

#print axioms pathScale_le_detScale_exp_err

end Hilbert16.ZeroTargets
