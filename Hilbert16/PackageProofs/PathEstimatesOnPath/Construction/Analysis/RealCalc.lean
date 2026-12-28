import Hilbert16.Blueprint.Controls
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.DerivBounds
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.ExponentialDerivatives
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.InverseDerivatives
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.LineDerivatives
/-!
# Polylogarithmic jet bounds for real functions

`JetsAt S C P g u` says that the derivatives of orders `1..S` of `g` at `u`
are bounded by `C g(u) (1 + log g(u))^P`. The class is closed under sums,
products and exponentials, with explicit constants.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set Filter
open scoped Topology

/-- The polylogarithmic weight `(1 + log x)^P`. -/
def plog (P : ℕ) (x : ℝ) : ℝ := (1 + Real.log x) ^ P

theorem one_le_one_add_log {x : ℝ} (hx : 1 ≤ x) : 1 ≤ 1 + Real.log x := by
  have := Real.log_nonneg hx; linarith

theorem one_le_plog {x : ℝ} (hx : 1 ≤ x) (P : ℕ) : 1 ≤ plog P x :=
  one_le_pow₀ (one_le_one_add_log hx)

theorem plog_nonneg {x : ℝ} (hx : 1 ≤ x) (P : ℕ) : 0 ≤ plog P x :=
  zero_le_one.trans (one_le_plog hx P)

theorem plog_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (P : ℕ) : plog P x ≤ plog P y := by
  unfold plog
  apply pow_le_pow_left₀ (by linarith [one_le_one_add_log hx])
  have := Real.log_le_log (by linarith) hxy
  linarith

theorem plog_mono_pow {x : ℝ} (hx : 1 ≤ x) {P P' : ℕ} (h : P ≤ P') : plog P x ≤ plog P' x :=
  pow_le_pow_right₀ (one_le_one_add_log hx) h

theorem plog_add (P P' : ℕ) (x : ℝ) : plog (P + P') x = plog P x * plog P' x := by
  unfold plog; rw [pow_add]

theorem plog_mul (P P' : ℕ) (x : ℝ) : plog (P * P') x = (plog P x) ^ P' := by
  unfold plog; rw [pow_mul]

theorem plog_exp (P : ℕ) (h : ℝ) : plog P (Real.exp h) = (1 + h) ^ P := by
  unfold plog; rw [Real.log_exp]

/-- `x (1 + log x)^P ≤ (1 + x)^(P + 1)`. -/
theorem mul_plog_le {x : ℝ} (hx : 1 ≤ x) (P : ℕ) : x * plog P x ≤ (1 + x) ^ (P + 1) := by
  have hlog : Real.log x ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h1 : 1 + Real.log x ≤ 1 + x := by linarith
  have h0 : 0 ≤ 1 + Real.log x := by linarith [one_le_one_add_log hx]
  rw [pow_succ']
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ h0 h1 P) (pow_nonneg h0 P) (by linarith)

/-- Jet bounds of orders `1..S`. -/
def JetsAt (S : ℕ) (C : ℝ) (P : ℕ) (g : ℝ → ℝ) (u : ℝ) : Prop :=
  ∀ r, 1 ≤ r → r ≤ S → |iteratedDeriv r g u| ≤ C * g u * plog P (g u)

/-- Global smoothness of all finite orders. -/
def Smooth (g : ℝ → ℝ) : Prop := ∀ n : ℕ, ContDiff ℝ n g

theorem Smooth.contDiffAt {g : ℝ → ℝ} (hg : Smooth g) (n : ℕ) (u : ℝ) : ContDiffAt ℝ n g u :=
  (hg n).contDiffAt

theorem Smooth.add {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g) : Smooth (fun t => f t + g t) :=
  fun n => (hf n).add (hg n)

theorem Smooth.sub {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g) : Smooth (fun t => f t - g t) :=
  fun n => (hf n).sub (hg n)

theorem Smooth.mul {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g) : Smooth (fun t => f t * g t) :=
  fun n => (hf n).mul (hg n)

theorem Smooth.exp {f : ℝ → ℝ} (hf : Smooth f) : Smooth (fun t => Real.exp (f t)) :=
  fun n => Real.contDiff_exp.comp (hf n)

theorem Smooth.const_mul {f : ℝ → ℝ} (hf : Smooth f) (c : ℝ) : Smooth (fun t => c * f t) :=
  fun n => contDiff_const.mul (hf n)

theorem Smooth.const (c : ℝ) : Smooth (fun _ => c) := fun _ => contDiff_const

theorem Smooth.id : Smooth (fun t : ℝ => t) := fun _ => contDiff_id

theorem JetsAt.mono {S : ℕ} {C C' : ℝ} {P P' : ℕ} {g : ℝ → ℝ} {u : ℝ} (h : JetsAt S C P g u)
    (hC : C ≤ C') (hP : P ≤ P') (hg : 1 ≤ g u) : JetsAt S C' P' g u := by
  intro r hr hrS
  have hr' := h r hr hrS
  have hpl := plog_mono_pow hg hP
  have h1 := one_le_plog hg P
  have hg0 : 0 < g u := by linarith
  have hC0 : 0 ≤ C := by
    by_contra hneg
    push Not at hneg
    have : C * g u * plog P (g u) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hg0) (by linarith)
    linarith [abs_nonneg (iteratedDeriv r g u)]
  refine hr'.trans ?_
  calc C * g u * plog P (g u) ≤ C' * g u * plog P (g u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hg0.le) (by linarith)
    _ ≤ C' * g u * plog P' (g u) :=
        mul_le_mul_of_nonneg_left hpl (mul_nonneg (hC0.trans hC) hg0.le)

/-- Real derivatives of a real function agree with those of its complex
coercion. -/
theorem iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : Smooth f) (r : ℕ) (u : ℝ) :
    iteratedDeriv r (fun t => (f t : ℂ)) u = ((iteratedDeriv r f u : ℝ) : ℂ) := by
  rw [← realJet_eq_iteratedDeriv]
  exact realJet_ofReal hf r u

theorem norm_iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : Smooth f) (r : ℕ) (u : ℝ) :
    ‖iteratedDeriv r (fun t => (f t : ℂ)) u‖ = |iteratedDeriv r f u| := by
  rw [iteratedDeriv_ofReal hf, Complex.norm_real, Real.norm_eq_abs]

/-- Real Leibniz bound for the exponential. -/
theorem abs_iteratedDeriv_exp_le {h : ℝ → ℝ} (hh : Smooth h) (n : ℕ) (u : ℝ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ t, 1 ≤ t → t ≤ n → |iteratedDeriv t h u| ≤ M) :
    |iteratedDeriv n (fun t => Real.exp (h t)) u| ≤
      Real.exp (h u) * ((n.factorial : ℝ) * 4 ^ n * (1 + M) ^ n) := by
  have hsm : Smooth (fun t => Real.exp (h t)) := hh.exp
  rw [← norm_iteratedDeriv_ofReal hsm]
  have hfun : (fun t => ((Real.exp (h t) : ℝ) : ℂ)) = fun t => Complex.exp ((h t : ℂ)) := by
    funext t; rw [Complex.ofReal_exp]
  rw [hfun]
  have hH : ∀ k : ℕ, ContDiffOn ℝ k (fun t => (h t : ℂ)) univ := fun k =>
    (Complex.ofRealCLM.contDiff.comp (hh k)).contDiffOn
  have := norm_iteratedDeriv_cexp_le (𝕜 := ℝ) isOpen_univ hH (mem_univ u) n hM0
    (fun t ht1 htn => by rw [norm_iteratedDeriv_ofReal hh]; exact hM t ht1 htn)
  rwa [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at this

/-- Real Leibniz bound for the inverse of a positive function. -/
theorem abs_iteratedDeriv_inv_le {h : ℝ → ℝ} (hh : Smooth h) (hpos : ∀ t, 0 < h t) (n : ℕ)
    (u : ℝ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t, 1 ≤ t → t ≤ n → |iteratedDeriv t h u| ≤ M * h u) :
    |iteratedDeriv n (fun t => (h t)⁻¹) u| ≤
      (h u)⁻¹ * ((n.factorial : ℝ) * 4 ^ n * (1 + M) ^ n) := by
  have hsm : Smooth (fun t => (h t)⁻¹) := fun k =>
    (hh k).inv (fun t => (hpos t).ne')
  rw [← norm_iteratedDeriv_ofReal hsm]
  have hfun : (fun t => (((h t)⁻¹ : ℝ) : ℂ)) = fun t => ((h t : ℂ))⁻¹ := by
    funext t; rw [Complex.ofReal_inv]
  rw [hfun]
  have hH : ∀ k : ℕ, ContDiffOn ℝ k (fun t => (h t : ℂ)) univ := fun k =>
    (Complex.ofRealCLM.contDiff.comp (hh k)).contDiffOn
  have := norm_iteratedDeriv_inv_le (𝕜 := ℝ) isOpen_univ hH
    (fun t _ => Complex.ofReal_ne_zero.2 (hpos t).ne') (mem_univ u) n hM0
    (fun t ht1 htn => by
      rw [norm_iteratedDeriv_ofReal hh, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hpos u)]
      exact hM t ht1 htn)
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos u)] at this

/-- Real Leibniz bound for products. -/
theorem abs_iteratedDeriv_mul_le {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g) (n : ℕ) (u : ℝ) :
    |iteratedDeriv n (fun t => f t * g t) u| ≤
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * |iteratedDeriv i f u| * |iteratedDeriv (n - i) g u| := by
  rw [show (fun t => f t * g t) = f * g from rfl,
    iteratedDeriv_mul (hf.contDiffAt n u) (hg.contDiffAt n u)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_mul, abs_mul, Nat.abs_cast]

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
