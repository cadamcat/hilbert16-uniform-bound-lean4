import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
/-!
# Real jets of holomorphic functions, Cauchy estimates and vertical Taylor bounds

Real derivatives of the restriction of a holomorphic function to the real line
are its complex derivatives. Cauchy's estimate bounds complex derivatives on
discs, and Taylor's theorem along a segment bounds the Taylor remainder by the
next derivative.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Complex Set Filter Metric
open scoped Topology Nat
open Hilbert16.Blueprint

theorem realJet_succ (k : ℕ) (f : ℝ → ℂ) : realJet (k + 1) f = deriv (realJet k f) := by
  simp only [realJet, Function.iterate_succ', Function.comp_apply]

theorem deriv_ofReal_comp (h : ℝ → ℝ) :
    deriv (fun t => (h t : ℂ)) = fun t => ((deriv h t : ℝ) : ℂ) := by
  funext t
  by_cases hd : DifferentiableAt ℝ h t
  · exact hd.hasDerivAt.ofReal_comp.deriv
  · have : ¬DifferentiableAt ℝ (fun t => (h t : ℂ)) t := by
      intro hc
      apply hd
      have := (Complex.reCLM.differentiableAt).comp t hc
      simpa [Function.comp_def] using this
    rw [deriv_zero_of_not_differentiableAt this, deriv_zero_of_not_differentiableAt hd]
    simp

/-- Real jets of real-valued functions, viewed as complex-valued. -/
theorem realJet_ofReal (k : ℕ) (h : ℝ → ℝ) :
    realJet k (fun t => (h t : ℂ)) = fun t => ((iteratedDeriv k h t : ℝ) : ℂ) := by
  induction k with
  | zero => funext t; simp [realJet]
  | succ k ih =>
    rw [realJet_succ, ih, deriv_ofReal_comp, iteratedDeriv_succ]

/-- Real jets of the real restriction of a holomorphic function are its complex derivatives. -/
theorem realJet_restrict {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (k : ℕ) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    realJet k (fun t : ℝ => f t) x = iteratedDeriv k f x := by
  induction k generalizing x with
  | zero => simp [realJet]
  | succ k ih =>
    have hU' : IsOpen ((fun t : ℝ => (t : ℂ)) ⁻¹' U) := hU.preimage Complex.continuous_ofReal
    have hev : realJet k (fun t : ℝ => f t) =ᶠ[𝓝 x] fun t => iteratedDeriv k f t := by
      filter_upwards [hU'.mem_nhds hx] with t ht
      exact ih ht
    have han : AnalyticAt ℂ (iteratedDeriv k f) x := by
      rw [iteratedDeriv_eq_iterate]; exact (hf.iterated_deriv k) x hx
    rw [realJet_succ, hev.deriv_eq, han.differentiableAt.hasDerivAt.comp_ofReal.deriv,
      iteratedDeriv_succ]

/-- Cauchy's estimate for a function analytic on a neighborhood of a closed disc. -/
theorem norm_iteratedDeriv_le_of_closedBall {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) {z : ℂ} {R M : ℝ} (hR : 0 < R) (hball : closedBall z R ⊆ U)
    (hM : ∀ w ∈ closedBall z R, ‖f w‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k f z‖ ≤ k ! * M / R ^ k := by
  have hd : DiffContOnCl ℂ f (ball z R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hR.ne']
    exact fun w hw => (hf w (hball hw)).differentiableAt.differentiableWithinAt
  exact norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hd
    (fun w hw => hM w (sphere_subset_closedBall hw))

/-- Taylor's theorem along a complex segment, with the next derivative bounded on it. -/
theorem norm_taylor_segment_le {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) {z w : ℂ} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, z + (t : ℂ) * w ∈ U)
    (m : ℕ) {B : ℝ} (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (m + 1) f (z + (t : ℂ) * w)‖ ≤ B) :
    ‖f (z + w) - ∑ k ∈ Finset.range (m + 1), w ^ k / (k ! : ℂ) * iteratedDeriv k f z‖ ≤
      B * ‖w‖ ^ (m + 1) / m ! := by
  set g : ℝ → ℂ := fun t => f (z + (t : ℂ) * w)
  set V : Set ℝ := (fun t : ℝ => z + (t : ℂ) * w) ⁻¹' U
  have hV : IsOpen V := hU.preimage (by fun_prop)
  have hIcc : Icc (0 : ℝ) 1 ⊆ V := fun t ht => hseg t ht
  -- derivatives of `g`
  have hderiv : ∀ k, ∀ t ∈ V, iteratedDeriv k g t = w ^ k * iteratedDeriv k f (z + (t : ℂ) * w) := by
    intro k
    induction k with
    | zero => intro t _; simp [g]
    | succ k ih =>
      intro t ht
      have hev : iteratedDeriv k g =ᶠ[𝓝 t] fun s => w ^ k * iteratedDeriv k f (z + (s : ℂ) * w) := by
        filter_upwards [hV.mem_nhds ht] with s hs
        exact ih s hs
      have han : AnalyticAt ℂ (iteratedDeriv k f) (z + (t : ℂ) * w) := by
        rw [iteratedDeriv_eq_iterate]; exact (hf.iterated_deriv k) _ ht
      have hin : HasDerivAt (fun s : ℝ => z + (s : ℂ) * w) w t := by
        have := ((hasDerivAt_id (t : ℂ)).mul_const w).const_add z
        simpa using this.comp_ofReal
      have h2 : HasDerivAt (fun s : ℝ => w ^ k * iteratedDeriv k f (z + (s : ℂ) * w))
          (w ^ k * (deriv (iteratedDeriv k f) (z + (t : ℂ) * w) * w)) t :=
        ((han.differentiableAt.hasDerivAt.comp_of_eq t hin rfl)).const_mul _
      rw [iteratedDeriv_succ, hev.deriv_eq, h2.deriv, iteratedDeriv_succ]
      ring
  have hlin : ∀ k : ℕ, ∀ t : ℝ, ContDiffAt ℝ k (fun s : ℝ => z + (s : ℂ) * w) t := by
    intro k t
    have : (fun s : ℝ => z + (s : ℂ) * w) = fun s => z + Complex.ofRealCLM s * w := by
      funext s; simp
    rw [this]
    exact (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffAt
  have hsmooth : ContDiffOn ℝ (m + 1) g V := by
    intro t ht
    have han : AnalyticAt ℂ f (z + (t : ℂ) * w) := hf _ ht
    have h1 : ContDiffAt ℝ (m + 1) f (z + (t : ℂ) * w) :=
      (han.restrictScalars (𝕜 := ℝ)).contDiffAt
    have h2 : ContDiffAt ℝ (m + 1) (fun s : ℝ => z + (s : ℂ) * w) t := by
      exact_mod_cast hlin (m + 1) t
    exact (h1.comp t h2).contDiffWithinAt
  have hsmoothAt : ∀ t ∈ V, ∀ k : ℕ, ContDiffAt ℝ k g t := by
    intro t ht k
    have han : AnalyticAt ℂ f (z + (t : ℂ) * w) := hf _ ht
    have h1 : ContDiffAt ℝ k f (z + (t : ℂ) * w) := (han.restrictScalars (𝕜 := ℝ)).contDiffAt
    exact h1.comp t (hlin k t)
  have hwithin : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin k g (Icc 0 1) t = iteratedDeriv k g t := fun k t ht =>
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hsmoothAt t (hIcc ht) k) ht
  have hT := taylor_mean_remainder_bound (f := g) (a := 0) (b := 1) (x := 1) (n := m) (C := B * ‖w‖ ^ (m + 1))
    zero_le_one (hsmooth.mono hIcc) ⟨zero_le_one, le_rfl⟩ (fun t ht => by
      rw [hwithin _ t ht, hderiv _ t (hIcc ht), norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB t ht) (by positivity))
  rw [taylor_within_apply] at hT
  have hsum : ∑ k ∈ Finset.range (m + 1), ((k ! : ℝ)⁻¹ * (1 - 0) ^ k) •
      iteratedDerivWithin k g (Icc 0 1) 0 =
      ∑ k ∈ Finset.range (m + 1), w ^ k / (k ! : ℂ) * iteratedDeriv k f z := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hwithin k 0 ⟨le_rfl, zero_le_one⟩, hderiv k 0 (hIcc ⟨le_rfl, zero_le_one⟩)]
    simp only [sub_zero, one_pow, mul_one, Complex.ofReal_zero, zero_mul, add_zero]
    rw [Complex.real_smul]
    push_cast
    ring
  rw [hsum] at hT
  simpa [g] using hT

end Hilbert16.ImplicitRoots
