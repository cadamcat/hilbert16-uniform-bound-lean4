import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorAnalytic
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.CauchyBound
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantAnalytic
/-! # Uniform complex bounds for scalar Gaussian profiles -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

/-- The scalar value-offset profile of a Gaussian interpolant. -/
def gaussianProfile (δ a : ℝ) (z : ℂ) : ℂ := Complex.exp (-((δ : ℂ) * (z - a)) ^ 2)

theorem gaussianProfile_norm (δ a : ℝ) (z : ℂ) :
    ‖gaussianProfile δ a z‖ = Real.exp (-(δ * (z.re - a)) ^ 2 + (δ * z.im) ^ 2) := by
  unfold gaussianProfile
  rw [Complex.norm_exp]
  congr 1
  have hmulre : ((δ : ℂ) * (z - a)).re = δ * (z.re - a) := by simp
  have hmulim : ((δ : ℂ) * (z - a)).im = δ * z.im := by simp
  have hsq : (((δ : ℂ) * (z - a)) ^ 2).re = (δ * (z.re - a)) ^ 2 - (δ * z.im) ^ 2 := by
    rw [pow_two, Complex.mul_re, hmulre, hmulim]; ring
  rw [Complex.neg_re, hsq]
  ring

/-- A small scalar rate gives the fixed factor-two slack on the unit strip. -/
theorem gaussianProfile_norm_le_two {δ : ℝ} (a : ℝ) (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 2)
    (z : ℂ) (him : |z.im| ≤ 1) : ‖gaussianProfile δ a z‖ ≤ 2 := by
  rw [gaussianProfile_norm]
  have hprod : |δ * z.im| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hδ]
    calc δ * |z.im| ≤ δ * 1 := mul_le_mul_of_nonneg_left him hδ
      _ ≤ 1 / 2 := by simpa using hδsmall
  have hlog2 : (1 / 4 : ℝ) ≤ Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := 1) (by norm_num)
    norm_num at h
    nlinarith
  have hexp : Real.exp (1 / 4) ≤ 2 :=
    (Real.exp_le_exp.mpr hlog2).trans_eq (Real.exp_log (by norm_num))
  have hsq : (δ * z.im) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (δ * z.im)]
  exact (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (δ * (z.re - a))])).trans hexp

theorem gaussianProfile_analytic (δ a : ℝ) (z : ℂ) : AnalyticAt ℂ (gaussianProfile δ a) z := by
  have h := (analyticAt_pi_iff.mp
    (expInterpolant_analyticAt (fun _ : Fin 1 => 0) (fun _ => 1) δ a z)) 0
  convert h using 1
  funext w
  simp [gaussianProfile, expInterpolant]

/-- Fixed-order Cauchy estimates are uniform over all centers and all rates
below one prescribed positive bound. -/
theorem gaussianProfile_iteratedDeriv_bound {ρ δ : ℝ} (a : ℝ) (hδ : 0 ≤ δ) (hδρ : δ ≤ ρ)
    (N : ℕ) (z : ℂ) (hz : |z.im| ≤ 1) :
    ‖iteratedDeriv N (gaussianProfile δ a) z‖ ≤ N.factorial * Real.exp (4 * ρ ^ 2) := by
  have hbound : ∀ w : ℂ, |w.im| ≤ 2 → ‖gaussianProfile δ a w‖ ≤ Real.exp (4 * ρ ^ 2) := by
    intro w him
    rw [gaussianProfile_norm]
    have hprod : |δ * w.im| ≤ 2 * ρ := by
      rw [abs_mul, abs_of_nonneg hδ]
      calc δ * |w.im| ≤ δ * 2 := mul_le_mul_of_nonneg_left him hδ
        _ ≤ ρ * 2 := mul_le_mul_of_nonneg_right hδρ (by norm_num)
        _ = 2 * ρ := by ring
    have hsq : (δ * w.im) ^ 2 ≤ (2 * ρ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (δ * w.im)]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (δ * (w.re - a))]
  have hdiff : DifferentiableOn ℂ (gaussianProfile δ a) (Metric.closedBall z 1) :=
    fun w _ => (gaussianProfile_analytic δ a w).differentiableAt.differentiableWithinAt
  have hdisc : ∀ w ∈ Metric.closedBall z 1,
      ‖gaussianProfile δ a w‖ ≤ Real.exp (4 * ρ ^ 2) := by
    intro w hw
    have hdist : ‖w - z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have himdiff : |w.im - z.im| ≤ 1 :=
      by simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w - z)).trans hdist
    apply hbound w
    calc |w.im| = |(w.im - z.im) + z.im| := by congr 1 <;> ring
      _ ≤ |w.im - z.im| + |z.im| := abs_add_le _ _
      _ ≤ 2 := by linarith
  simpa using norm_iteratedDeriv_le_of_closedBall (by norm_num : (0 : ℝ) < 1) hdiff hdisc N

/-- Gaussian ordinary inputs have uniform differentiated Taylor remainders
on any angular room in the unit strip. Source: 04-calculus.tex:746–784. -/
theorem gaussianDerivativeTaylor {m n N : ℕ} {b : Space n} {ι : Type}
    (ordinary : ι → OrdinaryTest n b N) (room : ι → Bool → Fin m → Set ℂ)
    (x : ι → Space n) (δ a : ι → ℝ) (D B : ℝ)
    (rate_nonneg : ∀ i, 0 ≤ δ i) (rate_bound : ∀ i, δ i ≤ D)
    (amplitude : ∀ i j, |x i j - b j| ≤ B)
    (heightBound : ∀ i sign j z, z ∈ room i sign j → |z.im| < 1)
    (value : ∀ i, (ordinary i).value = expInterpolant b (x i) (δ i) (a i))
    (reference : ∀ i, (ordinary i).real_reference =
      fun u j => b j + (x i j - b j) * Real.exp (-(δ i * (u - a i)) ^ 2))
    (M : ℕ) : OrdinaryDerivativeTaylor ordinary room M := by
  let K := max 0 B * ((max 1 M + 1).factorial : ℝ) * Real.exp (4 * D ^ 2)
  refine ⟨K, by positivity, ?_⟩
  intro i sign band j u v point
  let f := fun z : ℂ => expInterpolant b (x i) (δ i) (a i) z j
  let g := fun w : ℝ => ((ordinary i).real_reference w j : ℂ)
  have f_analytic : AnalyticOnNhd ℂ f univ := fun z _ =>
    analyticAt_pi_iff.mp (expInterpolant_analyticAt b (x i) (δ i) (a i) z) j
  have g_eq : g = fun u : ℝ => f (u : ℂ) := by
    funext w
    simp [f, g, expInterpolant, reference i, Complex.ofReal_exp]
  have center (p : ℕ) : realJet p g u = iteratedDeriv p f (u : ℂ) := by
    rw [g_eq]
    exact Hilbert16.ImplicitRoots.realJet_restrict isOpen_univ f_analytic p (mem_univ _)
  have height : |v| < 1 := by
    simpa [Complex.mul_im] using heightBound i sign band _ point
  have jets (p : ℕ) (positive : 0 < p) (order : p ≤ max 1 M + 1)
      (z : ℂ) (inside : |z.im| ≤ 1) : ‖iteratedDeriv p f z‖ ≤ K := by
    have f_eq : f = fun z : ℂ => (b j : ℂ) +
        ((x i j - b j : ℝ) : ℂ) * gaussianProfile (δ i) (a i) z := rfl
    rw [f_eq, iteratedDeriv_const_add positive, iteratedDeriv_const_mul_field,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have fact : (p.factorial : ℝ) ≤ (max 1 M + 1).factorial := by
      exact_mod_cast Nat.factorial_le order
    have h := (gaussianProfile_iteratedDeriv_bound (a i)
      (rate_nonneg i) (rate_bound i) p z inside).trans
      (mul_le_mul_of_nonneg_right fact (Real.exp_pos _).le)
    exact (mul_le_mul ((amplitude i j).trans (le_max_right _ _)) h (norm_nonneg _)
      (le_max_left _ _)).trans_eq (mul_assoc _ _ _).symm
  refine ⟨fun p positive order => ?_, fun q p order positive pq => ?_⟩
  · change ‖realJet p g u‖ ≤ K
    rw [center]
    exact jets p positive (by omega) _ (by simp)
  · rw [value i]
    exact norm_ordinary_differentiatedTaylor_le isOpen_univ f_analytic u v
      (fun _ _ => mem_univ _) q p pq center (fun t ht => by
        apply jets (q + 1) (by omega) (by omega)
        have im : ((u : ℂ) + (t : ℂ) * (Complex.I * v)).im = t * v := by simp
        rw [im, abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg v) ht.2).trans height.le)

/-- The Gaussian ordinary tests have uniform differentiated Taylor
remainders at every finite order on the unit strip. -/
theorem gaussianOrdinaryDerivativeTaylor {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (test : ι → PacketTest F n b R)
    (x : ι → Space n) (δ a : ι → ℝ) (D B : ℝ)
    (rate_nonneg : ∀ i, 0 ≤ δ i) (rate_bound : ∀ i, δ i ≤ D)
    (amplitude : ∀ i j, |x i j - b j| ≤ B)
    (domain : ∀ i, (test i).ordinary.domain ⊆ {z : ℂ | |z.im| < 1})
    (value : ∀ i, (test i).ordinary.value = expInterpolant b (x i) (δ i) (a i))
    (reference : ∀ i, (test i).ordinary.real_reference =
      fun u j => b j + (x i j - b j) * Real.exp (-(δ i * (u - a i)) ^ 2))
    (M : ℕ) :
    OrdinaryDerivativeTaylor (fun i => (test i).ordinary)
      (fun i sign j => ((test i).geometry.room sign j).domain) M :=
  gaussianDerivativeTaylor (fun i => (test i).ordinary)
    (fun i sign j => ((test i).geometry.room sign j).domain)
    x δ a D B rate_nonneg rate_bound amplitude
    (fun i _ _ _ point => domain i ((test i).room_ordinary_range point).1)
    value reference M

#print axioms gaussianDerivativeTaylor
#print axioms gaussianOrdinaryDerivativeTaylor

end Hilbert16.TerminalAtlas.InitialChartData
