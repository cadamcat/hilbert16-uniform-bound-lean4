import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.EliminationNumerics.Basic
import Hilbert16.EliminationNumerics.MonomialTools
import Hilbert16.EliminationNumerics.Monomials
/-! # Logarithmic losses on a common power ball

Positive derivatives of a finite linear combination inherit a power
bound in one plus the absolute logarithm of the width. Integrating a
first derivative with this loss on a convex slice of a power ball gives
a vanishing displacement.
Source: `05-elimination.tex:120–131,156–173,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.EliminationNumerics

variable {n m k : ℕ} {S : ℕ → Set (Space n)} {w : ℕ → ℝ} {f g : Space n → ℝ}

/-- Positive jets on the prescribed sets, with a single logarithmic loss. -/
def LogJetBound (S : ℕ → Set (Space n)) (w : ℕ → ℝ) (k : ℕ) (f : Space n → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ᶠ i in atTop, ∀ x ∈ S i, ∀ j, 1 ≤ j → j ≤ k →
    ‖iteratedFDeriv ℝ j f x‖ ≤ K * (1 + |Real.log (w i)|) ^ N

namespace LogJetBound

theorem congr (h : LogJetBound S w k f)
    (eq : ∀ᶠ i in atTop, ∀ x ∈ S i, g =ᶠ[𝓝 x] f) : LogJetBound S w k g := by
  obtain ⟨K, hK, N, bound⟩ := h
  refine ⟨K, hK, N, ?_⟩
  filter_upwards [bound, eq] with i hi he x hx j hj high
  rw [((he x hx).iteratedFDeriv ℝ j).eq_of_nhds]
  exact hi x hx j hj high

theorem add (hf : LogJetBound S w k f) (hg : LogJetBound S w k g)
    (smooth : ∀ᶠ i in atTop, ∀ x ∈ S i, ContDiffAt ℝ k f x ∧ ContDiffAt ℝ k g x) :
    LogJetBound S w k (fun x => f x + g x) := by
  obtain ⟨C, hC, M, ef⟩ := hf
  obtain ⟨D, hD, N, eg⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, max M N, ?_⟩
  filter_upwards [ef, eg, smooth] with i hi hj hs x hx j h1 hk
  have one : 1 ≤ 1 + |Real.log (w i)| := le_add_of_nonneg_right (abs_nonneg _)
  have fcd : ContDiffAt ℝ j f x := (hs x hx).1.of_le (by exact_mod_cast hk)
  have gcd : ContDiffAt ℝ j g x := (hs x hx).2.of_le (by exact_mod_cast hk)
  rw [show (fun z => f z + g z) = f + g from rfl, iteratedFDeriv_add_apply fcd gcd, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hi x hx j h1 hk).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (le_max_left _ _)) hC))
    ((hj x hx j h1 hk).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (le_max_right _ _)) hD)))

theorem linear (a : Space m) (u : Fin m → Space n → ℝ)
    (smooth : ∀ᶠ i in atTop, ∀ x ∈ S i, ∀ j, ContDiffAt ℝ k (u j) x)
    (jets : ∀ j, a j ≠ 0 → LogJetBound S w k (u j)) :
    LogJetBound S w k (fun x => ∑ j, a j * u j x) := by
  obtain ⟨K, hK, N, ev⟩ := uniformize_bounds (fun j => a j ≠ 0)
    (fun j K N i => ∀ x ∈ S i, ∀ l, 1 ≤ l → l ≤ k →
      ‖iteratedFDeriv ℝ l (u j) x‖ ≤ K * (1 + |Real.log (w i)|) ^ N)
    (fun j C D M P i hC hCD hMP h x hx l lo hi =>
      (h x hx l lo hi).trans (mul_le_mul hCD (pow_le_pow_right₀
        (le_add_of_nonneg_right (abs_nonneg _)) hMP) (by positivity) (hC.trans hCD))) jets
  refine ⟨(∑ j, |a j|) * K, by positivity, N, ?_⟩
  filter_upwards [ev, smooth] with i hi hs x hx l lo high
  have e := norm_iteratedFDerivWithin_lincomb_le (l := l) Finset.univ a u
    uniqueDiffOn_univ (mem_univ x) (fun j _ =>
      ((hs x hx j).of_le (by exact_mod_cast high)).contDiffWithinAt)
  simp only [iteratedFDerivWithin_univ] at e
  rw [mul_assoc, Finset.sum_mul]
  refine e.trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases nz : a j = 0
  · simp [nz]
  · exact mul_le_mul_of_nonneg_left (hi j nz x hx l lo high) (abs_nonneg _)

theorem variation {z : ℕ → Space n} {c : ℝ} {p : ℕ} (h : LogJetBound S w k f)
    (pos : ∀ᶠ i in atTop, 0 < w i) (lim : Tendsto w atTop (𝓝 0)) (power : 1 ≤ p)
    (one : 1 ≤ k)
    (balls : ∀ᶠ i in atTop, Convex ℝ (S i) ∧ z i ∈ S i ∧ S i ⊆ ball (z i) (c * w i ^ p))
    (diff : ∀ᶠ i in atTop, ∀ x ∈ S i, DifferentiableAt ℝ f x)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ x ∈ S i, |f x - f (z i)| ≤ ε := by
  obtain ⟨K, hK, N, bound⟩ := h
  have right : Tendsto w atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨lim, pos⟩
  have small := ((tendsto_logLoss_mul_pow_nhdsGT N p power).comp right).const_mul (K * c)
  rw [mul_zero] at small
  filter_upwards [bound, balls, diff, small.eventually (gt_mem_nhds hε)] with i hi hb hd hs x hx
  have der : ∀ y ∈ S i, ‖fderiv ℝ f y‖ ≤ K * (1 + |Real.log (w i)|) ^ N := by
    intro y hy
    simpa only [norm_iteratedFDeriv_one] using hi y hy 1 le_rfl one
  have step := Convex.norm_image_sub_le_of_norm_fderiv_le hd der hb.1 hb.2.1 hx
  rw [Real.norm_eq_abs, ← dist_eq_norm] at step
  refine step.trans ((mul_le_mul_of_nonneg_left (mem_ball.mp (hb.2.2 hx)).le (by positivity)).trans ?_)
  calc K * (1 + |Real.log (w i)|) ^ N * (c * w i ^ p)
      = K * c * ((1 + |Real.log (w i)|) ^ N * w i ^ p) := by ring
    _ ≤ ε := hs.le

#print axioms congr
#print axioms add
#print axioms linear
#print axioms variation

end LogJetBound
end Hilbert16.CleanRoom
