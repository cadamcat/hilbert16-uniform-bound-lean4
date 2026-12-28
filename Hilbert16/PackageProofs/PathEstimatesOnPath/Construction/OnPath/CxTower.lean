import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.TowerCompare
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxAffine
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxDerived
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
/-!
# Vertical control of iterated exponential levels

If `g` is controlled on a short vertical segment and real at its centre, the
levels `exp^[s] ∘ g` stay within distance one of their real values as long as
the segment is short against the top level, and their jets obey the same
recursive bounds as the real levels.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set Filter
open scoped Topology

/-- Constants of the complex exponential levels. -/
def clevelConst (S : ℕ) : ℕ → ℝ × ℕ → ℝ × ℕ
  | 0, p => p
  | n + 1, p => (Real.exp 1 * ((S.factorial : ℝ) * 4 ^ S * (1 + (clevelConst S n p).1) ^ S),
      ((clevelConst S n p).2 + 1) * S)

theorem clevelConst_nonneg (S n : ℕ) {K : ℝ} {P : ℕ} (hK : 0 ≤ K) :
    0 ≤ (clevelConst S n (K, P)).1 := by
  induction n with
  | zero => exact hK
  | succ n ih => simp only [clevelConst]; positivity

theorem exp_iterate_mono (x : ℝ) {a b : ℕ} (hab : a ≤ b) : (Real.exp^[a]) x ≤ (Real.exp^[b]) x := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm, Function.iterate_add_apply]
  exact exp_iter_ge _ c

theorem VSm.cexp_iterate {g : ℝ → ℂ} {U : Set ℝ} (hg : VSm g U) (n : ℕ) :
    VSm (fun w => (Complex.exp^[n]) (g w)) U := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    have : (fun w => (Complex.exp^[n + 1]) (g w)) = fun w => Complex.exp ((Complex.exp^[n]) (g w)) :=
      funext fun w => Function.iterate_succ_apply' _ _ _
    rw [this]; exact ih.cexp

theorem analyticAt_cexp_iterate {h : ℂ → ℂ} {z : ℂ} (hh : AnalyticAt ℂ h z) (n : ℕ) :
    AnalyticAt ℂ (fun z => (Complex.exp^[n]) (h z)) z := by
  induction n with
  | zero => simpa using hh
  | succ n ih =>
    have : (fun z => (Complex.exp^[n + 1]) (h z)) = fun z => Complex.exp ((Complex.exp^[n]) (h z)) :=
      funext fun z => Function.iterate_succ_apply' _ _ _
    rw [this]; exact analyticAt_cexp.comp ih

variable {S : ℕ}

theorem clevel_bounds {ρ : ℝ} {g : ℝ → ℂ} (hS : 1 ≤ S) (hgs : VSm g (Ioo (-ρ) ρ))
    {f K W : ℝ} {P : ℕ} (hf : 1 ≤ f) (hK : 0 ≤ K)
    (hg : VJ S (K * f * plog P f) g (Ioo (-ρ) ρ)) (hg0 : g 0 = f) (h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ)
    {ℓ : ℕ} (hw : ∀ w ∈ Ioo (-ρ) ρ, |w| * (Real.exp^[ℓ]) f ≤ W)
    (hthr : ∀ s < ℓ, W * ((clevelConst S s (K, P)).1 * (Real.exp^[s]) f *
      plog (clevelConst S s (K, P)).2 ((Real.exp^[s]) f)) ≤ Real.exp ((Real.exp^[s]) f)) :
    ∀ s ≤ ℓ, VJ S ((clevelConst S s (K, P)).1 * (Real.exp^[s]) f *
        plog (clevelConst S s (K, P)).2 ((Real.exp^[s]) f))
        (fun w => (Complex.exp^[s]) (g w)) (Ioo (-ρ) ρ) ∧
      (s < ℓ → ∀ w ∈ Ioo (-ρ) ρ, ((Complex.exp^[s]) (g w)).re ≤ (Real.exp^[s]) f + 1) := by
  have hre : ∀ s < ℓ, VJ S ((clevelConst S s (K, P)).1 * (Real.exp^[s]) f *
        plog (clevelConst S s (K, P)).2 ((Real.exp^[s]) f))
        (fun w => (Complex.exp^[s]) (g w)) (Ioo (-ρ) ρ) →
      ∀ w ∈ Ioo (-ρ) ρ, ((Complex.exp^[s]) (g w)).re ≤ (Real.exp^[s]) f + 1 := by
    intro s hs hv w hwU
    set R := (Real.exp^[s]) f
    set M := (clevelConst S s (K, P)).1 * R * plog (clevelConst S s (K, P)).2 R
    have hR1 : 1 ≤ R := hf.trans (exp_iter_ge f s)
    have hM0 : 0 ≤ M := by
      have := clevelConst_nonneg S s (P := P) hK
      have := plog_nonneg hR1 (clevelConst S s (K, P)).2
      positivity
    have hmvt := mvt_first hS (VSm.cexp_iterate hgs s) hv hwU h0
    rw [hg0, complex_exp_iterate_ofReal] at hmvt
    have hre1 : ((Complex.exp^[s]) (g w)).re - R ≤ ‖(Complex.exp^[s]) (g w) - (R : ℂ)‖ := by
      have := Complex.re_le_norm ((Complex.exp^[s]) (g w) - (R : ℂ))
      simpa using this
    have htop : Real.exp R ≤ (Real.exp^[ℓ]) f := by
      have := exp_iterate_mono f (show s + 1 ≤ ℓ by omega)
      rwa [Function.iterate_succ_apply'] at this
    have hwM : M * |w| ≤ 1 := by
      have h1 : M * |w| * Real.exp R ≤ M * (|w| * (Real.exp^[ℓ]) f) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htop (abs_nonneg w)) hM0
      have h2 : M * (|w| * (Real.exp^[ℓ]) f) ≤ M * W := mul_le_mul_of_nonneg_left (hw w hwU) hM0
      have h3 : M * W ≤ Real.exp R := by have := hthr s hs; linarith
      have hE := Real.exp_pos R
      by_contra hc
      push Not at hc
      nlinarith
    linarith
  intro s
  induction s with
  | zero =>
    intro _
    have hv : VJ S ((clevelConst S 0 (K, P)).1 * (Real.exp^[0]) f *
        plog (clevelConst S 0 (K, P)).2 ((Real.exp^[0]) f))
        (fun w => (Complex.exp^[0]) (g w)) (Ioo (-ρ) ρ) := by
      simpa [clevelConst] using hg
    exact ⟨hv, fun hs => hre 0 hs hv⟩
  | succ s ih =>
    intro hs
    have hv := (ih (by omega)).1
    have hR := hre s (by omega) hv
    set R := (Real.exp^[s]) f
    have hR1 : 1 ≤ R := hf.trans (exp_iter_ge f s)
    have he := vexp_term isOpen_Ioo (clevelConst_nonneg S s (P := P) hK) hR1 hv
      (VSm.cexp_iterate hgs s) hR
    have hv' : VJ S ((clevelConst S (s + 1) (K, P)).1 * (Real.exp^[s + 1]) f *
        plog (clevelConst S (s + 1) (K, P)).2 ((Real.exp^[s + 1]) f))
        (fun w => (Complex.exp^[s + 1]) (g w)) (Ioo (-ρ) ρ) := by
      have e1 : (fun w => (Complex.exp^[s + 1]) (g w)) =
          fun w => Complex.exp ((Complex.exp^[s]) (g w)) :=
        funext fun w => Function.iterate_succ_apply' _ _ _
      rw [e1, Function.iterate_succ_apply']
      simpa only [clevelConst] using he
    exact ⟨hv', fun hs' => hre (s + 1) hs' hv'⟩

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
