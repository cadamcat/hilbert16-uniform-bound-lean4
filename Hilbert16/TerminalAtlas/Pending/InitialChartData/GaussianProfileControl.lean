import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedJets
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.GaussianProfileBounds
/-! # Common Taylor controls of the scalar Gaussian profiles -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

/-- Uniform real jets and Cauchy errors for the profiles on their actual
unit-strip regions, measured from the same forward starts as the seed paths. -/
def gaussianProfileControl {m N : ℕ} (ρ c : ℝ) (hρ : 0 < ρ) (hc : 0 ≤ c)
    (M : ℕ) (δ a forward : ℕ → ℝ) (hδ : ∀ q, 0 < δ q)
    (hδle : ∀ q, δ q ≤ ρ / (1 + |a q|))
    (scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N)
    (hscalarValue : ∀ q z, (scalar q).value z 0 = gaussianProfile (δ q) (a q) z)
    (hscalarReal : ∀ q, (scalar q).real_reference =
      fun u _ => Real.exp (-(δ q * (u - a q)) ^ 2))
    (hscalarDomain : ∀ q, (scalar q).domain =
      {z | a q - c - 1 < z.re ∧ |z.im| < 1})
    (hforward : ∀ q, a q - c ≤ forward q)
    (region : ℕ → Bool → Fin m → Set ℂ)
    (hregion : ∀ q sign j z, z ∈ region q sign j → a q - c < z.re ∧ |z.im| < 1) :
    OrdinaryTaylorControlData scalar region forward a M := by
  apply Classical.choice
  obtain ⟨μ, K, hK, hseedJets⟩ := seedJet_bounds ρ (c + 1) 1 hρ (by linarith) (M + 1)
  let Cauchy : ℝ := (M + 1).factorial * Real.exp (4 * ρ ^ 2)
  have hδρ : ∀ q, δ q ≤ ρ := fun q => (hδle q).trans
    (div_le_self hρ.le (by have := abs_nonneg (a q); linarith))
  have hreal : ∀ q, (fun v => ((scalar q).real_reference v 0 : ℂ)) =
      fun v => ((0 + 1 * Real.exp (-(δ q * (v - a q)) ^ 2) : ℝ) : ℂ) := by
    intro q
    funext v
    rw [hscalarReal q]
    simp
  have hjets : ∀ q r u, r ≤ M + 1 → forward q ≤ u →
      ‖realJet r (fun v => ((scalar q).real_reference v 0 : ℂ)) u‖ ≤ K ∧
      (0 < r → ‖realJet r (fun v => ((scalar q).real_reference v 0 : ℂ)) u‖ ≤ μ.value u) := by
    intro q r u hr hu
    rw [hreal q]
    exact hseedJets 0 1 (a q) (δ q) (hδ q) (hδle q) (by simp) (by simp) r u hr
      (by linarith [hforward q])
  refine ⟨{
    constant := max K Cauchy
    constant_positive := hK.trans_le (le_max_left _ _)
    smallJets := fun _ => μ
    real_jet_bound := ?_
    positive_jet_small := ?_
    comparison := ?_ }⟩
  · intro q j r hr u _ hu
    fin_cases j
    exact ((hjets q r u (by omega) hu).1).trans (le_max_left _ _)
  · intro _ q j r hrpos hr u _ hu _
    fin_cases j
    exact (hjets q r u (by omega) hu).2 hrpos
  · intro q sign band j u v hz hstart
    let g := gaussianProfile (δ q) (a q)
    let z : ℂ := (u : ℂ) + Complex.I * (v : ℂ)
    have hzroom : z ∈ region q sign band := hz
    have hroom := hregion q sign band z hzroom
    have hu : a q - c < u := by simpa [z] using hroom.1
    have him : |v| < 1 := by simpa [z] using hroom.2
    have hsegAbs : ∀ x ∈ Set.uIcc (0 : ℝ) v, |x| ≤ |v| := by
      intro x hx
      rcases Set.mem_uIcc.mp hx with ⟨hx0, hxv⟩ | ⟨hxv, hx0⟩
      · rw [abs_of_nonneg hx0, abs_of_nonneg (hx0.trans hxv)]; exact hxv
      · rw [abs_of_nonpos hx0, abs_of_nonpos (hxv.trans hx0)]; exact neg_le_neg hxv
    have hg : DifferentiableOn ℂ g (scalar q).domain := fun w _ =>
      (gaussianProfile_analytic (δ q) (a q) w).differentiableAt.differentiableWithinAt
    have hseg : ∀ x ∈ Set.uIcc (0 : ℝ) v,
        (u : ℂ) + Complex.I * (x : ℂ) ∈ (scalar q).domain := by
      intro x hx
      rw [hscalarDomain q]
      exact ⟨by simp; linarith, by simpa using (hsegAbs x hx).trans_lt him⟩
    have hM : ∀ x ∈ Set.uIcc (0 : ℝ) v,
        ‖iteratedDeriv (M + 1) g ((u : ℂ) + Complex.I * (x : ℂ))‖ ≤ Cauchy := by
      intro x hx
      apply gaussianProfile_iteratedDeriv_bound (a q) (hδ q).le (hδρ q)
      simpa using ((hsegAbs x hx).trans_lt him).le
    have href : (fun w : ℝ => ((scalar q).real_reference w j : ℂ)) =ᶠ[𝓝 u]
        fun w => g (w : ℂ) := by
      filter_upwards [] with w
      fin_cases j
      rw [hscalarReal q]
      simp [g, gaussianProfile]
    have ht := holomorphic_taylor_comparison (scalar q).domain_open hg href M hseg hM
      0 (Nat.zero_le _)
    fin_cases j
    change ‖(scalar q).value ((u : ℂ) + Complex.I * (v : ℂ)) 0 -
      realTaylor M (fun w => ((scalar q).real_reference w 0 : ℂ)) u v‖ ≤
        max K Cauchy * |v| ^ (M + 1)
    rw [hscalarValue]
    have hbound := ht.trans
      (mul_le_mul_of_nonneg_right (le_max_right K Cauchy) (pow_nonneg (abs_nonneg v) _))
    simpa [g, realJet] using hbound

end Hilbert16.TerminalAtlas.InitialChartData
