import Mathlib.Analysis.Calculus.Deriv.Prod
import Hilbert16.Rotation.AnalyticPerturbation
/-!
# Simple zeros of an analytic displacement

The zero graph of a transverse analytic displacement reduces its perturbation problem to small
levels of a one-variable analytic function.
-/

noncomputable section

namespace Hilbert16.Rotation

open Set Filter
open scoped Topology

/-- Differentiating a zero graph gives the derivative in the section direction. -/
theorem deriv_first_of_zero_graph {D : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} {r : ℝ}
    (hD : DifferentiableAt ℝ D (r, ψ r)) (hψ : DifferentiableAt ℝ ψ r)
    (hzero : ∀ᶠ s in 𝓝 r, D (s, ψ s) = 0) :
    deriv (fun s => D (s, ψ r)) r =
      -(fderiv ℝ D (r, ψ r) (0, 1)) * deriv ψ r := by
  let A := fderiv ℝ D (r, ψ r)
  have hchain : HasDerivAt (fun s => D (s, ψ s)) (A (1, deriv ψ r)) r :=
    hD.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk hψ.hasDerivAt)
  have hconst : HasDerivAt (fun s => D (s, ψ s)) 0 r :=
    (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hzero
  have hsum : A (1, 0) + deriv ψ r * A (0, 1) = 0 := by
    calc
      A (1, 0) + deriv ψ r * A (0, 1) = A ((1, 0) + deriv ψ r • (0, 1)) := by
        simp only [map_add, map_smul, smul_eq_mul]
      _ = A (1, deriv ψ r) := by congr 1; simp
      _ = 0 := hchain.unique hconst
  have hfirst : HasDerivAt (fun s => D (s, ψ r)) (A (1, 0)) r :=
    hD.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r (ψ r)))
  rw [hfirst.deriv]
  dsimp [A] at hsum ⊢
  linarith

/-- An analytic displacement with nonzero parameter derivative has simple perturbed zeros with
one or two roots according to the finite order of its analytic zero graph. -/
theorem analytic_displacement_simple_zeros {D : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ}
    (hD : AnalyticAt ℝ D (0, 0))
    (hμ0 : deriv (fun μ => D (0, μ)) 0 ≠ 0)
    (hψ : AnalyticAt ℝ ψ 0) (hψ0 : ψ 0 = 0)
    (hgraph : ∀ᶠ r in 𝓝 (0 : ℝ), D (r, ψ r) = 0)
    (hn : ¬ ∀ᶠ r in 𝓝 (0 : ℝ), D (r, 0) = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ ∃ q η a : ℝ,
      0 < q ∧ q < ρ ∧ 0 < η ∧ a ≠ 0 ∧
      ∀ μ : ℝ, μ ≠ 0 → |μ| < η →
        (Odd m → ∃ r, -q < r ∧ r < q ∧ D (r, μ) = 0 ∧
          deriv (fun s => D (s, μ)) r ≠ 0) ∧
        (Even m → 0 < μ * a →
          ∃ r₁ r₂, -q < r₁ ∧ r₁ < 0 ∧ 0 < r₂ ∧ r₂ < q ∧
            D (r₁, μ) = 0 ∧ D (r₂, μ) = 0 ∧
            deriv (fun s => D (s, μ)) r₁ ≠ 0 ∧
            deriv (fun s => D (s, μ)) r₂ ≠ 0) := by
  have hμ0' : fderiv ℝ D (0, 0) (0, 1) ≠ 0 := by
    have hline : HasDerivAt (fun μ => D (0, μ)) (fderiv ℝ D (0, 0) (0, 1)) 0 :=
      hD.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0))
    rwa [hline.deriv] at hμ0
  have hμlocal : ∀ᶠ p in 𝓝 (0, 0), fderiv ℝ D p (0, 1) ≠ 0 :=
    (hD.fderiv.continuousAt.clm_apply continuousAt_const).eventually_ne hμ0'
  have hpath : Tendsto (fun r => (r, ψ r)) (𝓝 (0 : ℝ)) (𝓝 (0, 0)) := by
    simpa [hψ0] using (continuousAt_id.prodMk hψ.continuousAt).tendsto
  have hlocal : ∀ᶠ r in 𝓝 (0 : ℝ),
      AnalyticAt ℝ ψ r ∧ AnalyticAt ℝ D (r, ψ r) ∧
        fderiv ℝ D (r, ψ r) (0, 1) ≠ 0 ∧
        ∀ᶠ s in 𝓝 r, D (s, ψ s) = 0 :=
    hψ.eventually_analyticAt.and ((hpath.eventually hD.eventually_analyticAt).and
      ((hpath.eventually hμlocal).and hgraph.eventually_nhds))
  obtain ⟨δ, hδ, hlocalδ⟩ := Metric.eventually_nhds_iff.mp hlocal
  have hψn : ¬ ∀ᶠ r in 𝓝 (0 : ℝ), ψ r = 0 := by
    intro hz
    apply hn
    filter_upwards [hz, hgraph] with r hr hDr
    simpa [hr] using hDr
  obtain ⟨m, hm, q, η, a, hq, hqρδ, hη, ha, hroots⟩ :=
    isolated_analytic_small_level_roots hψ hψ0 hψn (lt_min hρ hδ)
  have hqρ : q < ρ := hqρδ.trans_le (min_le_left _ _)
  have hqδ : q < δ := hqρδ.trans_le (min_le_right _ _)
  have hsimple {r μ : ℝ} (hrL : -q < r) (hrR : r < q)
      (hroot : ψ r = μ) (hslope : deriv ψ r ≠ 0) :
      D (r, μ) = 0 ∧ deriv (fun s => D (s, μ)) r ≠ 0 := by
    have hrδ : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith
    obtain ⟨hψr, hDr, hμr, hgraphr⟩ := hlocalδ hrδ
    rw [← hroot]
    refine ⟨hgraphr.self_of_nhds, ?_⟩
    rw [deriv_first_of_zero_graph hDr.differentiableAt hψr.differentiableAt hgraphr]
    exact mul_ne_zero (neg_ne_zero.mpr hμr) hslope
  refine ⟨m, hm, q, η, a, hq, hqρ, hη, ha, ?_⟩
  intro μ hμ hμsmall
  obtain ⟨hodd, heven⟩ := hroots μ hμ hμsmall
  constructor
  · intro hmOdd
    obtain ⟨r, hrL, hrR, hroot, hslope⟩ := hodd hmOdd
    exact ⟨r, hrL, hrR, hsimple hrL hrR hroot hslope⟩
  · intro hmEven hμa
    obtain ⟨r₁, r₂, hr₁L, hr₁R, hr₂L, hr₂R, hroot₁, hroot₂, hslope₁, hslope₂⟩ :=
      heven hmEven hμa
    have h₁ := hsimple hr₁L (lt_trans hr₁R hq) hroot₁ hslope₁
    have h₂ := hsimple (lt_trans (neg_neg_of_pos hq) hr₂L) hr₂R hroot₂ hslope₂
    exact ⟨r₁, r₂, hr₁L, hr₁R, hr₂L, hr₂R, h₁.1, h₂.1, h₁.2, h₂.2⟩

end Hilbert16.Rotation
