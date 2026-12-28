import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.Pending.PolygonStar
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
/-! # The lateral logarithm is principal off the far side of the negative ray -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Let `σ = if upper then 1 else -1`, `P` the polygon and
`D = P ∩ {w | 0 < w.re ∨ 0 < σ w.im}`. `D` is open and lies in `Complex.slitPlane`.
`D` is star-shaped about the apex `c = lateralApex upper * q` (`polygon_facts`: the
segment from `c` to `w ∈ P` lies in `P`; its points have `re = θ re w` and signed
imaginary part `(1-θ) q + θ σ im w`, so they satisfy the side condition), hence
preconnected. On `D`, `f = G.logarithm upper q R - Complex.log` has derivative
`w⁻¹ - w⁻¹ = 0` (`G.derivative`, `P ⊆ G.domain`, `Complex.hasDerivAt_log`), so it is
constant (`IsOpen.is_const_of_deriv_eq_zero` or `IsPreconnected.eqOn_of_deriv_eq`).
At `w = q` (in `D` by `G.radial_room` with `q ∈ Icc q R`) `f q = 0` by
`G.radial_logarithm` and `Complex.ofReal_log`. -/
/-- On a lateral polygon, off the far side of the negative ray, the lateral
logarithm is the principal logarithm. Source: `06-additive.tex:193–213`. -/
theorem lateral_logarithm_eq_log (G : AdditiveLateralGeometry) (upper : Bool) {q R : ℝ}
    (hq : G.threshold < q) (hR : 4 * q < R) {w : ℂ}
    (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)
    (hside : 0 < w.re ∨ 0 < (if upper then w.im else -w.im)) :
    G.logarithm upper q R w = Complex.log w := by
  classical
  let P := additivePolygon G.factor G.slope G.obstacle G.tilt q R upper
  let σ : ℂ → ℝ := fun z => if upper then z.im else -z.im
  let D : Set ℂ := P ∩ {z | 0 < z.re ∨ 0 < σ z}
  let c : ℂ := lateralApex upper * (q : ℂ)
  let f : ℂ → ℂ := G.logarithm upper q R

  have hqpos : 0 < q := by
    exact lt_trans (by norm_num) (G.threshold_large.trans hq)
  have hqR : q ≤ R := by linarith
  have hqmem : q ∈ Icc q R := ⟨le_rfl, hqR⟩
  obtain ⟨hPopen, hcP, hPstar, -, -⟩ := polygon_facts G upper hqpos hR
  have hqP : (q : ℂ) ∈ P := by
    change (q : ℂ) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper
    exact (G.radial_room upper q R q hq hR hqmem).1

  have hcRe : c.re = 0 := by
    cases upper <;> simp [c, lateralApex]
  have hσc : σ c = q := by
    cases upper <;> simp [σ, c, lateralApex]
  have hcD : c ∈ D := by
    refine ⟨hcP, Or.inr ?_⟩
    rw [hσc]
    exact hqpos

  have hσcont : Continuous σ := by
    cases upper with
    | false => exact Complex.continuous_im.neg
    | true => exact Complex.continuous_im
  have hDopen : IsOpen D := by
    have hRe : IsOpen {z : ℂ | 0 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hIm : IsOpen {z : ℂ | 0 < σ z} := isOpen_lt continuous_const hσcont
    simpa only [D, Set.ofPred_or] using hPopen.inter (hRe.union hIm)

  have hDstar : ∀ z ∈ D, ∀ θ ∈ Icc (0 : ℝ) 1,
      c + (θ : ℂ) * (z - c) ∈ D := by
    intro z hz θ hθ
    change z ∈ P ∧ (0 < z.re ∨ 0 < σ z) at hz
    have hPseg := hPstar z hz.1 θ hθ
    let y : ℂ := c + (θ : ℂ) * (z - c)
    have hyRe : y.re = θ * z.re := by
      simp [y, Complex.add_re, Complex.mul_re, Complex.sub_re, hcRe]
    have hyσ : σ y = (1 - θ) * q + θ * σ z := by
      cases upper <;>
        simp [σ, y, c, lateralApex, Complex.add_im, Complex.mul_im, Complex.sub_im] <;> ring
    have hySide : 0 < y.re ∨ 0 < σ y := by
      rcases hz.2 with hre | him
      · by_cases hθ0 : θ = 0
        · right
          rw [hyσ, hθ0]
          simpa using hqpos
        · left
          have hθpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
          rw [hyRe]
          exact mul_pos hθpos hre
      · right
        rw [hyσ]
        by_cases hθ1 : θ = 1
        · rw [hθ1]
          simpa using him
        · have hθlt : θ < 1 := lt_of_le_of_ne hθ.2 hθ1
          have hweight : 0 < 1 - θ := sub_pos.mpr hθlt
          have hfirst : 0 < (1 - θ) * q := mul_pos hweight hqpos
          have hsecond : 0 ≤ θ * σ z := mul_nonneg hθ.1 (le_of_lt him)
          linarith
    change y ∈ P ∧ (0 < y.re ∨ 0 < σ y)
    exact ⟨hPseg, hySide⟩

  have hStarConvex : StarConvex ℝ c D := by
    intro z hz a b ha hb hab
    have hθ : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have hseg := hDstar z hz b hθ
    have hab' : a = 1 - b := by linarith
    have heq : a • c + b • z = c + (b : ℂ) * (z - c) := by
      have habC : (a : ℂ) = 1 - (b : ℂ) := by exact_mod_cast hab'
      change (a : ℂ) * c + (b : ℂ) * z = _
      rw [habC]
      ring
    rw [heq]
    exact hseg
  have hDpre : IsPreconnected D :=
    (hStarConvex.isPathConnected hcD).isConnected.isPreconnected

  have hfAnalytic : AnalyticOnNhd ℂ f D := by
    apply (G.analytic upper q R hq hR).mono
    intro z hz
    exact Or.inl (Or.inl hz.1)
  have hfDiff : DifferentiableOn ℂ f D := hfAnalytic.differentiableOn

  have hslit : ∀ z ∈ D, z ∈ Complex.slitPlane := by
    intro z hz
    change z ∈ P ∧ (0 < z.re ∨ 0 < σ z) at hz
    rw [Complex.mem_slitPlane_iff]
    rcases hz.2 with hre | him
    · exact Or.inl hre
    · right
      by_contra hzero
      have hσzero : σ z = 0 := by cases upper <;> simp [σ, hzero]
      exact (ne_of_gt him) hσzero

  have hgDiff : DifferentiableOn ℂ Complex.log D := by
    intro z hz
    exact (Complex.differentiableAt_log (hslit z hz)).differentiableWithinAt
  have hderiv : D.EqOn (deriv f) (deriv Complex.log) := by
    intro z hz
    change deriv (G.logarithm upper q R) z = deriv Complex.log z
    have hzP : z ∈ P := hz.1
    have hG := G.derivative upper q R z hq hR (Or.inl (Or.inl hzP))
    rw [hG.deriv, (Complex.hasDerivAt_log (hslit z hz)).deriv]

  have hqD : (q : ℂ) ∈ D := by
    refine ⟨hqP, Or.inl ?_⟩
    simp [hqpos]
  have hanchor : f (q : ℂ) = Complex.log (q : ℂ) := by
    change G.logarithm upper q R (q : ℂ) = Complex.log (q : ℂ)
    rw [G.radial_logarithm upper q R q hq hR hqmem, Complex.ofReal_log hqpos.le]
  have hEq : D.EqOn f Complex.log :=
    hDopen.eqOn_of_deriv_eq hDpre hfDiff hgDiff hderiv hqD hanchor
  exact hEq ⟨hw, by simpa [σ] using hside⟩

end Hilbert16.AdditiveA
