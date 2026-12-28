import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Composition
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.TaylorMultilinear
/-!
# Symmetric analytic coefficients and Taylor words

A genuine analytic power series determines normalized iterated derivatives
after averaging over all input permutations. The averaged coefficient
depends only on the function germ. Taylor words therefore agree with these
coefficients even when a different series is chosen at each ordinary point.
Actual analytic composition gives the finite permutation and composition
formula for each word.
-/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace Hilbert16.Retest

universe u v w t

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The average of all input permutations of one multilinear coefficient.
The reciprocal factorial is taken in the real field. -/
def symmetrizedCoefficient (p : FormalMultilinearSeries ℝ E F) (k : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F :=
  (k.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin k), (p k).domDomCongr σ

/-- The averaged coefficient retains every input permutation, including
the single permutation of an empty tuple. -/
theorem symmetrizedCoefficient_apply (p : FormalMultilinearSeries ℝ E F)
    (k : ℕ) (directions : Fin k → E) :
    symmetrizedCoefficient p k directions =
      (k.factorial : ℝ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin k), p k (fun j => directions (σ j)) := by
  simp [symmetrizedCoefficient]

/-- Every convergent analytic series gives the normalized actual iterated
derivative after symmetrization. Raw nonsymmetric coefficients need not be
unique. -/
theorem symmetrizedCoefficient_eq_iteratedFDeriv [CompleteSpace F]
    {f : E → F} {p : FormalMultilinearSeries ℝ E F} {x : E}
    (hp : HasFPowerSeriesAt f p x) (k : ℕ) :
    symmetrizedCoefficient p k = (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f x := by
  rcases hp with ⟨r, hr⟩
  ext directions
  rw [symmetrizedCoefficient_apply]
  simpa only [smul_apply] using
    congrArg (fun a : F => (k.factorial : ℝ)⁻¹ • a)
      (hr.iteratedFDeriv_eq_sum_of_completeSpace directions).symm

/-- Changing the convergent series of the same analytic germ cannot
change its symmetric multilinear coefficient. -/
theorem symmetrizedCoefficient_congr [CompleteSpace F]
    {f g : E → F} {p q : FormalMultilinearSeries ℝ E F} {x : E}
    (hp : HasFPowerSeriesAt f p x) (hq : HasFPowerSeriesAt g q x)
    (hfg : f =ᶠ[𝓝 x] g) (k : ℕ) :
    symmetrizedCoefficient p k = symmetrizedCoefficient q k := by
  rw [symmetrizedCoefficient_eq_iteratedFDeriv hp,
    symmetrizedCoefficient_eq_iteratedFDeriv hq,
    (hfg.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]

/-- Symmetric coefficients of a genuine analytic series are invariant
under every reordering of their ambient input slots. -/
theorem symmetrizedCoefficient_perm [CompleteSpace F]
    {f : E → F} {p : FormalMultilinearSeries ℝ E F} {x : E}
    (hp : HasFPowerSeriesAt f p x) (k : ℕ) (directions : Fin k → E)
    (σ : Equiv.Perm (Fin k)) :
    symmetrizedCoefficient p k (directions ∘ σ) =
      symmetrizedCoefficient p k directions := by
  rw [symmetrizedCoefficient_eq_iteratedFDeriv hp]
  simp only [smul_apply]
  exact congrArg (fun a : F => (k.factorial : ℝ)⁻¹ • a)
    (hp.analyticAt.contDiffAt.iteratedFDeriv_comp_perm directions σ)

/-- The symmetric coefficient of a formal composition is a finite sum
over input permutations and compositions into nonempty blocks. -/
theorem symmetrizedCoefficient_comp (q : FormalMultilinearSeries ℝ F G)
    (p : FormalMultilinearSeries ℝ E F) (k : ℕ) (directions : Fin k → E) :
    symmetrizedCoefficient (q.comp p) k directions =
      (k.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin k),
        ∑ C : Composition k, q C.length (p.applyComposition C (directions ∘ σ)) := by
  simp only [symmetrizedCoefficient_apply, FormalMultilinearSeries.comp, sum_apply,
    FormalMultilinearSeries.compAlongComposition_apply, Function.comp_def]

/-- Actual analytic composition has exactly the finite normalized
permutation and nonempty-block coefficient formula. -/
theorem normalized_iteratedFDeriv_comp [CompleteSpace G]
    {f : E → F} {g : F → G} {p : FormalMultilinearSeries ℝ E F}
    {q : FormalMultilinearSeries ℝ F G} {x : E}
    (hp : HasFPowerSeriesAt f p x) (hq : HasFPowerSeriesAt g q (f x))
    (k : ℕ) (directions : Fin k → E) :
    (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k (g ∘ f) x directions =
      (k.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin k),
        ∑ C : Composition k, q C.length (p.applyComposition C (directions ∘ σ)) := by
  calc
    _ = symmetrizedCoefficient (q.comp p) k directions :=
      congrArg (fun L => L directions)
        (symmetrizedCoefficient_eq_iteratedFDeriv (hq.comp hp) k).symm
    _ = _ := symmetrizedCoefficient_comp q p k directions

variable {Context : Type t} {c d : OrdinaryChart Context} {n : ℕ}

namespace OrdinaryChartMap

/-- Taylor extraction agrees with any pointwise choice of genuine series
at the pulled-back ordinary argument. No regularity of that choice is
assumed; the averaged contraction is an ordinary analytic germ. -/
theorem taylorJet_eq_symmetrized_of_series (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (f : (Fin d.dimension → ℝ) → ℝ) (hf : AnalyticAt ℝ f d.point)
    (p : (Fin d.dimension → ℝ) → FormalMultilinearSeries ℝ (Fin d.dimension → ℝ) ℝ)
    (hp : ∀ᶠ y in 𝓝 d.point, HasFPowerSeriesAt f (p y) y) :
    ChartGerm.germHom c (φ.taylorJet Δ word (ChartGerm.ofFun f hf)) =
      ((fun z => symmetrizedCoefficient (p (φ.toFun z)) word.length
        (fun j => Δ.coefficientVector (word.get j) z)) : Germ (𝓝 c.point) ℝ) := by
  rw [taylorJet_eq_multilinear]
  apply Germ.coe_eq.mpr
  have ht : Tendsto φ.toFun (𝓝 c.point) (𝓝 d.point) :=
    φ.map_point ▸ φ.analytic.continuousAt
  filter_upwards [ht.eventually hp] with z hz
  rw [symmetrizedCoefficient_eq_iteratedFDeriv hz]
  rfl

/-- The symmetric series evaluation is analytic as a function germ even
when the unsymmetrized series was chosen without regularity in its center. -/
theorem analytic_symmetrizedTaylor_of_series (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (f : (Fin d.dimension → ℝ) → ℝ) (hf : AnalyticAt ℝ f d.point)
    (p : (Fin d.dimension → ℝ) → FormalMultilinearSeries ℝ (Fin d.dimension → ℝ) ℝ)
    (hp : ∀ᶠ y in 𝓝 d.point, HasFPowerSeriesAt f (p y) y) :
    AnalyticAt ℝ (fun z => symmetrizedCoefficient (p (φ.toFun z)) word.length
      (fun j => Δ.coefficientVector (word.get j) z)) c.point := by
  apply (φ.analytic_normalizedMultilinearTaylor Δ word f hf).congr
  apply Germ.coe_eq.mp
  exact (φ.taylorJet_eq_multilinear Δ word f hf).symm.trans
    (φ.taylorJet_eq_symmetrized_of_series Δ word f hf p hp)

/-- For a fixed Taylor word, composition of actual analytic functions
gives the finite symmetric block formula as an equality of ordinary germs.
All constant terms are evaluated at the retained ordinary argument. -/
theorem taylorJet_comp_of_series (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (f : (Fin d.dimension → ℝ) → F) (g : F → ℝ)
    (hf : AnalyticAt ℝ f d.point) (hg : AnalyticAt ℝ g (f d.point))
    (p : (Fin d.dimension → ℝ) → FormalMultilinearSeries ℝ (Fin d.dimension → ℝ) F)
    (q : (Fin d.dimension → ℝ) → FormalMultilinearSeries ℝ F ℝ)
    (hp : ∀ᶠ y in 𝓝 d.point, HasFPowerSeriesAt f (p y) y)
    (hq : ∀ᶠ y in 𝓝 d.point, HasFPowerSeriesAt g (q y) (f y)) :
    ChartGerm.germHom c (φ.taylorJet Δ word (ChartGerm.ofFun (g ∘ f) (hg.comp hf))) =
      ((fun z => (word.length.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin word.length), ∑ C : Composition word.length,
          q (φ.toFun z) C.length ((p (φ.toFun z)).applyComposition C
            (fun j => Δ.coefficientVector (word.get (σ j)) z))) : Germ (𝓝 c.point) ℝ) := by
  have hcomp : ∀ᶠ y in 𝓝 d.point,
      HasFPowerSeriesAt (g ∘ f) ((q y).comp (p y)) y := by
    filter_upwards [hp, hq] with y hpy hqy
    exact hqy.comp hpy
  rw [φ.taylorJet_eq_symmetrized_of_series Δ word (g ∘ f) (hg.comp hf)
    (fun y => (q y).comp (p y)) hcomp]
  apply Germ.coe_eq.mpr
  filter_upwards [] with z
  simpa only [smul_eq_mul, Function.comp_def] using
    symmetrizedCoefficient_comp (q (φ.toFun z)) (p (φ.toFun z)) word.length
      (fun j => Δ.coefficientVector (word.get j) z)

end OrdinaryChartMap

#print axioms symmetrizedCoefficient_eq_iteratedFDeriv
#print axioms symmetrizedCoefficient_congr
#print axioms symmetrizedCoefficient_perm
#print axioms symmetrizedCoefficient_comp
#print axioms normalized_iteratedFDeriv_comp
#print axioms OrdinaryChartMap.taylorJet_eq_symmetrized_of_series
#print axioms OrdinaryChartMap.analytic_symmetrizedTaylor_of_series
#print axioms OrdinaryChartMap.taylorJet_comp_of_series

end Hilbert16.Retest
