import Mathlib.Analysis.Complex.RealDeriv
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Retest.OrdinaryGerm
/-!
# Real-coordinate adapters for lateral coefficient germs

A complex-valued ordinary germ is determined by its real and imaginary parts.
Thus chart-tagged real coefficient identities apply componentwise to lateral
coefficients while the formal support and extraction carrier stays unchanged.
-/

noncomputable section

namespace Hilbert16.Blueprint.ComplexOrdinaryGerm

open Filter
open scoped Topology

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-- Real and imaginary coefficient components remain actual analytic germs. -/
def realPart (f : ComplexOrdinaryGerm x) : Retest.OrdinaryGerm x := by
  refine ⟨Germ.map Complex.re f.val, ?_⟩
  rcases f.property with ⟨g, hg, hga⟩
  rw [← hg, Germ.map_coe]
  exact ⟨Complex.re ∘ g, rfl, (Complex.reCLM.analyticAt _).comp hga⟩

def imagPart (f : ComplexOrdinaryGerm x) : Retest.OrdinaryGerm x := by
  refine ⟨Germ.map Complex.im f.val, ?_⟩
  rcases f.property with ⟨g, hg, hga⟩
  rw [← hg, Germ.map_coe]
  exact ⟨Complex.im ∘ g, rfl, (Complex.imCLM.analyticAt _).comp hga⟩

@[simp]
theorem realPart_ofFun (g : E → ℂ) (hg : AnalyticAt ℝ g x) :
    realPart (ofFun g hg) =
      Retest.OrdinaryGerm.ofFun (Complex.re ∘ g) ((Complex.reCLM.analyticAt _).comp hg) := rfl

@[simp]
theorem imagPart_ofFun (g : E → ℂ) (hg : AnalyticAt ℝ g x) :
    imagPart (ofFun g hg) =
      Retest.OrdinaryGerm.ofFun (Complex.im ∘ g) ((Complex.imCLM.analyticAt _).comp hg) := rfl

/-- Equality of both real analytic components is equality of the lateral germ. -/
theorem ext_parts {f g : ComplexOrdinaryGerm x}
    (hre : realPart f = realPart g) (him : imagPart f = imagPart g) : f = g := by
  rcases f.property with ⟨f', hf, hfa⟩
  rcases g.property with ⟨g', hg, hga⟩
  apply Subtype.ext
  rw [← hf, ← hg]
  apply Germ.coe_eq.mpr
  have hre' : Complex.re ∘ f' =ᶠ[𝓝 x] Complex.re ∘ g' := by
    have h := congrArg Subtype.val hre
    change Germ.map Complex.re f.val = Germ.map Complex.re g.val at h
    rw [← hf, ← hg, Germ.map_coe, Germ.map_coe] at h
    exact Germ.coe_eq.mp h
  have him' : Complex.im ∘ f' =ᶠ[𝓝 x] Complex.im ∘ g' := by
    have h := congrArg Subtype.val him
    change Germ.map Complex.im f.val = Germ.map Complex.im g.val at h
    rw [← hf, ← hg, Germ.map_coe, Germ.map_coe] at h
    exact Germ.coe_eq.mp h
  filter_upwards [hre', him'] with y hyre hyim
  exact Complex.ext hyre hyim

/-- Real projections commute with the actual ambient directional derivative. -/
theorem realPart_derivative (v : E) (f : ComplexOrdinaryGerm x) :
    realPart (directionalDerivative v f) =
      Retest.OrdinaryGerm.directionalDerivative v (realPart f) := by
  rw [← ofFun_representative f]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [(analytic_representative f).eventually_analyticAt] with y hy
  change (fderiv ℝ (representative f) y v).re =
    fderiv ℝ (Complex.re ∘ representative f) y v
  exact (congrArg (fun L : E →L[ℝ] ℝ => L v)
    (Complex.reCLM.hasFDerivAt.comp y hy.differentiableAt.hasFDerivAt).fderiv).symm

/-- Imaginary projections obey the same ambient-coordinate rule. -/
theorem imagPart_derivative (v : E) (f : ComplexOrdinaryGerm x) :
    imagPart (directionalDerivative v f) =
      Retest.OrdinaryGerm.directionalDerivative v (imagPart f) := by
  rw [← ofFun_representative f]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [(analytic_representative f).eventually_analyticAt] with y hy
  change (fderiv ℝ (representative f) y v).im =
    fderiv ℝ (Complex.im ∘ representative f) y v
  exact (congrArg (fun L : E →L[ℝ] ℝ => L v)
    (Complex.imCLM.hasFDerivAt.comp y hy.differentiableAt.hasFDerivAt).fderiv).symm

#print axioms ext_parts
#print axioms realPart_derivative
#print axioms imagPart_derivative

end Hilbert16.Blueprint.ComplexOrdinaryGerm
