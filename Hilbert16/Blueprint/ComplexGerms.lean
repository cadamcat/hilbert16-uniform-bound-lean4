import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Germ
import Mathlib.Algebra.Ring.Subring.Basic
/-!
# Complex-valued ordinary analytic coefficient germs

Lateral coefficients are actual complex-valued real analytic germs. Equality is equality
on some neighborhood of the selected point. Differentiation and ordinary
analytic pullback descend to this equality without choosing a common domain
for all future requests.
-/

noncomputable section

open Filter
open scoped Topology

namespace Hilbert16.Blueprint

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The scalar germs having an analytic representative at the selected point. -/
def complexAnalyticGermSubring (x : E) : Subring (Germ (𝓝 x) ℂ) where
  carrier := {g | ∃ f : E → ℂ, (f : Germ (𝓝 x) ℂ) = g ∧ AnalyticAt ℝ f x}
  zero_mem' := ⟨0, rfl, analyticAt_const⟩
  one_mem' := ⟨1, rfl, analyticAt_const⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f + g, rfl, hf.add hg⟩
  neg_mem' := by
    rintro _ ⟨f, rfl, hf⟩
    exact ⟨-f, rfl, hf.neg⟩
  mul_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f * g, rfl, hf.mul hg⟩

/-- The ring of ordinary complex-valued real analytic germs at a specified ordinary point. -/
abbrev ComplexOrdinaryGerm (x : E) := complexAnalyticGermSubring x

namespace ComplexOrdinaryGerm

variable {x : E} {y : F}

/-- Form an ordinary coefficient germ from an analytic function. -/
def ofFun (f : E → ℂ) (hf : AnalyticAt ℝ f x) : ComplexOrdinaryGerm x :=
  ⟨f, f, rfl, hf⟩

/-- Equality of representatives on a neighborhood is exactly germ equality. -/
theorem ofFun_eq_iff {f g : E → ℂ} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) : ofFun f hf = ofFun g hg ↔ f =ᶠ[𝓝 x] g := by
  rw [Subtype.ext_iff]
  exact Germ.coe_eq

/-- A representative is selected only for proving formulas; operations below
are independent of this selection. -/
def representative (f : ComplexOrdinaryGerm x) : E → ℂ := f.property.choose

theorem germ_representative (f : ComplexOrdinaryGerm x) :
    (representative f : Germ (𝓝 x) ℂ) = f.val := f.property.choose_spec.1

theorem analytic_representative (f : ComplexOrdinaryGerm x) :
    AnalyticAt ℝ (representative f) x := f.property.choose_spec.2

@[simp]
theorem ofFun_representative (f : ComplexOrdinaryGerm x) :
    ofFun (representative f) (analytic_representative f) = f :=
  Subtype.ext (germ_representative f)

/-- Differentiate in a fixed ambient direction before any graph restriction. -/
def directionalDerivative (v : E) (f : ComplexOrdinaryGerm x) : ComplexOrdinaryGerm x := by
  refine ⟨Germ.map' (fun g z => fderiv ℝ g z v)
    (fun g h hgh => (hgh.fderiv (𝕜 := ℝ)).mono fun z hz =>
      congrArg (fun L : E →L[ℝ] ℂ => L v) hz)
    f.val, ?_⟩
  rcases f.property with ⟨g, hg, hga⟩
  refine ⟨(fun z => fderiv ℝ g z v), ?_,
    ((ContinuousLinearMap.apply ℝ ℂ v).analyticAt _).comp hga.fderiv⟩
  exact congrArg (Germ.map' (fun h z => fderiv ℝ h z v)
    (fun g h hgh => (hgh.fderiv (𝕜 := ℝ)).mono fun z hz =>
      congrArg (fun L : E →L[ℝ] ℂ => L v) hz)) hg

@[simp]
theorem directionalDerivative_ofFun (v : E) (f : E → ℂ)
    (hf : AnalyticAt ℝ f x) :
    (directionalDerivative v (ofFun f hf)).val =
      ((fun z => fderiv ℝ f z v) : Germ (𝓝 x) ℂ) := rfl

@[simp]
theorem directionalDerivative_zero (v : E) :
    directionalDerivative v (0 : ComplexOrdinaryGerm x) = 0 := by
  apply Subtype.ext
  change ((fun z => fderiv ℝ (0 : E → ℂ) z v) : Germ (𝓝 x) ℂ) = 0
  simp only [fderiv_zero]
  rfl

/-- Ordinary analytic pullback, defined on germ classes. -/
def pullback (φ : E → F) (hφ : AnalyticAt ℝ φ x) (hxy : φ x = y) :
    ComplexOrdinaryGerm y →+* ComplexOrdinaryGerm x where
  toFun f := by
    have ht : Tendsto φ (𝓝 x) (𝓝 y) := hxy ▸ hφ.continuousAt
    refine ⟨f.val.compTendsto φ ht, ?_⟩
    rcases f.property with ⟨g, hg, hga⟩
    rw [← hg, Germ.coe_compTendsto]
    exact ⟨g ∘ φ, rfl, hga.comp_of_eq hφ hxy⟩
  map_zero' := Subtype.ext rfl
  map_one' := Subtype.ext rfl
  map_add' f g := by
    apply Subtype.ext
    rcases f.property with ⟨f', hf, _⟩
    rcases g.property with ⟨g', hg, _⟩
    change (f.val + g.val).compTendsto φ (hxy ▸ hφ.continuousAt) =
      f.val.compTendsto φ (hxy ▸ hφ.continuousAt) +
        g.val.compTendsto φ (hxy ▸ hφ.continuousAt)
    rw [← hf, ← hg]
    rfl
  map_mul' f g := by
    apply Subtype.ext
    rcases f.property with ⟨f', hf, _⟩
    rcases g.property with ⟨g', hg, _⟩
    change (f.val * g.val).compTendsto φ (hxy ▸ hφ.continuousAt) =
      f.val.compTendsto φ (hxy ▸ hφ.continuousAt) *
        g.val.compTendsto φ (hxy ▸ hφ.continuousAt)
    rw [← hf, ← hg]
    rfl

@[simp]
theorem pullback_ofFun (φ : E → F) (hφ : AnalyticAt ℝ φ x) (hxy : φ x = y)
    (f : F → ℂ) (hf : AnalyticAt ℝ f y) :
    pullback φ hφ hxy (ofFun f hf) = ofFun (f ∘ φ) (hf.comp_of_eq hφ hxy) := rfl

/-- The chain rule for a pullback uses the derivative of its coordinate map;
the resulting ambient direction is allowed to vary with the ordinary point. -/
theorem directionalDerivative_pullback [CompleteSpace F] (v : E) (φ : E → F)
    (hφ : AnalyticAt ℝ φ x) (hxy : φ x = y) (f : ComplexOrdinaryGerm y) :
    (directionalDerivative v (pullback φ hφ hxy f)).val =
      ((fun z => fderiv ℝ (representative f) (φ z) (fderiv ℝ φ z v)) :
        Germ (𝓝 x) ℂ) := by
  have hpb : pullback φ hφ hxy f =
      ofFun ((representative f) ∘ φ)
        ((analytic_representative f).comp_of_eq hφ hxy) := by
    conv_lhs => rw [← ofFun_representative f]
    rfl
  rw [hpb, directionalDerivative_ofFun]
  apply Germ.coe_eq.mpr
  have ht : Tendsto φ (𝓝 x) (𝓝 y) := hxy ▸ hφ.continuousAt
  filter_upwards [hφ.eventually_analyticAt,
    ht.eventually (analytic_representative f).eventually_analyticAt] with z hz hgz
  exact congrArg (fun L : E →L[ℝ] ℂ => L v)
    (fderiv_comp z hgz.differentiableAt hz.differentiableAt)

#print axioms complexAnalyticGermSubring
#print axioms directionalDerivative
#print axioms directionalDerivative_zero
#print axioms pullback
#print axioms directionalDerivative_pullback

end ComplexOrdinaryGerm
end Hilbert16.Blueprint
