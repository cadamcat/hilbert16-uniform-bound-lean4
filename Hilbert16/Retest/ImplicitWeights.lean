import Hilbert16.Retest.ArrayDerivation
import Hilbert16.Retest.ImplicitCorrection
import Hilbert16.Retest.TaylorContraction
/-!
# Analytic vector weights for implicit coefficient recursion

Actual Taylor contractions are applied componentwise after fixed linear
root directions. Their degree-one map is the ordinary germ Jacobian.
Its inverse normalizes the nonlinear coefficient recursion. Positive root
arrays give actual ambient increments with precisely these Taylor weights.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u

variable {Context : Type u} {c d : OrdinaryChart Context} {n r k : ℕ}
  {B : Set (FlagExponent n)}

namespace OrdinaryChartMap

/-- Componentwise analytic Taylor contraction in fixed root directions. -/
def rootTaylorTerm (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (k : ℕ) (F : Fin r → ChartGerm d) :
    MultilinearMap (ChartGerm c) (fun _ : Fin k => Fin r → ChartGerm c)
      (Fin r → ChartGerm c) :=
  (MultilinearMap.pi (fun i => φ.taylorContraction k (F i))).compLinearMap (fun _ => L)

/-- Each equation component uses its actual ambient Taylor contraction. -/
@[simp]
theorem rootTaylorTerm_apply (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (F : Fin r → ChartGerm d) (v : Fin k → Fin r → ChartGerm c) (i : Fin r) :
    φ.rootTaylorTerm L k F v i = φ.taylorContraction k (F i) (fun j => L (v j)) := rfl

/-- The zero-degree vector term is ordinary pullback. -/
@[simp]
theorem rootTaylorTerm_degree_zero (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (F : Fin r → ChartGerm d) (v : Fin 0 → Fin r → ChartGerm c) :
    φ.rootTaylorTerm L 0 F v = fun i => φ.pullback (F i) := by
  funext i
  exact φ.taylorContraction_degree_zero (F i) _

/-- Inverse-Jacobian normalization of actual analytic vector Taylor terms. -/
def normalizedRootTerm (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (k : ℕ) (F : Fin r → ChartGerm d) :
    MultilinearMap (ChartGerm c) (fun _ : Fin k => Fin r → ChartGerm c)
      (Fin r → ChartGerm c) :=
  (-J.symm.toLinearMap).compMultilinearMap (φ.rootTaylorTerm L k F)

/-- The normalization uses the actual selected inverse. -/
@[simp]
theorem normalizedRootTerm_apply (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (F : Fin r → ChartGerm d) (v : Fin k → Fin r → ChartGerm c) :
    φ.normalizedRootTerm L J k F v = -J.symm (φ.rootTaylorTerm L k F v) := rfl

end OrdinaryChartMap

namespace PositiveChartIncrements

/-- A positive root array gives actual ambient slot increments by fixed
germ-linear directions. Unused ordinary slots may have zero directions. -/
def ofRootDirections
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (a : CoefficientArray n (Fin r → ChartGerm c))
    (ha : ∀ g ∈ Function.support a.coeff, 0 < g) : PositiveChartIncrements n c d where
  value i := CoefficientArray.coefficientMap
    (((LinearMap.proj i).comp L).toAddMonoidHom) a
  positive i g hg := ha g
    (CoefficientArray.support_coefficientMap_subset
      (((LinearMap.proj i).comp L).toAddMonoidHom) a hg)

/-- Ambient increment coefficients are the exact root directions. -/
@[simp]
theorem ofRootDirections_coeff
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (a : CoefficientArray n (Fin r → ChartGerm c))
    (ha : ∀ g ∈ Function.support a.coeff, 0 < g) (i : Fin d.dimension) (g : FlagExponent n) :
    ((ofRootDirections L a ha).value i).coeff g = L (a.coeff g) i := rfl

end PositiveChartIncrements

namespace OrdinaryChartMap

/-- Construct the vector correction with genuine analytic weights and
the selected inverse Jacobian, by the finite well-founded recursion. -/
def analyticImplicitCorrection (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d))
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b) :
    CoefficientArray n (Fin r → ChartGerm c) :=
  implicitCorrection hB hpos
    (fun seed degree v => φ.normalizedRootTerm L J degree (fun i => (Q i).coeff seed) v)

/-- Its constant coefficient vanishes. -/
@[simp]
theorem analyticImplicitCorrection_zero (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d))
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b) :
    (φ.analyticImplicitCorrection L J Q hB hpos).coeff 0 = 0 :=
  coeff_implicitCorrection_zero hB hpos _

end OrdinaryChartMap

end Hilbert16.Retest
