import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayDerivation
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.ImplicitCorrection
import Hilbert16.Retest.ImplicitFiber
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorContraction
import Hilbert16.Retest.TaylorExtraction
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

/-- The actual degree-one Taylor term, regarded as a linear map. -/
def rootJacobian (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (F : Fin r → ChartGerm d) :
    (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin r → ChartGerm c) :=
  (MultilinearMap.ofSubsingleton (ChartGerm c) (Fin r → ChartGerm c)
    (Fin r → ChartGerm c) (0 : Fin 1)).symm (φ.rootTaylorTerm L 1 F)

/-- The computed Jacobian is the pulled-back ambient differential in
the selected root directions. -/
theorem rootJacobian_apply (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (F : Fin r → ChartGerm d) (v : Fin r → ChartGerm c) (i : Fin r) :
    φ.rootJacobian L F v i =
      ∑ j : Fin d.dimension, L v j * φ.pullback (ChartGerm.coordinateDerivative j (F i)) := by
  exact φ.taylorContraction_degree_one (F i) (fun _ => L v)

/-- Every degree-one tuple is evaluated by the computed Jacobian. -/
theorem rootTaylorTerm_degree_one (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (F : Fin r → ChartGerm d) (v : Fin 1 → Fin r → ChartGerm c) :
    φ.rootTaylorTerm L 1 F v = φ.rootJacobian L F (v 0) := by
  change φ.rootTaylorTerm L 1 F v = φ.rootTaylorTerm L 1 F (fun _ => v 0)
  congr 1
  funext j
  exact congrArg v (Subsingleton.elim j 0)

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

/-- Applying the selected Jacobian undoes inverse normalization exactly. -/
theorem jacobian_normalizedRootTerm (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (F : Fin r → ChartGerm d) (v : Fin k → Fin r → ChartGerm c) :
    J (φ.normalizedRootTerm L J k F v) = -φ.rootTaylorTerm L k F v := by
  simp

/-- The ordinary root identity removes the zero-seed constant term. -/
theorem normalizedRootTerm_degree_zero (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (F : Fin r → ChartGerm d) (hroot : ∀ i, φ.pullback (F i) = 0)
    (v : Fin 0 → Fin r → ChartGerm c) : φ.normalizedRootTerm L J 0 F v = 0 := by
  simp [hroot]
  rfl

/-- An explicit identification with the computed Jacobian removes the
zero-seed linear term, leaving minus the correction vector. -/
theorem normalizedRootTerm_degree_one (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (F : Fin r → ChartGerm d) (hJ : J.toLinearMap = φ.rootJacobian L F)
    (v : Fin 1 → Fin r → ChartGerm c) :
    φ.normalizedRootTerm L J 1 F v = -v 0 := by
  rw [normalizedRootTerm_apply, rootTaylorTerm_degree_one, ← hJ]
  simp

/-- Analytic vector weights retain symmetry in all correction positions. -/
theorem normalizedRootTerm_symmetric (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (F : Fin r → ChartGerm d) (σ : Equiv.Perm (Fin k)) :
    (φ.normalizedRootTerm L J k F).domDomCongr σ = φ.normalizedRootTerm L J k F := by
  apply MultilinearMap.ext
  intro v
  change -J.symm (φ.rootTaylorTerm L k F (fun j => v (σ j))) =
    -J.symm (φ.rootTaylorTerm L k F v)
  congr 2
  funext i
  exact congrArg (fun M => M (fun j => L (v j))) (φ.taylorContraction_symmetric (F i) σ)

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

/-- Linear root directions introduce no new increment exponents. -/
theorem support_ofRootDirections_subset
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (a : CoefficientArray n (Fin r → ChartGerm c))
    (ha : ∀ g ∈ Function.support a.coeff, 0 < g) :
    (ofRootDirections L a ha).support ⊆ Function.support a.coeff := by
  intro g hg
  rcases Set.mem_iUnion.mp hg with ⟨i, hi⟩
  exact CoefficientArray.support_coefficientMap_subset
    (((LinearMap.proj i).comp L).toAddMonoidHom) a hi

end PositiveChartIncrements

namespace OrdinaryChartMap

/-- The concrete ambient extraction weight equals the universal vector
Taylor term on the actual root coefficient tuple. -/
theorem rootTaylorTerm_eq_taylorJet (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (F : Fin r → ChartGerm d) (a : CoefficientArray n (Fin r → ChartGerm c))
    (ha : ∀ g ∈ Function.support a.coeff, 0 < g) (word : List (FlagExponent n)) (i : Fin r) :
    φ.rootTaylorTerm L word.length F (fun j => a.coeff (word.get j)) i =
      φ.taylorJet (PositiveChartIncrements.ofRootDirections L a ha) word (F i) := by
  exact φ.taylorContraction_eq_taylorJet (PositiveChartIncrements.ofRootDirections L a ha) word (F i)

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

/-- The constructed analytic correction has only positive exponents. -/
theorem analyticImplicitCorrection_positive (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d))
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b) :
    ∀ g ∈ Function.support (φ.analyticImplicitCorrection L J Q hB hpos).coeff, 0 < g :=
  implicitCorrection_support_positive hB hpos _

/-- Its constant coefficient vanishes. -/
@[simp]
theorem analyticImplicitCorrection_zero (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d))
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b) :
    (φ.analyticImplicitCorrection L J Q hB hpos).coeff 0 = 0 :=
  coeff_implicitCorrection_zero hB hpos _

/-- The analytic correction solves its actual normalized nonlinear
coefficient equation, with no assumed solution array. -/
theorem analyticImplicitCorrection_coeff_eq (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d))
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b) (g : FlagExponent n) :
    (φ.analyticImplicitCorrection L J Q hB hpos).coeff g =
      implicitCoefficientFunctional hB hpos
        (fun seed degree v => φ.normalizedRootTerm L J degree (fun i => (Q i).coeff seed) v)
        (φ.analyticImplicitCorrection L J Q hB hpos).coeff g :=
  implicitCorrection_coeff_eq hB hpos _ g

end OrdinaryChartMap

#print axioms OrdinaryChartMap.rootTaylorTerm
#print axioms OrdinaryChartMap.rootJacobian_apply
#print axioms OrdinaryChartMap.rootTaylorTerm_degree_one
#print axioms OrdinaryChartMap.normalizedRootTerm
#print axioms OrdinaryChartMap.jacobian_normalizedRootTerm
#print axioms OrdinaryChartMap.normalizedRootTerm_degree_zero
#print axioms OrdinaryChartMap.normalizedRootTerm_degree_one
#print axioms OrdinaryChartMap.normalizedRootTerm_symmetric
#print axioms PositiveChartIncrements.ofRootDirections
#print axioms PositiveChartIncrements.support_ofRootDirections_subset
#print axioms OrdinaryChartMap.rootTaylorTerm_eq_taylorJet
#print axioms OrdinaryChartMap.analyticImplicitCorrection
#print axioms OrdinaryChartMap.analyticImplicitCorrection_positive
#print axioms OrdinaryChartMap.analyticImplicitCorrection_zero
#print axioms OrdinaryChartMap.analyticImplicitCorrection_coeff_eq

end Hilbert16.Retest
