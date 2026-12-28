import Mathlib.RingTheory.HahnSeries.Summable
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.GraphPartials
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Tools.RetestFormalCorrectionPolynomial
import Hilbert16.CleanRoom.Tools.RetestFormalMatrixPositive
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.Retest.BackgroundImplicitWeights
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The inverse of the complete formal ambient Jacobian -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical Hilbert16.Retest Hilbert16.ImplicitRoots Hilbert16.EliminationNumerics
open scoped Topology

/-- The nonnegative part of the full Hahn ring. -/
def nonnegativeHahnSubring (m : ℕ) (R : Type*) [CommRing R] : Subring (HahnSeries (FlagExponent m) R) where
  carrier := {X | ∀ g ∈ X.support, 0 ≤ g}
  zero_mem' := by simp
  one_mem' := by
    intro g hg
    have h := HahnSeries.support_single_subset (a := (0 : FlagExponent m)) (r := (1 : R))
    have eq : g = 0 := h (by simpa only [HahnSeries.single_zero_one] using hg)
    simp [eq]
  add_mem' {X Y} hX hY := by
    intro g hg
    exact (HahnSeries.support_add_subset X Y hg).elim (hX g) (hY g)
  neg_mem' {X} hX := fun g hg => hX g (HahnSeries.support_neg_subset X hg)
  mul_mem' {X Y} hX hY := by
    intro g hg
    obtain ⟨a,ha,b,hb,rfl⟩ := HahnSeries.support_mul_subset hg
    exact add_nonneg (hX a ha) (hY b hb)

/-- At exponent zero the product of nonnegative series is the product of
their constant coefficients. -/
def nonnegativeHahnConstant (m : ℕ) (R : Type*) [CommRing R] : nonnegativeHahnSubring m R →+* R where
  toFun X := X.val.coeff 0
  map_zero' := rfl
  map_one' := by simp
  map_add' _ _ := rfl
  map_mul' X Y := by
    change (X.val * Y.val).coeff 0 = X.val.coeff 0 * Y.val.coeff 0
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_single (0,0)
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      have both := nonnegative_summands_eq_zero (X.property p.1 hp.1) (Y.property p.2 hp.2.1) hp.2.2
      exact False.elim (hne (Prod.ext both.1 both.2))
    · intro missing
      by_cases hX : X.val.coeff 0 = 0
      · rw [hX,zero_mul]
      · have hY : Y.val.coeff 0 = 0 := by
          by_contra hn
          exact missing (Finset.mem_antidiagonal.mpr ⟨hX,hn,zero_add _⟩)
        rw [hY,mul_zero]

/-- An analytic ordinary germ whose base value is nonzero has its
ordinary inverse in the same analytic germ ring. -/
theorem ordinaryGerm_isUnit_of_value {d : ℕ} {a : Space d} (c : ComplexOrdinaryGerm a)
    (nonzero : c.val.value ≠ 0) : IsUnit c := by
  let f := ComplexOrdinaryGerm.representative c
  have fa := ComplexOrdinaryGerm.analytic_representative c
  have germ := ComplexOrdinaryGerm.germ_representative c
  have ne : f a ≠ 0 := by
    intro hz
    exact nonzero ((congrArg Germ.value germ).symm.trans hz)
  let inv := ComplexOrdinaryGerm.ofFun (fun x => (f x)⁻¹) (fa.inv ne)
  apply IsUnit.of_mul_eq_one inv
  apply Subtype.ext
  change c.val * (fun x => (f x)⁻¹ : Space d → ℂ) = 1
  rw [← germ]
  change ((fun x => f x * (f x)⁻¹) : Germ (𝓝 a) ℂ) = ((fun _ : Space d => (1 : ℂ)) : Germ (𝓝 a) ℂ)
  apply Germ.coe_eq.mpr
  filter_upwards [fa.continuousAt.eventually_ne ne] with x hx
  exact mul_inv_cancel₀ hx

/-- The ordinary value homomorphism in the analytic germ ring. -/
def ordinaryGermValueHom {d : ℕ} (a : Space d) : ComplexOrdinaryGerm a →+* ℂ :=
  Germ.valueRingHom.comp (complexAnalyticGermSubring a).subtype

/-- A nonnegative Hahn series with a unit ordinary constant is a unit
in the full Hahn ring. -/
theorem nonnegativeHahn_isUnit {m : ℕ} {d : ℕ} {a : Space d}
    (X : nonnegativeHahnSubring m (ComplexOrdinaryGerm a)) (nonzero : X.val.coeff 0 ≠ 0)
    (constant : IsUnit (X.val.coeff 0)) : IsUnit X.val := by
  have order : X.val.orderTop = (0 : FlagExponent m) :=
    HahnSeries.orderTop_eq_of_le nonzero X.property
  apply HahnSeries.isUnit_of_isUnit_leadingCoeff_AddUnitOrder
  · simpa only [HahnSeries.leadingCoeff,order,WithTop.recTopCoe_coe] using constant
  · exact AddGroup.isAddUnit _

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

local notation "series" => HahnSeries (FlagExponent m) (ComplexOrdinaryGerm (Fin.append b u))

/-- The degree-one zero-child tensor is exactly one ambient Wirtinger derivative. -/
theorem formalOwningMatrix_series (symbols : OwningDerivativeSymbols S.context) (sign : Bool)
    (j : Fin m) (i l : Fin q) :
    formalOwningMatrix symbols sign j i l =
      (unknownWirtingerArrayDerivative symbols l sign (owningSliceArray (P.equation i).tree sign j 0)).toHahnSeries := by
  simp [formalOwningMatrix,formalOwningTensorSeries,unknownArrayJet,List.ofFn_succ]

/-- Every entry of the complete Jacobian has nonnegative support. -/
theorem formalOwningMatrix_nonnegative (symbols : OwningDerivativeSymbols S.context) (sign : Bool)
    (j : Fin m) (i l : Fin q) : formalOwningMatrix symbols sign j i l ∈ nonnegativeHahnSubring m (ComplexOrdinaryGerm (Fin.append b u)) := by
  intro g hg
  apply le_of_not_gt
  intro neg
  rw [formalOwningMatrix_series] at hg
  exact hg (unknownWirtingerArrayDerivative_nonnegative symbols l sign _
    (owningSliceArray_zero_nonnegative _ (P.positive i) sign j) g neg)

/-- The ordinary coefficient of the entire formal Jacobian is the
unknown derivative of the original limiting equation germ. -/
theorem formalOwningMatrix_coeff_zero (symbols : OwningDerivativeSymbols S.context) (sign : Bool)
    (j : Fin m) (i l : Fin q) :
    (formalOwningMatrix symbols sign j i l).coeff 0 =
      ComplexOrdinaryGerm.directionalDerivative (Pi.single (Fin.natAdd n l) 1) (((P.equation i).tree.array sign).coeff 0) := by
  rw [formalOwningMatrix_series]
  change (unknownWirtingerArrayDerivative symbols l sign (owningSliceArray (P.equation i).tree sign j 0)).coeff 0 = _
  rw [unknownWirtingerArrayDerivative_coeff_zero _ _ _ _ (owningSliceArray_zero_nonnegative _ (P.positive i) sign j),
    owningSliceArray_zero_coeff_zero]

/-- The original ambient zero coefficient, evaluated at the base, is the
complexification of the real limiting Jacobian. -/
theorem formalOwningMatrix_base (symbols : OwningDerivativeSymbols S.context) (sign : Bool)
    (j : Fin m) (i l : Fin q) :
    ordinaryGermValueHom _ ((formalOwningMatrix symbols sign j i l).coeff 0) =
      (fderiv ℝ (fun x => P.limitingEquation (Fin.append b x)) u (Pi.single l 1) i : ℂ) := by
  let f : Space (n+q) → ℂ := fun y => (P.limitingEquation y i : ℂ)
  let proj : Space q →L[ℝ] ℂ := (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj i)
  have fA : AnalyticAt ℝ f (Fin.append b u) := (proj.analyticAt (P.limitingEquation (Fin.append b u))).comp P.limiting_analytic
  rw [formalOwningMatrix_coeff_zero,← P.zero_coefficient]
  change Germ.value ((ComplexOrdinaryGerm.directionalDerivative (Pi.single (Fin.natAdd n l) 1)
    (ComplexOrdinaryGerm.ofFun f fA)).val) = _
  rw [ComplexOrdinaryGerm.directionalDerivative_ofFun,Germ.value_ofFun]
  let append := fun x : Space q => Fin.append b x
  have appendA : AnalyticAt ℝ append u := by
    simpa only [append,Function.comp_def,appendL_apply] using
      ((appendL ℝ ℝ n q).analyticAt (b,u)).comp (analyticAt_const.prod analyticAt_id)
  have appendDeriv : fderiv ℝ append u (Pi.single l 1) = Pi.single (Fin.natAdd n l) 1 := by
    have hmap : HasFDerivAt append (unkIncl n q) u := by
      have eq : append = fun x => srcIncl n q b + unkIncl n q x := by
        funext x
        exact append_eq_add b x
      rw [eq]
      exact (unkIncl n q).hasFDerivAt.const_add _
    rw [hmap.fderiv,Hilbert16.CleanRoom.unknown_single]
  have h := (fA.differentiableAt.hasFDerivAt.comp u appendA.differentiableAt.hasFDerivAt).fderiv
  have h' := (proj.hasFDerivAt.comp u (P.limiting_analytic.comp appendA).differentiableAt.hasFDerivAt).fderiv
  have eq : f ∘ append = proj ∘ (P.limitingEquation ∘ append) := rfl
  rw [eq,h'] at h
  have atDir := congrArg (fun L : Space q →L[ℝ] ℂ => L (Pi.single l 1)) h
  simp only [ContinuousLinearMap.comp_apply,appendDeriv] at atDir
  exact atDir.symm

#print axioms formalOwningMatrix_nonnegative
#print axioms formalOwningMatrix_coeff_zero
#print axioms formalOwningMatrix_base

end Hilbert16.Blueprint
