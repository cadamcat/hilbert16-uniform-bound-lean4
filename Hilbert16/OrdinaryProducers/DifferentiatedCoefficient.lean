import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.OwningSupportBridge
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayDerivation
import Hilbert16.Retest.DerivativeSupport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Exponent-zero coefficient of a differentiated packet

Formal differentiation of a nonnegative monomial series retains, at
exponent zero, only the ordinary derivative of the original germ. Euler
weights of the logarithmic rates vanish there, including when later rate
coordinates are negative.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Constant ordinary germs are the complex values of real scalars. -/
def complexOrdinaryConst (b : Space n) : ℝ →+* ComplexOrdinaryGerm b where
  toFun r := ComplexOrdinaryGerm.ofFun (fun _ => (r : ℂ)) analyticAt_const
  map_zero' := by
    apply Subtype.ext
    rfl
  map_one' := by
    apply Subtype.ext
    rfl
  map_add' r s := by
    apply Subtype.ext
    change ((fun _ : Space n => ((r + s : ℝ) : ℂ)) : Germ (𝓝 b) ℂ) =
      ((fun _ : Space n => (r : ℂ) + (s : ℂ)) : Germ (𝓝 b) ℂ)
    apply Germ.coe_eq.mpr
    filter_upwards with _
    exact Complex.ofReal_add r s
  map_mul' r s := by
    apply Subtype.ext
    change ((fun _ : Space n => ((r * s : ℝ) : ℂ)) : Germ (𝓝 b) ℂ) =
      ((fun _ : Space n => (r : ℂ) * (s : ℂ)) : Germ (𝓝 b) ℂ)
    apply Germ.coe_eq.mpr
    filter_upwards with _
    exact Complex.ofReal_mul r s

/-- The Euler weight in one flag coordinate is multiplication by that
coordinate, read as a constant ordinary germ. -/
theorem exponentWeightArray_eq_eulerHom
    (A : Retest.CoefficientArray m (ComplexOrdinaryGerm b)) (i : Fin m) :
    exponentWeightArray i A =
      Retest.CoefficientArray.eulerHom
        ((complexOrdinaryConst b).toAddMonoidHom.comp
          (Retest.FlagExponent.coordinateHom i)) A := by
  apply Retest.CoefficientArray.ext
  funext ν
  rw [Retest.CoefficientArray.coeff_eulerHom]
  change ComplexOrdinaryGerm.ofFun (fun _ => (exponentCoordinates m ν i : ℂ))
      analyticAt_const * A.coeff ν = _
  rw [exponentCoordinates_eq_coordinateHom]
  rfl

/-- At exponent zero the differentiated series is the ordinary slot
derivative of the original coefficient. Nonnegative source support and
triangular owning support remove every logarithmic-rate contribution.
Source: 04-calculus.tex:387–400. -/
theorem differentiatedArraySeries_coeff_zero
    {C : PacketCore Tag F n b} (S : OwningDerivativeSymbols C)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool)
    (A : Retest.CoefficientArray m (ComplexOrdinaryGerm b))
    (hA : ∀ ν, ν < 0 → A.coeff ν = 0) :
    (differentiatedArraySeries S slot sign A).coeff 0 =
      coefficientSlotDerivative slot (A.coeff 0) := by
  rw [differentiatedArraySeries, HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_sum]
  have hprod : ∀ i : Fin m,
      ((exponentWeightArray i A).toHahnSeries *
        ((S i slot).atlas.tree.array sign).toHahnSeries).coeff 0 = 0 := by
    intro i
    let ρ := complexOrdinaryConst b
    let ell := ρ.toAddMonoidHom.comp (Retest.FlagExponent.coordinateHom i)
    have hweight : exponentWeightArray i A =
        Retest.CoefficientArray.eulerHom ell A :=
      exponentWeightArray_eq_eulerHom A i
    rw [← Retest.CoefficientArray.toHahnSeries_mul, hweight, mul_comm,
      Retest.CoefficientArray.toHahnSeries_mul]
    apply Function.notMem_support.mp
    intro hmem
    exact lt_irrefl (0 : Retest.FlagExponent m)
      (Retest.CoefficientArray.support_rate_euler_positive ρ i
        ((S i slot).atlas.tree.array sign) A
        (OwningDerivativeSymbol.logRateSupport (S i slot) sign)
        (fun g hg => le_of_not_gt fun hlt => hg (hA g hlt)) 0 hmem)
  simp only [hprod, Finset.sum_const_zero, add_zero]
  rfl

/-- An actual derivative packet inherits that exponent-zero identity from
its formal monomial rule. -/
theorem independentDerivative_zero_coefficient
    {C : PacketCore Tag F n b} (hC : C.tree.array.IsPositive)
    (S : OwningDerivativeSymbols C) (slot : ComplexDerivativeSlot (n + k))
    (I : IndependentDerivativePacket C S slot) (sign : Bool) :
    (I.core.tree.array sign).coeff 0 =
      coefficientSlotDerivative slot ((C.tree.array sign).coeff 0) := by
  have hseries := differentiatedArraySeries_coeff_zero S slot sign
    (C.tree.array sign) (fun ν hν => hC sign ν hν)
  have hformal := congrArg
    (fun s : HahnSeries (Retest.FlagExponent m) (ComplexOrdinaryGerm b) => s.coeff 0)
    (I.formal sign)
  exact hformal.trans hseries

/-- A real ordinary slot differentiates the embedded real germ. -/
theorem coefficientSlotDerivative_real_ordinary
    (f : Space n → ℝ) (hf : AnalyticAt ℝ f b) (i : Fin n) :
    coefficientSlotDerivative (Fin.castAdd k i, false) (realCoefficientGerm f hf) =
      realCoefficientGerm (ambientJet [i] f)
        (Hilbert16.EliminationCharts.analyticAt_ambientJet hf [i]) := by
  have hlt : (Fin.castAdd k i).val < n := by
    rw [Fin.val_castAdd]
    exact i.isLt
  have hidx : (⟨(Fin.castAdd k i, false).1.val, hlt⟩ : Fin n) = i := by
    apply Fin.ext
    simp [Fin.val_castAdd]
  unfold coefficientSlotDerivative
  rw [dite_eq_left hlt]
  have hone : ComplexOrdinaryGerm.ofFun (x := b)
      (fun _ : Space n => if (Fin.castAdd k i, false).2 = true then Complex.I else (1 : ℂ))
      (analyticAt_const (x := b)) = (1 : ComplexOrdinaryGerm b) := by
    apply Subtype.ext
    change ((fun _ : Space n =>
      if (Fin.castAdd k i, false).2 = true then Complex.I else (1 : ℂ)) : Germ (𝓝 b) ℂ) =
      ((fun _ : Space n => (1 : ℂ)) : Germ (𝓝 b) ℂ)
    rfl
  rw [hone, one_mul, hidx]
  -- `realCoefficientGerm` stores analyticity of `ofRealCLM ∘ f`. Rewriting the
  -- directional-derivative lemma against the coerced function is ill-typed at
  -- the matcher's transparency, so pass the composition itself.
  have hφ : AnalyticAt ℝ (⇑(Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ f) b :=
    ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).analyticAt _).comp hf
  have hgerm : realCoefficientGerm f hf =
      ComplexOrdinaryGerm.ofFun (⇑(Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ f) hφ := by
    apply Subtype.ext
    have hleft : (realCoefficientGerm f hf).val =
        ((fun t => (f t : ℂ)) : Germ (𝓝 b) ℂ) := rfl
    have hright :
        (ComplexOrdinaryGerm.ofFun (⇑(Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ f) hφ).val =
          ((⇑(Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ f : Space n → ℂ) : Germ (𝓝 b) ℂ) := rfl
    rw [hleft, hright]
    apply Germ.coe_eq.mpr
    filter_upwards with t
    exact (Complex.ofRealCLM_apply (f t)).symm
  rw [hgerm]
  apply Subtype.ext
  rw [ComplexOrdinaryGerm.directionalDerivative_ofFun]
  have hjetval : (realCoefficientGerm (ambientJet [i] f)
      (Hilbert16.EliminationCharts.analyticAt_ambientJet hf [i])).val =
      ((fun t => (ambientJet [i] f t : ℂ)) : Germ (𝓝 b) ℂ) := rfl
  rw [hjetval]
  apply Germ.coe_eq.mpr
  filter_upwards [hf.eventually_analyticAt] with z hz
  rw [fderiv_comp z
      (ContinuousLinearMap.differentiableAt (Complex.ofRealCLM : ℝ →L[ℝ] ℂ))
      hz.differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  have hambient : ambientJet [i] f z = fderiv ℝ f z (Pi.single i 1) := by
    simp [ambientJet]
  rw [hambient]
  exact Complex.ofRealCLM_apply _

/-- The derivative packet's exponent-zero coefficient is the germ of the
prescribed ordinary jet of the original limit. Positivity is the frozen
packet hypothesis; it keeps the source support nonnegative.
Source: 04-calculus.tex:387–400; 05-elimination.tex:710–724. -/
theorem differentiated_limit_zero_coefficient
    (P : RealPacketField Tag F n b) (limit : OrdinaryPacketLimit P)
    (positive : P.Positive) (S : OwningDerivativeSymbols P.core) (i : Fin n)
    (I : IndependentDerivativePacket P.core S (Fin.castAdd k i, false))
    (sign : Bool) :
    (I.core.tree.array sign).coeff 0 =
      realCoefficientGerm (ambientJet [i] limit.value)
        (Hilbert16.EliminationCharts.analyticAt_ambientJet limit.analytic_at [i]) := by
  rw [independentDerivative_zero_coefficient positive S _ I sign,
    limit.zero_coefficient sign]
  exact coefficientSlotDerivative_real_ordinary limit.value limit.analytic_at i

#print axioms complexOrdinaryConst
#print axioms exponentWeightArray_eq_eulerHom
#print axioms differentiatedArraySeries_coeff_zero
#print axioms independentDerivative_zero_coefficient
#print axioms coefficientSlotDerivative_real_ordinary
#print axioms differentiated_limit_zero_coefficient

end Hilbert16.OrdinaryProducers
