import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Tools.RetestFormalCorrectionPolynomial
import Hilbert16.IndependentDerivatives.SourceControls.AlgebraSourceTransport
import Hilbert16.IndependentDerivatives.SourceControls.ArithmeticBackstep
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesCoefficientCast
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesCoefficientConstant
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesCoefficientProduct
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesCoefficientSum
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Finite polynomials of jointly controlled operational coefficients -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols
open Set Classical Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives Hilbert16.Retest
open private constTailTree constTailPath constTailGerm constTailCoord from Hilbert16.OwningSymbols.Pending.TailConst

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}

/-- A coefficient tail with the selected source factors and backward
interval controls required for every finite polynomial operation. -/
structure ControlledCoefficientTail (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) where
  coef : CoefTail C D p 0
  controls : CoefTailSourceControls coef

namespace ControlledCoefficientTail

def constant (c : ℂ) : ControlledCoefficientTail C D p :=
  ⟨CoefTail.const C D p 0 c,coefTailConst_source_controls C D p 0 c⟩

def add (x y : ControlledCoefficientTail C D p) : ControlledCoefficientTail C D p := by
  refine ⟨x.coef.add y.coef,?_⟩
  obtain ⟨θx,hx,facx,sx⟩ := x.controls
  obtain ⟨θy,hy,facy,sy⟩ := y.controls
  exact ⟨fun R => min (θx (summandRequest x.coef.tail.atlas y.coef.tail.atlas R))
      (θy (summandRequest x.coef.tail.atlas y.coef.tail.atlas R)),
    fun R => lt_min (hx _) (hy _),coefTailAdd_factorTransport x.coef y.coef θx θy facx facy,
    sumTail_backstep _ _ sx sy⟩

def mul (x y : ControlledCoefficientTail C D p) : ControlledCoefficientTail C D p := by
  let z := x.coef.mul y.coef (zero_nonneg_prefix _) (zero_nonneg_prefix _)
    (coefficientProductControl x.controls y.controls)
  let eq : (0 : Space p.val) + 0 = 0 := add_zero 0
  exact ⟨z.cast eq,coefTailCast_source_controls eq z
    (coefTailProduct_source_controls x.coef y.coef (zero_nonneg_prefix _) (zero_nonneg_prefix _) x.controls y.controls)⟩

theorem mul_fn (x y : ControlledCoefficientTail C D p) :
    (x.mul y).coef.fn = fun sign => liftedMul (x.coef.fn sign) (y.coef.fn sign) :=
  CoefTail.cast_fn _ _

theorem mul_array (x y : ControlledCoefficientTail C D p) :
    (x.mul y).coef.tail.atlas.tree.array = x.coef.tail.atlas.tree.array * y.coef.tail.atlas.tree.array := by
  unfold mul
  rw [CoefTail.cast_array,CoefTail.mul_array]

theorem constant_series (c : ℂ) (sign : Bool) :
    ((constant (C := C) (D := D) (p := p) c).coef.tail.atlas.tree.array sign).toHahnSeries =
      tailScalarSeriesHom m b c := by
  change HahnSeries.single (exponentOfCoordinates m (constTailPath p (0 : Space p.val)))
    (constTailGerm c) = HahnSeries.single 0 (tailScalarGerm b c)
  have path : constTailPath p (0 : Space p.val) = 0 := by
    funext l
    simp [constTailPath,constTailCoord]
  rw [path,exponentOfCoordinates_zero]
  rfl

end ControlledCoefficientTail

/-- Finite polynomial expressions in jointly controlled coefficient atoms. -/
inductive OperationalPolyRecipe (σ : Type)
  | constant (c : ℂ)
  | atom (a : σ)
  | add (x y : OperationalPolyRecipe σ)
  | mul (x y : OperationalPolyRecipe σ)

namespace OperationalPolyRecipe

variable {σ : Type}

def polynomial : OperationalPolyRecipe σ → MvPolynomial σ ℂ
  | .constant c => MvPolynomial.C c
  | .atom a => MvPolynomial.X a
  | .add x y => x.polynomial + y.polynomial
  | .mul x y => x.polynomial * y.polynomial

def atoms : OperationalPolyRecipe σ → List σ
  | .constant _ => []
  | .atom a => [a]
  | .add x y => x.atoms ++ y.atoms
  | .mul x y => x.atoms ++ y.atoms

def evaluate (a : σ → ControlledCoefficientTail C D p) : OperationalPolyRecipe σ → ControlledCoefficientTail C D p
  | .constant c => ControlledCoefficientTail.constant c
  | .atom v => a v
  | .add x y => (evaluate a x).add (evaluate a y)
  | .mul x y => (evaluate a x).mul (evaluate a y)

/-- Every polynomial operation has its full coefficient array on the
same underlying selected source. -/
theorem evaluate_series (a : σ → ControlledCoefficientTail C D p)
    (r : OperationalPolyRecipe σ) (sign : Bool) :
    (((evaluate a r).coef.tail.atlas.tree.array sign).toHahnSeries) =
      MvPolynomial.eval₂Hom (tailScalarSeriesHom m b)
        (fun v => ((a v).coef.tail.atlas.tree.array sign).toHahnSeries) r.polynomial := by
  induction r with
  | constant c =>
    rw [evaluate,ControlledCoefficientTail.constant_series,polynomial,MvPolynomial.eval₂Hom_C]
  | atom v => simp [evaluate,polynomial]
  | add x y hx hy =>
    change (((x.evaluate a).coef.add (y.evaluate a).coef).tail.atlas.tree.array sign).toHahnSeries = _
    rw [CoefTail.add_array]
    change (((x.evaluate a).coef.tail.atlas.tree.array sign) +
      ((y.evaluate a).coef.tail.atlas.tree.array sign)).toHahnSeries = _
    rw [CoefficientArray.toHahnSeries_add,hx,hy,polynomial,map_add]
  | mul x y hx hy =>
    rw [evaluate,ControlledCoefficientTail.mul_array]
    change (((x.evaluate a).coef.tail.atlas.tree.array sign) *
      ((y.evaluate a).coef.tail.atlas.tree.array sign)).toHahnSeries = _
    rw [CoefficientArray.toHahnSeries_mul,hx,hy,polynomial,map_mul]

/-- Every finite polynomial has an expression in the operational
coefficient grammar. -/
theorem exists_polynomial_recipe (f : MvPolynomial σ ℂ) : ∃ r : OperationalPolyRecipe σ, r.polynomial = f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨.constant c,rfl⟩
  | add x y hx hy =>
    obtain ⟨r,hr⟩ := hx
    obtain ⟨s,hs⟩ := hy
    exact ⟨.add r s,by simp [polynomial,hr,hs]⟩
  | mul_X f a h =>
    obtain ⟨r,hr⟩ := h
    exact ⟨.mul r (.atom a),by simp [polynomial,hr]⟩

end OperationalPolyRecipe

#print axioms OperationalPolyRecipe.evaluate_series
#print axioms OperationalPolyRecipe.exists_polynomial_recipe

end Hilbert16.OwningSymbols
