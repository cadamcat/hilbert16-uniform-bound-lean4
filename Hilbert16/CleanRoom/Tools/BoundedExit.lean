import Mathlib.Algebra.Polynomial.FieldDivision
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.BoundedCoefficients
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Unit
import Hilbert16.Retest.FormalArray
/-! # The smaller-order exit of the bounded transverse calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Polynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The Taylor polynomial is read in the actual ordinary leading
coefficient of the transported slot. Its directional derivatives
are taken in the new independent transverse coordinate. -/
structure BoundedTaylorReading (E : Endpoint source) (i : Fin (E.d+1)) (p : ℕ) where
  nonzero : ¬ (E.slots i).core.tree.array.IsZero
  value : Space E.n → ℝ
  analytic : AnalyticAt ℝ value E.b
  coefficient : ∀ sign, ((E.slots i).core.tree.array sign).coeff (E.firstExponent i nonzero) =
    realCoefficientGerm value analytic
  direction : Fin E.n
  top : ℝ
  top_nonzero : top ≠ 0
  gamma : ℕ → ℝ
  survives : ∃ q < p-1, gamma q ≠ 0
  argument : ℝ
  derivatives : ∀ q < p, iteratedFDeriv ℝ q value E.b (fun _ => Pi.single direction 1) =
    ((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ gamma)).eval argument

/-- A nonzero leading value gives the unit exit. Otherwise the
multiplicity of the one-dimensional Taylor polynomial bounds the
least nonzero homogeneous Taylor order in the full ordinary space. -/
theorem BoundedTaylorReading.exit {E : Endpoint source} {i : Fin (E.d+1)} {p : ℕ}
    (R : BoundedTaylorReading E i p) (hp : 1 < p)
    (calculus : Packages.FormulaPacketClosure source) :
    E.UnitAt i ∨ ∃ q : ℕ, 0 < q ∧ q < p ∧ leadingOrder E i q := by
  classical
  by_cases zero : R.value E.b = 0
  · right
    let poly := VisibleCenter.polynomial p R.top R.top⁻¹ R.gamma
    have nonzero : poly ≠ 0 := by
      intro impossible
      have coeff := congrArg (fun q : ℝ[X] => q.coeff p) impossible
      change (VisibleCenter.polynomial p R.top R.top⁻¹ R.gamma).coeff p = 0 at coeff
      rw [VisibleCenter.coefficient,if_neg (by omega),if_pos rfl,zero_add] at coeff
      exact (div_ne_zero (mul_ne_zero R.top_nonzero (pow_ne_zero _ (inv_ne_zero R.top_nonzero)))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) coeff
    let q := poly.rootMultiplicity R.argument
    have small : q < p := VisibleCenter.smaller_order p hp R.top R.top_nonzero R.gamma R.survives R.argument
    have deriv : ((Polynomial.derivative^[q]) poly).eval R.argument ≠ 0 := by
      rw [eval_iterate_derivative_rootMultiplicity,nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (eval_divByMonic_pow_rootMultiplicity_ne_zero _ nonzero)
    let good (r : ℕ) := ∃ v : Space E.n, iteratedFDeriv ℝ r R.value E.b (fun _ => v) ≠ 0
    have paid : good q := ⟨Pi.single R.direction 1, (R.derivatives q small).symm ▸ deriv⟩
    have existsGood : ∃ r, good r := ⟨q,paid⟩
    have positive : 0 < Nat.find existsGood := by
      by_contra no
      obtain ⟨v,hv⟩ := Nat.find_spec existsGood
      rw [show Nat.find existsGood = 0 by omega,iteratedFDeriv_zero_apply] at hv
      exact hv zero
    refine ⟨Nat.find existsGood,positive,(Nat.find_le paid).trans_lt small,
      R.nonzero,R.value,R.analytic,R.coefficient,?_,Nat.find_spec existsGood⟩
    intro q less v
    by_contra ne
    exact Nat.find_min existsGood less ⟨v,ne⟩
  · left
    apply E.unit_of_first i calculus R.nonzero
    intro sign
    rw [R.coefficient sign]
    change (R.value E.b : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr zero

#print axioms BoundedTaylorReading.exit

end Hilbert16.CleanRoom.InductionCases
