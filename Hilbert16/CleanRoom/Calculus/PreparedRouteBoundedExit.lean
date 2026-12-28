import Mathlib.Algebra.Polynomial.FieldDivision
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteExactRank
import Hilbert16.CleanRoom.Calculus.PreparedRouteFirstTerm
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteZeroBase
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.VisibleExit
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The smaller order on a prepared calibrated chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Polynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

/-- At the selected calibrated chart the leading normalization and its
ordinary derivatives read the bounded Taylor polynomial.
Source: `05-elimination.tex:750–802`. -/
structure PreparedBoundedTaylorReading (E : PreparedEndpoint later source) (p : ℕ) where
  nonzero : ¬ (E.slots 0).core.tree.array.IsZero
  read : (PreparedState.initial (A := E.anchors) E.chain.ready.1).Reading
    (value E.slots (.mul (.base 0) (.monomial
      (-exponentCoordinates E.m (first_paired_exponent _ nonzero).choose))))
  limit : OrdinaryPacketLimit (read.next.fields read.slot)
  coefficient : ∀ side, ((E.slots 0).core.tree.array side).coeff (first_paired_exponent _ nonzero).choose =
    realCoefficientGerm limit.value limit.analytic_at
  direction : Fin E.n
  top : ℝ
  top_nonzero : top ≠ 0
  gamma : ℕ → ℝ
  survives : ∃ q < p - 1, gamma q ≠ 0
  argument : ℝ
  derivatives : ∀ q < p, iteratedFDeriv ℝ q limit.value E.b (fun _ => Pi.single direction 1) =
    ((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ gamma)).eval argument

/-- At the original exact hits, the calibrated Taylor polynomial
supplies a strictly smaller first order on the selected prepared chart.
Source: `05-elimination.tex:766–816`. -/
theorem PreparedBoundedTaylorReading.smaller_order {E : PreparedEndpoint later source} {p : ℕ}
    (R : PreparedBoundedTaylorReading E p) (high : 1 < p) (hit : E.chain.Through)
    (rootZero : ∀ a, P.value (A.point a) = 0) : ∃ q < p, PreparedLeadingOrder E q := by
  let poly := VisibleCenter.polynomial p R.top R.top⁻¹ R.gamma
  have nonzero : poly ≠ 0 := by
    intro impossible
    have coeff := congrArg (fun q : ℝ[X] => q.coeff p) impossible
    change (VisibleCenter.polynomial p R.top R.top⁻¹ R.gamma).coeff p = 0 at coeff
    rw [VisibleCenter.coefficient, if_neg (by omega), if_pos rfl, zero_add] at coeff
    exact (div_ne_zero (mul_ne_zero R.top_nonzero (pow_ne_zero _ (inv_ne_zero R.top_nonzero)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) coeff
  let q := poly.rootMultiplicity R.argument
  have small : q < p := VisibleCenter.smaller_order p high R.top R.top_nonzero R.gamma R.survives R.argument
  have deriv : ((Polynomial.derivative^[q]) poly).eval R.argument ≠ 0 := by
    rw [eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (eval_divByMonic_pow_rootMultiplicity_ne_zero _ nonzero)
  have old := E.chain.zero_on_anchors hit rootZero
  have center : R.limit.value E.b = 0 := R.read.limit_center_zero R.limit (fun a => by
    simp [value, PacketFormula.eval, old a])
  obtain ⟨side, hside⟩ := (first_paired_exponent (E.slots 0).core R.nonzero).choose_spec.1
  have germ : realCoefficientGerm R.limit.value R.limit.analytic_at ≠ 0 :=
    fun h => hside ((R.coefficient side).trans h)
  obtain ⟨j, v, _, lower, top⟩ := first_direction R.limit.analytic_at germ center
  have le : j + 1 ≤ q := by
    by_contra! less
    exact deriv ((R.derivatives q small).symm.trans (lower q (Nat.le_of_lt_succ less) _))
  exact ⟨j + 1, le.trans_lt small, R.nonzero, R.limit.value, R.limit.analytic_at,
    Nat.succ_pos _, R.coefficient, fun e he => lower e (Nat.le_of_lt_succ he), v, top⟩

#print axioms PreparedBoundedTaylorReading.smaller_order

end Hilbert16.CleanRoom.Route
