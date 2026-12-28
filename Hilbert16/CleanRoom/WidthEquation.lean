import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ScalarReadback
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.Square
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The limiting germ of the width equation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace PacketFormula

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  (Y : Fin (d + 1) → RealPacketField Tag F n b) (A : PacketRegimeWitness (Y 0).core)

/-- Both arrays vanish at every exponent up to and including zero. -/
def StrictArray (R : RealPacketField Tag F n b) : Prop :=
  ∀ sign μ, μ ≤ 0 → (R.core.tree.array sign).coeff μ = 0

theorem StrictArray.positive {R : RealPacketField Tag F n b} (h : StrictArray R) : R.Positive :=
  fun sign μ lt => h sign μ lt.le

/-- A product that calculates has calculating factors. -/
def MulCalculatesSeparately {f g : PacketFormula (d + 1) n m k} {R : RealPacketField Tag F n b}
    (_ : interpret Y A (.mul f g) = some R) :
    Prop :=
  (interpret Y A f).isSome ∧ (interpret Y A g).isSome

/-- The arrays of a calculated product are the products of the arrays
of its factors. -/
def MulReadsSeparateArrays {f g : PacketFormula (d + 1) n m k} {R X Z : RealPacketField Tag F n b}
    (_ : interpret Y A (.mul f g) = some R) (_ : interpret Y A f = some X)
    (_ : interpret Y A g = some Z) (sign : Bool) : Prop :=
  (R.core.tree.array sign).toHahnSeries =
      (X.core.tree.array sign).toHahnSeries * (Z.core.tree.array sign).toHahnSeries

/-- A sum that calculates has calculating summands. -/
def AddCalculatesSeparately {f g : PacketFormula (d + 1) n m k} {R : RealPacketField Tag F n b}
    (_ : interpret Y A (.add f g) = some R) :
    Prop :=
  (interpret Y A f).isSome ∧ (interpret Y A g).isSome

/-- The arrays of a calculated sum are the sums of the arrays of its
summands. -/
def AddReadsSeparateArrays {f g : PacketFormula (d + 1) n m k} {R X Z : RealPacketField Tag F n b}
    (_ : interpret Y A (.add f g) = some R) (_ : interpret Y A f = some X)
    (_ : interpret Y A g = some Z) (sign : Bool) : Prop :=
  (R.core.tree.array sign).toHahnSeries =
      (X.core.tree.array sign).toHahnSeries + (Z.core.tree.array sign).toHahnSeries

variable {Y A}

theorem positive_of_mul {R X Z : RealPacketField Tag F n b}
    (formal : ∀ sign, (R.core.tree.array sign).toHahnSeries =
      (X.core.tree.array sign).toHahnSeries * (Z.core.tree.array sign).toHahnSeries)
    (hX : X.Positive) (hZ : Z.Positive) : R.Positive := by
  intro sign μ lt
  change (R.core.tree.array sign).toHahnSeries.coeff μ = 0
  rw [formal]
  refine (complementary_orders _ _ 0 (fun ν h => hX sign ν h) ?_).1 μ lt
  rw [neg_zero]
  exact fun ν h => hZ sign ν h

theorem strict_of_mul_left {R X Z : RealPacketField Tag F n b}
    (formal : ∀ sign, (R.core.tree.array sign).toHahnSeries =
      (X.core.tree.array sign).toHahnSeries * (Z.core.tree.array sign).toHahnSeries)
    (hX : StrictArray X) (hZ : Z.Positive) : StrictArray R := by
  intro sign μ le
  change (R.core.tree.array sign).toHahnSeries.coeff μ = 0
  rw [formal]
  have both := complementary_orders (X.core.tree.array sign).toHahnSeries
    (Z.core.tree.array sign).toHahnSeries 0 (fun ν h => hX sign ν h.le)
    (by rw [neg_zero]; exact fun ν h => hZ sign ν h)
  rcases le.eq_or_lt with rfl | lt
  · rw [both.2]
    exact (congrArg (· * _) (hX sign 0 le_rfl)).trans (zero_mul _)
  · exact both.1 μ lt

theorem strict_of_mul_right {R X Z : RealPacketField Tag F n b}
    (formal : ∀ sign, (R.core.tree.array sign).toHahnSeries =
      (X.core.tree.array sign).toHahnSeries * (Z.core.tree.array sign).toHahnSeries)
    (hX : X.Positive) (hZ : StrictArray Z) : StrictArray R := by
  intro sign μ le
  change (R.core.tree.array sign).toHahnSeries.coeff μ = 0
  rw [formal]
  have both := complementary_orders (X.core.tree.array sign).toHahnSeries
    (Z.core.tree.array sign).toHahnSeries 0 (fun ν h => hX sign ν h)
    (by rw [neg_zero]; exact fun ν h => hZ sign ν h.le)
  rcases le.eq_or_lt with rfl | lt
  · rw [both.2, neg_zero]
    exact (congrArg (_ * ·) (hZ sign 0 le_rfl)).trans (mul_zero _)
  · exact both.1 μ lt

variable (Y A)

theorem positive_const (c : ℝ) {R : RealPacketField Tag F n b}
    (h : interpret Y A (.const c) = some R) : R.Positive := by
  obtain ⟨out, computed, rfl⟩ := Option.map_eq_some_iff.mp h
  exact positive_const_on Y c computed

theorem ordinary_coefficients (j : Fin n) {R : RealPacketField Tag F n b}
    (h : interpret Y A (.ordinary j) = some R) :
    (∀ sign, (R.core.tree.array sign).coeff 0 = realCoefficientGerm (fun t : Space n => t j)
      ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt b)) ∧
    ∀ sign ν, ν ≠ 0 → (R.core.tree.array sign).coeff ν = 0 := by
  obtain ⟨out, computed, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ordinary_coefficients_on Y j computed

theorem positive_ordinary (j : Fin n) {R : RealPacketField Tag F n b}
    (h : interpret Y A (.ordinary j) = some R) : R.Positive :=
  fun sign ν lt => (ordinary_coefficients Y A j h).2 sign ν lt.ne

/-- The state-dependent hypothesis supplies positivity each time the operand is read. -/
theorem positive_pow_on {f : PacketFormula (d + 1) n m k}
    (positive : ∀ (past : (CurrentState.initial Y A).Change) {out : past.next.Execution},
      interpretOn Y f past.next = some out → (out.result past.next).Positive) :
    ∀ (power : ℕ) (past : (CurrentState.initial Y A).Change) {out : past.next.Execution},
      interpretOn Y (f.pow power) past.next = some out → (out.result past.next).Positive
  | 0, _, _, h => positive_const_on Y 1 h
  | power + 1, past, _, h => by
    obtain ⟨left, right, hLeft, hRight, formal⟩ := mul_read Y h
    exact positive_of_mul formal (positive_pow_on positive power past hLeft)
      (positive (CurrentState.Change.thenChange _ past left.change) hRight)

/-- The last factor of a positive power retains strictness in both signed arrays. -/
theorem strict_pow_on {f : PacketFormula (d + 1) n m k}
    (strict : ∀ (past : (CurrentState.initial Y A).Change) {out : past.next.Execution},
      interpretOn Y f past.next = some out → StrictArray (out.result past.next))
    (power : ℕ) (past : (CurrentState.initial Y A).Change) {out : past.next.Execution}
    (h : interpretOn Y (f.pow (power + 1)) past.next = some out) : StrictArray (out.result past.next) := by
  obtain ⟨left, right, hLeft, hRight, formal⟩ := mul_read Y h
  exact strict_of_mul_right formal (positive_pow_on Y A (fun p {_} h => (strict p h).positive) power past hLeft)
    (strict (CurrentState.Change.thenChange _ past left.change) hRight)

/-- The positivity claim from a separate evaluation of the factor. -/
def PositivePow {f : PacketFormula (d + 1) n m k} {X : RealPacketField Tag F n b}
    (_ : interpret Y A f = some X) (_ : X.Positive) : Prop :=
  ∀ (j : ℕ) {R : RealPacketField Tag F n b}, interpret Y A (f.pow j) = some R → R.Positive

/-- The strictness claim from a separate evaluation of the factor. -/
def StrictPow {f : PacketFormula (d + 1) n m k} {X : RealPacketField Tag F n b}
    (_ : interpret Y A f = some X) (_ : StrictArray X) : Prop :=
  ∀ (j : ℕ) {R : RealPacketField Tag F n b}, interpret Y A (f.pow (j + 1)) = some R → StrictArray R

end PacketFormula

namespace Replacement

open PacketFormula

variable {Tag : Type} {m k d n : ℕ} {F : FlagSignature m k} {c : Space (n + 2)}
  (Y : Fin (d + 1) → RealPacketField Tag F (n + 2) c) (A : PacketRegimeWitness (Y 0).core)

/-- When the stored width vanishes to positive order, the width
equation has the transverse coordinate as its limiting germ.
Source: `05-elimination.tex:256–262,345–352,917–926`. -/
theorem widthEquation_coefficient (power : ℕ) (hp : 0 < power)
    (strict : StrictArray (Y (Fin.last d))) {R : RealPacketField Tag F (n + 2) c}
    (h : interpret Y A (widthEquation d n m k power) = some R) (sign : Bool) :
    (R.core.tree.array sign).coeff 0 =
      realCoefficientGerm (fun t : Space (n + 2) => t (Fin.last (n + 1)))
        ((ContinuousLinearMap.proj (Fin.last (n + 1)) : Space (n + 2) →L[ℝ] ℝ).analyticAt c) := by
  obtain ⟨out, computed, rfl⟩ := Option.map_eq_some_iff.mp h
  let S := CurrentState.initial Y A
  obtain ⟨X, Z, hX, hZ, formal⟩ := add_read Y computed
  obtain ⟨C, P, hC, hP, formalZ⟩ := mul_read Y hZ
  obtain ⟨W, U, hW, hU, formalP⟩ := mul_read Y hP
  obtain ⟨q, rfl⟩ : ∃ q, power = q + 1 := ⟨power - 1, by omega⟩
  have base (past : S.Change) {out : past.next.Execution}
      (hBase : interpretOn Y (.base (Fin.last d)) past.next = some out) : StrictArray (out.result past.next) := by
    intro side j hj
    rw [base_tree_on Y past _ hBase]
    exact strict side j hj
  let past := CurrentState.Change.thenChange S X.change C.change
  have strictW := strict_pow_on Y A base q past hW
  have strictP := strict_of_mul_left formalP strictW (fun side μ lt =>
    (ordinary_coefficients_on Y (fresh n) hU).2 side μ lt.ne)
  have strictZ := strict_of_mul_right formalZ (positive_const_on Y (-1) hC) strictP
  have added := formal sign
  change ((out.result S).core.tree.array sign).toHahnSeries =
    ((X.result S).core.tree.array sign).toHahnSeries +
      ((Z.result X.change.next).core.tree.array sign).toHahnSeries at added
  change ((out.result S).core.tree.array sign).toHahnSeries.coeff 0 = _
  rw [added, HahnSeries.coeff_add]
  change ((X.result S).core.tree.array sign).coeff 0 + ((Z.result X.change.next).core.tree.array sign).coeff 0 = _
  rw [strictZ sign 0 le_rfl, add_zero]
  exact (ordinary_coefficients_on Y _ hX).1 sign

end Replacement

namespace Stage

variable {Tag : Type} {m k d n : ℕ} {F : FlagSignature m k} {b : Space (n + 1)}
  (Y : Fin (d + 1) → RealPacketField Tag F (n + 1 + 1) (Fin.append b (0 : Space 1)))

/-- A slot whose limiting germ is the last ordinary coordinate is a
regular equation for it at the base value zero.
Source: `04-calculus.tex:197–220,675–687`, `05-elimination.tex:256–262`. -/
theorem regular_of_last (i : Fin (d + 1))
    (coefficient : ∀ sign, ((Y i).core.tree.array sign).coeff 0 =
      realCoefficientGerm (fun t : Space (n + 1 + 1) => t (Fin.last (n + 1)))
        ((ContinuousLinearMap.proj (Fin.last (n + 1)) :
          Space (n + 1 + 1) →L[ℝ] ℝ).analyticAt (Fin.append b (0 : Space 1)))) :
    Regular Y (fun _ : Fin 1 => i) := by
  let L : Space (n + 1 + 1) → Space 1 := fun y _ => y (Fin.last (n + 1))
  have analytic : AnalyticAt ℝ L (Fin.append b (0 : Space 1)) := by
    have : L = fun y => (ContinuousLinearMap.pi fun _ : Fin 1 =>
        (ContinuousLinearMap.proj (Fin.last (n + 1)) : Space (n + 1 + 1) →L[ℝ] ℝ)) y := rfl
    rw [this]
    exact ContinuousLinearMap.analyticAt _ _
  refine ⟨L, analytic, fun _ side => (coefficient side).symm, ?_, ?_⟩
  · funext j
    change Fin.append b (0 : Space 1) (Fin.natAdd (n + 1) (0 : Fin 1)) = 0
    rw [Fin.append_right]
    rfl
  · have eq : (fun x : Space 1 => L (Fin.append b x)) = id := by
      funext x j
      change Fin.append b x (Fin.natAdd (n + 1) (0 : Fin 1)) = x j
      rw [Fin.append_right, Subsingleton.elim j 0]
    rw [eq, fderiv_id]
    exact Function.bijective_id

end Stage

#print axioms PacketFormula.positive_of_mul
#print axioms PacketFormula.strict_of_mul_left
#print axioms PacketFormula.strict_of_mul_right
#print axioms PacketFormula.positive_const
#print axioms PacketFormula.ordinary_coefficients
#print axioms PacketFormula.positive_pow_on
#print axioms PacketFormula.strict_pow_on
#print axioms Replacement.widthEquation_coefficient
#print axioms Stage.regular_of_last

end Hilbert16.CleanRoom
