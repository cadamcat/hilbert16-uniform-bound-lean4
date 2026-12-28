import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Shift
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Formal arithmetic on the operands of an actual calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

open private operation_done from Hilbert16.CleanRoom.PacketFormula

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  (Y : Fin (d + 1) → RealPacketField Tag F n b)
  {S : CurrentState Tag F b d} {f g : PacketFormula (d + 1) n m k} {out : S.Execution}

/-- The selected left operand is computed first. The right operand starts on its room.
The two formal arrays survive the subsequent recuts. Source: `04-calculus.tex:223–264`. -/
def BinaryRead (Y : Fin (d + 1) → RealPacketField Tag F n b) (S : CurrentState Tag F b d)
    (f g : PacketFormula (d + 1) n m k) (p : PacketPolynomial 2)
    (R : RealPacketField Tag F n b) : Prop :=
  ∃ (left : S.Execution) (right : left.change.next.Execution),
    interpretOn Y f S = some left ∧ interpretOn Y g left.change.next = some right ∧
      ∀ sign, (R.core.tree.array sign).toHahnSeries =
        p.series (fun i => (![left.result S, right.result left.change.next] i).core.tree.array sign)

/-- The product's two arrays are read from its selected operands. -/
theorem mul_read (ok : interpretOn Y (.mul f g) S = some out) :
    BinaryRead Y S f g (.mul (.input 0) (.input 1)) (out.result S) := by
  rw [interpretOn] at ok
  obtain ⟨left, hLeft, rest⟩ := from_bind ok
  obtain ⟨right, hRight, finish⟩ := from_bind rest
  obtain ⟨last, hLast, eq⟩ := from_bind finish
  cases Option.some.inj eq
  obtain ⟨Q, done, rfl, _⟩ := operation_done hLast
  refine ⟨left, right, hLeft, hRight, fun sign => ?_⟩
  change (((right.change.next.append Q done).result right.change.next).core.tree.array sign).toHahnSeries = _
  rw [CurrentState.append_result]
  have formal := Calculation.binary.formal done.2.2.2.2 sign
  change (Q.tree.array sign).toHahnSeries =
    ((right.change.next.cores (right.change.keep left.slot)).tree.array sign).toHahnSeries *
      ((right.change.next.cores right.slot).tree.array sign).toHahnSeries at formal
  rw [CurrentState.Change.kept_tree left.change.next right.change left.slot] at formal
  exact formal

/-- The sum's two arrays are read from its selected operands. -/
theorem add_read (ok : interpretOn Y (.add f g) S = some out) :
    BinaryRead Y S f g (.add (.input 0) (.input 1)) (out.result S) := by
  rw [interpretOn] at ok
  obtain ⟨left, hLeft, rest⟩ := from_bind ok
  obtain ⟨right, hRight, finish⟩ := from_bind rest
  obtain ⟨last, hLast, eq⟩ := from_bind finish
  cases Option.some.inj eq
  obtain ⟨Q, done, rfl, _⟩ := operation_done hLast
  refine ⟨left, right, hLeft, hRight, fun sign => ?_⟩
  change (((right.change.next.append Q done).result right.change.next).core.tree.array sign).toHahnSeries = _
  rw [CurrentState.append_result]
  have formal := Calculation.binary.formal done.2.2.2.2 sign
  change (Q.tree.array sign).toHahnSeries =
    ((right.change.next.cores (right.change.keep left.slot)).tree.array sign).toHahnSeries +
      ((right.change.next.cores right.slot).tree.array sign).toHahnSeries at formal
  rw [CurrentState.Change.kept_tree left.change.next right.change left.slot] at formal
  exact formal

/-- The constant is positive on every starting state. -/
theorem positive_const_on (r : ℝ) (ok : interpretOn Y (.const r) S = some out) :
    (out.result S).Positive := by
  rw [interpretOn] at ok
  obtain ⟨Q, done, rfl, _⟩ := operation_done ok
  rw [CurrentState.append_result]
  refine done.2.2.2.1 ⟨1, |r| + 1, one_pos, by positivity, Eventually.of_forall fun _ _ _ => ?_⟩
  change |r| ≤ |r| + 1
  linarith

/-- The constant coefficient of a calculated constant on the current room. -/
theorem const_coefficient_on (r : ℝ) (ok : interpretOn Y (.const r) S = some out) (sign : Bool) :
    ((out.result S).core.tree.array sign).coeff 0 =
      realCoefficientGerm (fun _ : Space n => r) analyticAt_const := by
  rw [interpretOn] at ok
  obtain ⟨Q, done, rfl, _⟩ := operation_done ok
  rw [CurrentState.append_result]
  have formal := done.2.2.2.2.2.2.2.1 sign
  change (Q.tree.array sign).toHahnSeries.coeff 0 = _
  rw [formal, Blueprint.PacketPolynomial.series, HahnSeries.coeff_single_same]
  rfl

/-- The coordinate reads the same ordinary germ on every starting state. -/
theorem ordinary_coefficients_on (j : Fin n) (ok : interpretOn Y (.ordinary j) S = some out) :
    (∀ sign, ((out.result S).core.tree.array sign).coeff 0 = realCoefficientGerm (fun t : Space n => t j)
      ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt b)) ∧
    ∀ sign ν, ν ≠ 0 → ((out.result S).core.tree.array sign).coeff ν = 0 := by
  rw [interpretOn] at ok
  obtain ⟨Q, done, rfl, _⟩ := operation_done ok
  rw [CurrentState.append_result]
  exact ⟨done.2.2.2.2.2.1, done.2.2.2.2.2.2⟩

variable {B : PacketRegimeWitness (Y 0).core}

/-- A stored operand keeps its tree after any further room cuts. -/
theorem base_tree_on (past : (CurrentState.initial Y B).Change) (i : Fin (d + 1))
    {out : past.next.Execution} (ok : interpretOn Y (.base i) past.next = some out) :
    (out.result past.next).core.tree = (Y i).core.tree := by
  change some (past.next.lookup i) = some out at ok
  cases Option.some.inj ok
  change (past.next.cores (past.next.original i)).tree = (Y i).core.tree
  rw [show past.next.original i = past.keep i from congrFun past.original i]
  exact CurrentState.Change.kept_tree _ past i

/-- The selected result restricts the context of the state that calculated it. -/
theorem restriction_on (compat : Compatible (S.cores 0) S.cores)
    (ok : interpretOn Y f S = some out) : PacketRestriction (S.cores 0) (out.result S).core := by
  classical
  by_cases base : ∃ i, f = .base i
  · obtain ⟨i, rfl⟩ := base
    change some (S.lookup i) = some out at ok
    cases Option.some.inj ok
    exact compat (S.original i)
  · obtain ⟨before, _, Q, done, _, read, _⟩ :=
      interpretOn_completed Y f (fun i hi => base ⟨i, hi⟩) ok
    rw [read]
    exact Hilbert16.EliminationCharts.packetRestriction_comp before.context done.1

/-- Positivity from an ordinary bound uses the retained tail of the original regime. -/
theorem positive_of_bound_on
    (basePositive : ∀ i, f = .base i → (Y i).Positive) (past : (CurrentState.initial Y B).Change)
    {out : past.next.Execution} (ok : interpretOn Y f past.next = some out)
    (bounded : BoundedNear B.point b (value Y f)) : (out.result past.next).Positive := by
  classical
  by_cases base : ∃ i, f = .base i
  · obtain ⟨i, rfl⟩ := base
    change (out.result past.next).core.tree.array.IsPositive
    rw [base_tree_on Y past i ok]
    exact basePositive i rfl
  · obtain ⟨before, _, Q, done, _, read, _⟩ :=
      interpretOn_completed Y f (fun i hi => base ⟨i, hi⟩) ok
    rw [read]
    let tail := CurrentState.Change.thenChange _ past before
    obtain ⟨r, M, hr, hM, all⟩ := bounded
    have future : ∀ᶠ a in Filter.atTop, ∀ t ∈ Metric.ball b r,
        |value Y f (Fin.append t (fun j => B.point a (Fin.natAdd n j)))| ≤ M := all
    have strict : StrictMono (fun a : ℕ => a + tail.skipped) := fun _ _ hab => Nat.add_lt_add_right hab _
    apply done.2.2.2.1
    refine ⟨r, M, hr, hM, (strict.tendsto_atTop.eventually future).mono fun a ha t near => ?_⟩
    change |value Y f (Fin.append t (fun j => tail.next.regime.point a (Fin.natAdd n j)))| ≤ M
    rw [tail.points]
    exact ha t near

theorem positive_on (basePositive : ∀ i, (Y i).Positive) (past : (CurrentState.initial Y B).Change)
    {out : past.next.Execution} (ok : interpretOn Y f past.next = some out)
    (bounded : BoundedNear B.point b (value Y f)) : (out.result past.next).Positive :=
  positive_of_bound_on Y (fun i _ => basePositive i) past ok bounded

#print axioms mul_read
#print axioms add_read
#print axioms positive_const_on
#print axioms const_coefficient_on
#print axioms ordinary_coefficients_on
#print axioms base_tree_on
#print axioms positive_on

end Hilbert16.CleanRoom.PacketFormula
