import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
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
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Cancellation of opposite monomial orders on both determinations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

theorem Calculation.binary.formal {C X Y K : PacketCore Tag F n b}
    {p : PacketPolynomial 2} (h : Calculation.binary C X Y p K) (sign : Bool) :
    (K.tree.array sign).toHahnSeries = p.series (fun i => (![X,Y] i).tree.array sign) :=
  h.2.2.2.2.2.1 sign

theorem negate_order (γ : Space m) :
    exponentOfCoordinates m (-γ) = -exponentOfCoordinates m γ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change toLex (-(γ 0), exponentOfCoordinates m (-Fin.tail γ)) =
      toLex (-(γ 0), -exponentOfCoordinates m (Fin.tail γ))
    rw [ih]

/-- At complementary lower bounds only one pair contributes to
exponent zero. Source: `04-calculus.tex:245–264,280–285`. -/
theorem complementary_orders {R : Type} [CommRing R]
    (a b : HahnSeries (Retest.FlagExponent m) R) (ν : Retest.FlagExponent m)
    (left : ∀ μ, μ < ν → a.coeff μ = 0)
    (right : ∀ μ, μ < -ν → b.coeff μ = 0) :
    (∀ μ, μ < 0 → (a * b).coeff μ = 0) ∧ (a * b).coeff 0 = a.coeff ν * b.coeff (-ν) := by
  classical
  have bound (p : Retest.FlagExponent m × Retest.FlagExponent m)
      (hp : p.1 ∈ a.support) (hq : p.2 ∈ b.support) :
      ν ≤ p.1 ∧ -ν ≤ p.2 :=
    ⟨le_of_not_gt fun h => (HahnSeries.mem_support _ _).mp hp (left _ h),
      le_of_not_gt fun h => (HahnSeries.mem_support _ _).mp hq (right _ h)⟩
  constructor
  · intro μ hμ
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hu, hv, eq⟩ := Finset.mem_antidiagonal.mp hp
    have H := bound p hu hv
    have ge := add_le_add H.1 H.2
    rw [add_neg_cancel, eq] at ge
    exact (hμ.not_ge ge).elim
  · rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_single (ν, -ν)
    · intro p hp diff
      obtain ⟨hu,hv,eq⟩ := Finset.mem_antidiagonal.mp hp
      obtain ⟨h₁,h₂⟩ := bound p hu hv
      have e : p.1 = ν := by
        apply le_antisymm _ h₁
        have h := add_le_add_right h₂ p.1
        rw [eq, ← sub_eq_add_neg] at h
        exact sub_nonpos.mp h
      rw [e] at eq
      exact (diff (Prod.ext e (eq_neg_of_add_eq_zero_right eq))).elim
    · intro absent
      by_cases ha : a.coeff ν = 0
      · simp [ha]
      have hb : b.coeff (-ν) = 0 := by
        by_contra hb
        exact absent (Finset.mem_antidiagonal.mpr
          ⟨(HahnSeries.mem_support _ _).mpr ha, (HahnSeries.mem_support _ _).mpr hb, add_neg_cancel _⟩)
      simp [hb]

namespace PacketFormula

variable (Y : Fin (d + 1) → RealPacketField Tag F n b) (A : PacketRegimeWitness (Y 0).core)
  {R : RealPacketField Tag F n b}

open private operation_done from Hilbert16.CleanRoom.PacketFormula

private theorem order_of_monomial_on (γ : Space m) {S : CurrentState Tag F b d}
    {out : S.Execution} (h : interpretOn Y (.monomial γ) S = some out) (sign : Bool) :
    (∀ μ, μ < exponentOfCoordinates m γ → ((out.result S).core.tree.array sign).coeff μ = 0) ∧
    ((out.result S).core.tree.array sign).coeff (exponentOfCoordinates m γ) = 1 := by
  rw [interpretOn] at h
  obtain ⟨Q, done, rfl, _⟩ := operation_done h
  rw [CurrentState.append_result, Calculation.Done.field_core, done.2.2.2.2.2]
  constructor
  · intro μ hμ
    change (((taylorTree _ γ).array sign).toHahnSeries).coeff μ = 0
    rw [taylorTree_formal, HahnSeries.coeff_single_mul, one_mul]
    exact taylorUnit_positive _ _ sign _ (sub_neg.mpr hμ)
  · change (((taylorTree _ γ).array sign).toHahnSeries).coeff _ = 1
    rw [taylorTree_formal, HahnSeries.coeff_single_mul, one_mul, sub_self]
    exact taylorUnit_constant _ _ sign

theorem order_of_monomial (γ : Space m) (h : interpret Y A (.monomial γ) = some R)
    (sign : Bool) :
    (∀ μ, μ < exponentOfCoordinates m γ → (R.core.tree.array sign).coeff μ = 0) ∧
    (R.core.tree.array sign).coeff (exponentOfCoordinates m γ) = 1 := by
  obtain ⟨out, receipt, rfl⟩ := Option.map_eq_some_iff.mp h
  exact order_of_monomial_on Y γ receipt sign

/-- The output of the literal product has zero coefficient one even
when one of the inputs has negative order.
Source: `04-calculus.tex:233–241,245–264,315–354`. -/
theorem opposite (γ : Space m) (sign : Bool)
    (h : interpret Y A (.mul (.monomial γ) (.monomial (-γ))) = some R) :
    (R.core.tree.array sign).coeff 0 = 1 := by
  let S := CurrentState.initial Y A
  obtain ⟨out, receipt, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [interpretOn] at receipt
  obtain ⟨X, hX, next⟩ := from_bind receipt
  obtain ⟨Z, hZ, finish⟩ := from_bind next
  obtain ⟨Q, hQ, eq⟩ := from_bind finish
  cases Option.some.inj eq
  have left := order_of_monomial_on Y γ hX sign
  have right := order_of_monomial_on Y (-γ) hZ sign
  rw [negate_order] at right
  obtain ⟨K, done, rfl, _⟩ := operation_done hQ
  have formal := Calculation.binary.formal done.2.2.2.2 sign
  change (K.tree.array sign).toHahnSeries =
    ((Z.change.next.cores (Z.change.keep X.slot)).tree.array sign).toHahnSeries *
      ((Z.change.next.cores Z.slot).tree.array sign).toHahnSeries at formal
  rw [CurrentState.Change.kept_tree X.change.next Z.change X.slot] at formal
  change (K.tree.array sign).toHahnSeries =
    ((X.result S).core.tree.array sign).toHahnSeries * ((Z.result X.change.next).core.tree.array sign).toHahnSeries at formal
  change (((Z.change.next.append K done).result Z.change.next).core.tree.array sign).coeff 0 = 1
  rw [CurrentState.append_result]
  change (K.tree.array sign).toHahnSeries.coeff 0 = 1
  rw [formal, (complementary_orders _ _ _ left.1 right.1).2]
  exact (congrArg₂ (· * ·) left.2 right.2).trans (one_mul _)

#print axioms complementary_orders
#print axioms opposite

end PacketFormula
end Hilbert16.CleanRoom
