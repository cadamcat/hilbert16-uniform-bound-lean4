import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteOperations
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Shift
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Leading normalization on the prepared formula product -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.PacketFormula

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {A : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

namespace PreparedState

/-- The selected append gives its coefficient rule and retains the old
trees on the actual recuts. Source: `04-calculus.tex:223–241,245–285`. -/
theorem CanAppend.reading_with_rule {S : PreparedState LaterWords Y A}
    {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop} (can : S.CanAppend v spec) :
    ∃ read : S.Reading v, spec (read.next.fields read.slot).core ∧
      ∀ i, (read.next.fields (read.change.index i)).core.tree = (S.fields i).core.tree := by
  obtain ⟨Q, done, inside, recorded⟩ := can
  obtain ⟨next, keep, slot, _, restrictions, last⟩ := S.exists_append done inside recorded
  have current (j : Fin (next.count + 1)) : (next.fields 0).core.realDomain ⊆ (next.fields j).core.realDomain :=
    (next.ready.2.2.2 j).symm.subset
  have values : EqOn (next.fields slot).value v (next.fields 0).core.realDomain := by
    intro x hx
    have there := current slot hx
    rw [last] at there ⊢
    exact done.field_value there
  refine ⟨⟨next, ⟨keep, (current (keep 0)).trans (restrictions 0).domain_subset,
    fun i _ hx => (restrictions i).value _ (current (keep i) hx)⟩, slot, values⟩, ?_, ?_⟩
  · rw [last]
    exact done.2.2.2.2
  · exact fun i => (restrictions i).tree

end PreparedState

private theorem monomial_order {C K : PacketCore Tag F n b} (γ : Space m) (sign : Bool)
    (formed : Calculation.exponential C γ K) :
    (∀ μ, μ < exponentOfCoordinates m γ → (K.tree.array sign).coeff μ = 0) ∧
      (K.tree.array sign).coeff (exponentOfCoordinates m γ) = 1 := by
  rw [formed.2]
  constructor
  · intro μ hμ
    change (((taylorTree _ γ).array sign).toHahnSeries).coeff μ = 0
    rw [taylorTree_formal, HahnSeries.coeff_single_mul, one_mul]
    exact taylorUnit_positive _ _ sign _ (sub_neg.mpr hμ)
  · change (((taylorTree _ γ).array sign).toHahnSeries).coeff _ = 1
    rw [taylorTree_formal, HahnSeries.coeff_single_mul, one_mul, sub_self]
    exact taylorUnit_constant _ _ sign

/-- The actual prepared normalization multiplies the retained scalar
by the selected opposite monomial. It has no negative coefficients,
and its two coefficients at zero read the original leading germs.
Source: `04-calculus.tex:223–264,315–354`; `05-elimination.tex:687–705`. -/
theorem PreparedFormulaFormation.leading_shift (laws : PreparedFormulaFormation LaterWords Y A)
    (ready : PreparedRawReady LaterWords Y) (i : Fin (d + 1)) (ν : Retest.FlagExponent m)
    (first : FirstPairedExponent (Y i).core ν) :
    ∃ read : (PreparedState.initial (A := A) ready).Reading
        (value Y (.mul (.base i) (.monomial (-exponentCoordinates m ν)))),
      (read.next.fields read.slot).Positive ∧
      ∀ sign, ((read.next.fields read.slot).core.tree.array sign).coeff 0 =
        ((Y i).core.tree.array sign).coeff ν := by
  let S := PreparedState.initial (A := A) ready
  let γ := -exponentCoordinates m ν
  obtain ⟨monomial, monomialRule, keptTree⟩ := (laws.monomial S γ).reading_with_rule
  let old := monomial.change.index (S.original i)
  have oldValue : EqOn (monomial.next.fields old).value (value Y (.base i))
      (monomial.next.fields 0).core.realDomain :=
    monomial.change.read (S.original i) (S.value i)
  obtain ⟨out, productRule, _⟩ :=
    (laws.product monomial.next (.base i) (.monomial γ) old monomial.slot oldValue monomial.value).reading_with_rule
  refine ⟨out.after monomial.change, ?_⟩
  have neg : exponentOfCoordinates m γ = -ν := by
    simp only [γ, negate_order, exponentOfCoordinates_coordinates]
  suffices both : ∀ sign, (∀ μ, μ < 0 → ((out.next.fields out.slot).core.tree.array sign).coeff μ = 0) ∧
    ((out.next.fields out.slot).core.tree.array sign).coeff 0 = ((Y i).core.tree.array sign).coeff ν from
    ⟨fun sign => (both sign).1, fun sign => (both sign).2⟩
  intro sign
  have right := monomial_order γ sign monomialRule
  rw [neg] at right
  have formal := Calculation.binary.formal productRule sign
  change ((out.next.fields out.slot).core.tree.array sign).toHahnSeries =
    ((monomial.next.fields old).core.tree.array sign).toHahnSeries *
      ((monomial.next.fields monomial.slot).core.tree.array sign).toHahnSeries at formal
  rw [show (monomial.next.fields old).core.tree = (Y i).core.tree from keptTree (S.original i)] at formal
  let left := ((Y i).core.tree.array sign).toHahnSeries
  let unit := ((monomial.next.fields monomial.slot).core.tree.array sign).toHahnSeries
  change ((out.next.fields out.slot).core.tree.array sign).toHahnSeries = left * unit at formal
  obtain ⟨positive, coeff⟩ := complementary_orders left unit ν (first.2 sign) right.1
  change (∀ μ, μ < 0 → ((out.next.fields out.slot).core.tree.array sign).toHahnSeries.coeff μ = 0) ∧
    ((out.next.fields out.slot).core.tree.array sign).toHahnSeries.coeff 0 = left.coeff ν
  rw [formal, coeff, show unit.coeff (-ν) = 1 from right.2, mul_one]
  exact ⟨positive, rfl⟩

#print axioms PreparedState.CanAppend.reading_with_rule
#print axioms PreparedFormulaFormation.leading_shift

end Hilbert16.CleanRoom.PacketFormula
