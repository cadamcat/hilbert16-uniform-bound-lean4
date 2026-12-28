import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBoundedJetReader
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteNormalization
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Shift
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The prescribed monomial on the calibrated prepared chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {A : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

/-- At the sum of two lower exponent bounds only the two boundary
coefficients contribute. No coefficient at a smaller exponent survives. -/
private theorem prepared_sum_orders {m : ℕ} {R : Type} [CommRing R]
    (a b : HahnSeries (Retest.FlagExponent m) R) (ν ξ : Retest.FlagExponent m)
    (left : ∀ μ, μ < ν → a.coeff μ = 0)
    (right : ∀ μ, μ < ξ → b.coeff μ = 0) :
    (∀ μ, μ < ν+ξ → (a*b).coeff μ = 0) ∧
      (a*b).coeff (ν+ξ) = a.coeff ν * b.coeff ξ := by
  classical
  have bound (p : Retest.FlagExponent m × Retest.FlagExponent m)
      (hp : p.1 ∈ a.support) (hq : p.2 ∈ b.support) : ν ≤ p.1 ∧ ξ ≤ p.2 :=
    ⟨le_of_not_gt fun h => (HahnSeries.mem_support _ _).mp hp (left _ h),
      le_of_not_gt fun h => (HahnSeries.mem_support _ _).mp hq (right _ h)⟩
  constructor
  · intro μ hμ
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hu,hv,eq⟩ := Finset.mem_antidiagonal.mp hp
    have H := bound p hu hv
    have ge := add_le_add H.1 H.2
    rw [eq] at ge
    exact (hμ.not_ge ge).elim
  · rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_single (ν,ξ)
    · intro p hp diff
      obtain ⟨hu,hv,eq⟩ := Finset.mem_antidiagonal.mp hp
      have h := bound p hu hv
      have first : p.1 = ν := by
        apply le_antisymm _ h.1
        exact (add_le_add_iff_right ξ).mp (by
          rw [← eq]
          exact add_le_add_right h.2 _)
      have second : p.2 = ξ := by
        rw [first] at eq
        exact add_left_cancel eq
      exact (diff (Prod.ext first second)).elim
    · intro absent
      by_cases ha : a.coeff ν = 0
      · simp [ha]
      have hb : b.coeff ξ = 0 := by
        by_contra hb
        exact absent (Finset.mem_antidiagonal.mpr
          ⟨(HahnSeries.mem_support _ _).mpr ha,(HahnSeries.mem_support _ _).mpr hb,rfl⟩)
      simp [hb]

private theorem prepared_monomial_order {C K : PacketCore Tag F n b} (γ : Space m) (sign : Bool)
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

/-- The selected prepared quotient subtracts its specified exponent
from the actual first signed order, with the original first germs.
Source: `04-calculus.tex:223–264,315–354`; `05-elimination.tex:763–790`. -/
theorem PreparedFormulaFormation.prescribed_shift (laws : PreparedFormulaFormation LaterWords Y A)
    (ready : PreparedRawReady LaterWords Y) (i : Fin (d + 1)) (ν : Retest.FlagExponent m)
    (first : FirstPairedExponent (Y i).core ν) (γ : Space m) :
    ∃ read : (PreparedState.initial (A := A) ready).Reading
        (value Y (.mul (.base i) (.monomial (-γ)))),
      (∀ sign μ, μ < ν - exponentOfCoordinates m γ → ((read.next.fields read.slot).core.tree.array sign).coeff μ = 0) ∧
      ∀ sign, ((read.next.fields read.slot).core.tree.array sign).coeff (ν - exponentOfCoordinates m γ) =
        ((Y i).core.tree.array sign).coeff ν := by
  let S := PreparedState.initial (A := A) ready
  obtain ⟨monomial, monomialRule, keptTree⟩ := (laws.monomial S (-γ)).reading_with_rule
  let old := monomial.change.index (S.original i)
  have oldValue : EqOn (monomial.next.fields old).value (value Y (.base i))
      (monomial.next.fields 0).core.realDomain :=
    monomial.change.read (S.original i) (S.value i)
  obtain ⟨out, productRule, _⟩ :=
    (laws.product monomial.next (.base i) (.monomial (-γ)) old monomial.slot oldValue monomial.value).reading_with_rule
  have formal (sign : Bool) : ((out.next.fields out.slot).core.tree.array sign).toHahnSeries =
      ((Y i).core.tree.array sign).toHahnSeries *
        ((monomial.next.fields monomial.slot).core.tree.array sign).toHahnSeries := by
    have read := Calculation.binary.formal productRule sign
    change ((out.next.fields out.slot).core.tree.array sign).toHahnSeries =
      ((monomial.next.fields old).core.tree.array sign).toHahnSeries *
        ((monomial.next.fields monomial.slot).core.tree.array sign).toHahnSeries at read
    rwa [show (monomial.next.fields old).core.tree = (Y i).core.tree from keptTree (S.original i)] at read
  have boundary (sign : Bool) := prepared_monomial_order (-γ) sign monomialRule
  simp only [negate_order] at boundary
  have sum (sign : Bool) := prepared_sum_orders ((Y i).core.tree.array sign).toHahnSeries
    ((monomial.next.fields monomial.slot).core.tree.array sign).toHahnSeries
    ν (-exponentOfCoordinates m γ) (first.2 sign) (boundary sign).1
  refine ⟨out.after monomial.change, ?_, ?_⟩
  · intro sign μ below
    change ((out.next.fields out.slot).core.tree.array sign).toHahnSeries.coeff μ = 0
    rw [formal]
    exact (sum sign).1 μ (by simpa only [sub_eq_add_neg] using below)
  · intro sign
    change ((out.next.fields out.slot).core.tree.array sign).toHahnSeries.coeff _ = _
    rw [formal, sub_eq_add_neg, (sum sign).2]
    change ((Y i).core.tree.array sign).coeff ν *
      ((monomial.next.fields monomial.slot).core.tree.array sign).coeff (-exponentOfCoordinates m γ) = _
    rw [(boundary sign).2, mul_one]

/-- Positivity and a surviving coefficient at exponent zero identify
the prescribed exponent, even if the normalized germ vanishes at the
limiting ordinary point.
Source: `05-elimination.tex:773–796`. -/
theorem first_of_prescribed_shift (i : Fin (d + 1)) {ν : Retest.FlagExponent m}
    (first : FirstPairedExponent (Y i).core ν) (γ : Space m)
    {Q : RealPacketField Tag F n b} (positive : Q.Positive)
    (lower : ∀ sign μ, μ < ν - exponentOfCoordinates m γ → (Q.core.tree.array sign).coeff μ = 0)
    (coefficient : ∀ sign, (Q.core.tree.array sign).coeff (ν - exponentOfCoordinates m γ) =
      ((Y i).core.tree.array sign).coeff ν)
    (nonzero : ∃ sign, (Q.core.tree.array sign).coeff 0 ≠ 0) :
    ν = exponentOfCoordinates m γ := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨sign, nz⟩ := nonzero
    exact nz (lower sign 0 (sub_pos.mpr h))
  · by_contra! h
    obtain ⟨sign, nz⟩ := first.1
    exact nz ((coefficient sign).symm.trans (positive sign _ (sub_neg.mpr h)))

#print axioms PreparedFormulaFormation.prescribed_shift
#print axioms first_of_prescribed_shift

end Hilbert16.CleanRoom.PacketFormula
