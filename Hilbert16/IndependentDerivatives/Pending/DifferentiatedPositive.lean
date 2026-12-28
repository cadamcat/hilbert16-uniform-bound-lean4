import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.Retest.ArrayDerivation
import Hilbert16.Retest.DerivativeSupport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Positivity of the formal monomial rule

Source: 03-separation.tex:91–205; 04-calculus.tex:95–127,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- An analytic representative that vanishes at every point is the zero germ. -/
private theorem ofFun_zero_of_const {F : Space n → ℂ} (hF : AnalyticAt ℝ F b)
    (hF0 : ∀ x, F x = 0) :
    ComplexOrdinaryGerm.ofFun F hF = 0 := by
  apply Subtype.ext
  exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall hF0)

/-- A nonzero coefficient of `ν_i c_ν · s_μ` forces a strictly positive total
exponent. The weight `ν_i` kills the zero source exponent, and `s` vanishes
before band `i` with a nonnegative coordinate there, so the first positive
coordinate of `ν` survives in `ν + μ`. -/
private theorem owning_band_coeff_pos {i : Fin m}
    {source symbol : Retest.CoefficientArray m (ComplexOrdinaryGerm b)}
    (hsource : ∀ ν, source.coeff ν ≠ 0 → (0 : Retest.FlagExponent m) ≤ ν)
    (hsymbol : ∀ ν, symbol.coeff ν ≠ 0 →
      (∀ j, j < i → exponentCoordinates m ν j = 0) ∧ 0 ≤ exponentCoordinates m ν i)
    {κ : Retest.FlagExponent m}
    (hne : ((exponentWeightArray i source).toHahnSeries * symbol.toHahnSeries).coeff κ ≠ 0) :
    (0 : Retest.FlagExponent m) < κ := by
  classical
  rw [HahnSeries.coeff_mul] at hne
  obtain ⟨uv, huv, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.mem_antidiagonal] at huv
  obtain ⟨hu, hv, hsum⟩ := huv
  have hW : (exponentWeightArray i source).coeff uv.1 ≠ 0 :=
    (HahnSeries.mem_support _ _).mp hu
  have hSym : symbol.coeff uv.2 ≠ 0 :=
    (HahnSeries.mem_support _ _).mp hv
  have hA : source.coeff uv.1 ≠ 0 := by
    intro hcon
    apply hW
    show ComplexOrdinaryGerm.ofFun _ _ * _ = 0
    rw [hcon, mul_zero]
  have hcoord : Retest.FlagExponent.coordinateHom i uv.1 ≠ 0 := by
    intro hcon
    apply hW
    have h0 : exponentCoordinates m uv.1 i = 0 := by
      rw [← coordinateHom_eq_coordinates]
      exact hcon
    have hfac :=
      ofFun_zero_of_const (n := n) (b := b)
        (F := fun _ : Space n => (exponentCoordinates m uv.1 i : ℂ)) analyticAt_const
        (fun _ => by rw [h0]; rfl)
    show ComplexOrdinaryGerm.ofFun _ _ * _ = 0
    rw [hfac, zero_mul]
  have hposν : (0 : Retest.FlagExponent m) < uv.1 := by
    refine lt_of_le_of_ne (hsource _ hA) ?_
    intro heq
    apply hcoord
    rw [← heq, AddMonoidHom.map_zero]
  have hrate : Retest.FlagExponent.LogRateExponent i uv.2 :=
    logRateExponent_iff.mpr (hsymbol _ hSym)
  have hlt := Retest.FlagExponent.add_pos_of_logRateExponent i hposν hcoord hrate
  rwa [hsum] at hlt

/- Proof sketch. Coefficientwise from `hA` (`HahnSeries.ext`/`coeff` of sums and products):
the slot term has the support of `C`'s array; the term of band `q` is
`Σ_{ν+μ=κ} ν_q c_ν s_μ` with `s_μ ≠ 0 → μ_j = 0 (j < q) ∧ 0 ≤ μ_q`
(`OwningDerivativeSymbol.support`). If `ν_q ≠ 0` and `c_ν ≠ 0` with `ν ≥ 0` (resp. `> 0`) in the
flag order (lexicographic on `exponentCoordinates`), the first nonzero coordinate of `ν` is at some
`j ≤ q` (else `ν_q = 0`) and positive, and `ν + μ` agrees with `ν` before `q` and has
`(ν+μ)_q ≥ ν_q`; so `ν + μ` has the same sign. Negative (resp. nonpositive) `κ` therefore has
zero coefficient. -/
/-- The formal monomial rule keeps nonnegative and strictly positive supports: a
weighted term `ν_q λ_ν W^ν · s_μ` with `ν_q ≠ 0` has its first nonzero coordinate at
or before `q`, where `μ` vanishes before `q` and is nonnegative at `q`.
Source: 04-calculus.tex:356–402. -/
theorem differentiated_positive (C : PacketCore Tag F n b) (S : OwningDerivativeSymbols C)
    (slot : ComplexDerivativeSlot (n + k)) (A : PairedArray m n b)
    (hA : ∀ sign, (A sign).toHahnSeries =
      differentiatedArraySeries S slot sign (C.tree.array sign)) :
    (C.tree.array.IsPositive → A.IsPositive) ∧
      ((∀ sign ν, (C.tree.array sign).coeff ν ≠ 0 → 0 < ν) →
        ∀ sign ν, (A sign).coeff ν ≠ 0 → 0 < ν) := by
  classical
  constructor
  · intro hpos sign κ hκ
    change (A sign).toHahnSeries.coeff κ = 0
    rw [hA sign]
    unfold differentiatedArraySeries
    rw [HahnSeries.coeff_add, HahnSeries.coeff_sum]
    have hslot : (slotDerivativeArray slot (C.tree.array sign)).toHahnSeries.coeff κ = 0 := by
      change coefficientSlotDerivative slot ((C.tree.array sign).coeff κ) = 0
      rw [hpos sign κ hκ, coefficientSlotDerivative_zero]
    rw [hslot, zero_add]
    apply Finset.sum_eq_zero
    intro i _
    by_contra hne
    have hsource : ∀ ν, (C.tree.array sign).coeff ν ≠ 0 →
        (0 : Retest.FlagExponent m) ≤ ν := by
      intro ν hν
      exact not_lt.mp fun hlt => hν (hpos sign ν hlt)
    exact lt_asymm (owning_band_coeff_pos hsource
      (fun ν hν => (S i slot).support sign ν hν) hne) hκ
  · intro hstrict sign κ hκ
    have hser : (differentiatedArraySeries S slot sign (C.tree.array sign)).coeff κ ≠ 0 := by
      rw [← hA sign]
      exact hκ
    unfold differentiatedArraySeries at hser
    rw [HahnSeries.coeff_add, HahnSeries.coeff_sum] at hser
    by_cases hslot :
        (slotDerivativeArray slot (C.tree.array sign)).toHahnSeries.coeff κ = 0
    · rw [hslot, zero_add] at hser
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hser
      have hsource : ∀ ν, (C.tree.array sign).coeff ν ≠ 0 →
          (0 : Retest.FlagExponent m) ≤ ν := by
        intro ν hν
        exact (hstrict sign ν hν).le
      exact owning_band_coeff_pos hsource
        (fun ν hν => (S i slot).support sign ν hν) hi
    · have hsrc : (C.tree.array sign).coeff κ ≠ 0 := by
        intro hz
        apply hslot
        change coefficientSlotDerivative slot ((C.tree.array sign).coeff κ) = 0
        rw [hz, coefficientSlotDerivative_zero]
      exact hstrict sign κ hsrc

end Hilbert16.IndependentDerivatives
