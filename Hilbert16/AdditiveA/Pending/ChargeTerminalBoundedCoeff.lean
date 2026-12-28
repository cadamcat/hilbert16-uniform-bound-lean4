import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.GeneratorPositive
import Hilbert16.AdditiveA.Pending.ChargeFamilySummable
import Hilbert16.AdditiveA.Pending.ChargeSupport
import Hilbert16.AdditiveA.Pending.ExponentLeading
import Hilbert16.AdditiveA.Pending.LateMul
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.AdditiveA.TerminalPositive
import Hilbert16.AdditiveA.TerminalSummable
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.HomogeneousTaylor
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# Coefficients of the canonical terminal array of charge data, bounded inner clock

For charge data of an additive model the coefficient-weighted bounded terminal family of
`X.terminal` is summable, so the terminal array is the coefficientwise sum of the family.
Source: `06-additive.tex:1253–1269,1394–1434,1713–1748`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The outer clock of an additive flag substitution is a primary combination. -/
private theorem chargeTerminal_outer_primary (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) :
    ∃ r : Fin G.primaryCount, G.clockExpression 1 = .primary r := by
  have hprim : (G.clockExpression 1).IsPrimary := by
    have hreg := G.large_clock_regime
    cases model with
    | additiveA _ _ => exact hreg.1
    | additiveB _ _ => exact hreg.1
    | layer _ _ => cases hmodel
    | stable _ _ => cases hmodel
    | mixed _ _ => cases hmodel
  cases hc : G.clockExpression 1 with
  | primary r => exact ⟨r, rfl⟩
  | ordinary _ =>
    rw [hc] at hprim
    exact False.elim hprim

/-- The two small arguments of a bounded inner clock are strictly positive, for an outer primary
clock. -/
private theorem chargeTerminal_boundedGenerator_positive (X : AdditiveATerminalData a)
    (G : PrimitiveFlagMap model D) {r1 : Fin G.primaryCount}
    (h1 : G.clockExpression 1 = .primary r1) (g : Fin 2) :
    ArrayPositive (X.boundedGenerator G g) := by
  have hd : (0 : ℝ) < X.denominator := Nat.cast_pos.2 X.denominator_pos
  set iQ := primaryLead (G.primary r1) with hiQ
  have hdQ : iQ ∉ Set.range F.freeNode :=
    (G.primary r1).primary_logs _ (primaryLead_spec (G.primary r1)).1.ne'
  obtain ⟨sQ, -, hsQ, hzQ⟩ := F.leading iQ hdQ
  have eP : ∀ (j : ℤ) (i : Fin m) (l : Fin m),
      (-((((j : ℤ) : ℝ) / X.denominator) • F.coefficient i)) l = -(j : ℝ) / X.denominator * F.coefficient i l :=
    fun j i l => by simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h1c : 0 < (-((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient iQ)) sQ := by
    rw [eP]; push_cast; exact mul_pos (by rw [neg_neg]; exact div_pos one_pos hd) hsQ
  have h2c : ∀ l, l < sQ → (-((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient iQ)) l = 0 :=
    fun l hl => by rw [eP, hzQ l hl, mul_zero]
  have hQs : ∀ j, F.coefficient iQ j ≠ 0 → sQ ≤ j := fun j hj => by
    by_contra h; push_neg at h; exact hj (hzQ j h)
  have hQshift := formalClockPower_shifted (D := D) (primary := G.primary) ((((-1 : ℤ) : ℝ)) / X.denominator) r1
  fin_cases g
  · show ArrayPositive (X.outerPower G (-1))
    simp only [AdditiveATerminalData.outerPower, h1]
    refine hQshift.positive ?_
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact exponent_positive_of_leading _ sQ h1c h2c
  · show ArrayPositive (X.outerPower G (-1) * formalClockLog D (G.clockExpression 1))
    simp only [AdditiveATerminalData.outerPower, h1]
    refine (hQshift.mul (formalClockLog_shifted r1)).positive ?_
    rintro x ⟨a', ha', e, he, rfl⟩
    rw [Set.mem_singleton_iff] at ha'
    subst ha'
    rcases he with he | ⟨j, hj, rfl⟩
    · rw [Set.mem_singleton_iff] at he; subst he; simp only [add_zero]
      exact exponent_positive_of_leading _ sQ h1c h2c
    · exact shift_sub_row_positive _ sQ h1c h2c j (hQs j hj)

/-- Only finitely many prefactors carry a nonzero bounded coefficient germ at each charge. -/
private theorem chargeTerminal_bounded_finite (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (word : List (Fin a)) (sign : Bool) (N : ℕ) :
    {π : ℤ × ℕ | ∃ κ : Fin 2 → ℕ, X.terminal.boundedGerm G v word sign (N, π, κ) ≠ 0}.Finite := by
  refine (X.boundedPrefactors word sign N).finite_toSet.subset ?_
  rintro π ⟨κ, hκ⟩
  by_contra hπ
  apply hκ
  have hπ' : π ∉ X.boundedPrefactors word sign N := fun h => hπ (Finset.mem_coe.2 h)
  simp only [AdditiveATerminalData.boundedGerm, AdditiveChargeData.terminal, hπ', ↓reduceIte]
  exact ordinaryGermAt_zero

/-- The coefficient-weighted bounded terminal family is summable when every charge carries finitely
many nonzero coefficient germs. -/
private theorem chargeTerminal_bounded_summable (Y : AdditiveATerminalData a)
    (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hv : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool)
    (hfin : ∀ N : ℕ,
      {π : ℤ × ℕ | ∃ κ : Fin 2 → ℕ, Y.boundedGerm G v word sign (N, π, κ) ≠ 0}.Finite) :
    ArraySummable fun p => CoefficientArray.constantHom m _ (Y.boundedGerm G v word sign p) *
      Y.boundedMonomial G p := by
  obtain ⟨r1, h1⟩ := chargeTerminal_outer_primary hmodel G
  have hl1 := Classical.choose_spec (G.primary r1).positive_leading
  change 0 < (G.primary r1).coefficient (primaryLead (G.primary r1)) ∧
    ∀ j, j < primaryLead (G.primary r1) → (G.primary r1).coefficient j = 0 at hl1
  have hQ : ∀ α, ArrayLate (primaryLead (G.primary r1))
      (formalClockPower D α (G.clockExpression 1)) :=
    fun α => by rw [h1]; exact formalClockPower_late α r1
  have hlQ : ArrayLate (primaryLead (G.primary r1)) (formalClockLog D (G.clockExpression 1)) := by
    rw [h1]; exact formalClockLog_late r1
  have hgl : ∀ g, ArrayLate (primaryLead (G.primary r1)) (Y.boundedGenerator G g) := by
    intro g
    fin_cases g
    · exact hQ _
    · exact (hQ _).mul hlQ
  have hz := formalCharge_support G h1
  rw [hv, sub_zero] at hz
  have h := arraySummable_charge_family (primaryLead (G.primary r1)) (G.primary r1).coefficient
    (fun j hj => hl1.2 j hj) hl1.1 (formalCharge G) hz
    (fun π : ℤ × ℕ => Y.outerPower G π.1 * formalClockLog D (G.clockExpression 1) ^ π.2)
    (fun π => (hQ _).mul (hlQ.pow _))
    (Y.boundedGenerator G) (chargeTerminal_boundedGenerator_positive Y G h1) hgl
    (Y.boundedGerm G v word sign) hfin
  have e : (fun p => CoefficientArray.constantHom m _ (Y.boundedGerm G v word sign p) *
      Y.boundedMonomial G p) = fun p => CoefficientArray.constantHom m _
      (Y.boundedGerm G v word sign p) *
      (formalCharge G ^ p.1 * (Y.outerPower G p.2.1.1 *
        formalClockLog D (G.clockExpression 1) ^ p.2.1.2) *
        ∏ g, Y.boundedGenerator G g ^ p.2.2 g) := by
    funext p
    simp only [AdditiveATerminalData.boundedMonomial]
    ring
  rw [e]
  exact h

/-- An array built from a coefficient function with prefix-left-finite support has that function
as its coefficients. -/
private theorem chargeTerminal_arrayOfCoeff_coeff {R : Type*} [Ring R] (f : FlagExponent m → R)
    (h : PrefixLeftFinite (Function.support f)) (ν : FlagExponent m) :
    (arrayOfCoeff f).coeff ν = f ν := by
  unfold arrayOfCoeff
  rw [dif_pos h]

/- Proof sketch. (1) Summability: copy `additiveA_bounded_summable` (TerminalSummable.lean:94–end) with
`additiveMap_exists_outer_primary hmodel G` (ChargeChart.lean:55) for `additiveA_outer_primary G`,
`additive_boundedGenerator_positive hmodel` for `additiveA_boundedGenerator_positive`, and for
`hX.bounded_prefactors word sign N` the finite set `(X.boundedPrefactors word sign N : Set _)`: by
`AdditiveChargeData.terminal` (ChargeData.lean:305–307) `X.terminal.bounded word sign N π κ q y` is `0` unless
`π ∈ X.boundedPrefactors word sign N`. (2) Identity: as in `additiveChargeTerminal_coeff_large`, with
`additiveATerminalArray` at `hv` = `germSum (X.terminal.boundedGerm G v word sign) (X.terminal.boundedMonomial G)`. -/
/-- For charge data of an additive model with a bounded inner clock, each coefficient of the
canonical terminal array is the finite sum of the coefficient germs times the monomial coefficients.
Source: `06-additive.tex:1253–1269,1394–1434,1713–1748`. -/
theorem additiveChargeTerminal_coeff_bounded (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hv : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool) (ν : FlagExponent m) :
    ((additiveATerminalArray X.terminal G word) sign).coeff ν =
      ∑ᶠ p, X.terminal.boundedGerm G v word sign p * (X.terminal.boundedMonomial G p).coeff ν := by
  have hsum := chargeTerminal_bounded_summable X.terminal hmodel G hv word sign
    (fun N => chargeTerminal_bounded_finite X G (v := v) word sign N)
  have harr : additiveATerminalArray X.terminal G word sign =
      germSum (X.terminal.boundedGerm G v word sign) (X.terminal.boundedMonomial G) := by
    simp only [additiveATerminalArray, hv]
  have hsub : Function.support (fun ν' => ∑ᶠ p, X.terminal.boundedGerm G v word sign p *
      (X.terminal.boundedMonomial G p).coeff ν') ⊆
      ⋃ p, Function.support (CoefficientArray.constantHom m _
        (X.terminal.boundedGerm G v word sign p) * X.terminal.boundedMonomial G p).coeff := by
    intro ν' hν'
    simp only [Set.mem_iUnion, Function.mem_support] at hν' ⊢
    by_contra h
    push_neg at h
    apply hν'
    apply finsum_eq_zero_of_forall_eq_zero
    intro p
    rw [← CoefficientArray.coeff_constantHom_mul]
    exact h p
  rw [harr]
  unfold germSum
  exact chargeTerminal_arrayOfCoeff_coeff _ (hsum.2.mono hsub) ν

end Hilbert16.AdditiveA
