import Hilbert16.AdditiveA.Pending.ExponentLeading
import Hilbert16.AdditiveA.Pending.FlagExponentPositive
import Hilbert16.AdditiveA.Pending.LateConstant
import Hilbert16.AdditiveA.Pending.LateGermSum
import Hilbert16.AdditiveA.Pending.LateMonomial
import Hilbert16.AdditiveA.Pending.LateMul
import Hilbert16.AdditiveA.Pending.LeadOrder
import Hilbert16.AdditiveA.Pending.PowSummable
import Hilbert16.AdditiveA.Pending.UnitPartSupport
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.FlagConstantZero
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Positivity and lateness of the formal clock functions

Along the saturated reference flag of a chart, a later participating node of a
primary clock is negligible against its leading node, so the unit part `Θ` of
every primary clock is strictly positive and its powers are summable. By the
triangular log formulas, every formal function of a primary clock involves only
its leading node and later nodes; the small arguments of the additive expansion
are strictly positive. Source: `06-additive.tex:1185–1252`; `02-flags.tex:17–49`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The unit part of a primary clock is strictly positive.
Source: `06-additive.tex:1185–1196`; `02-flags.tex:17–49`. -/
theorem primaryUnitPart_positive (P : PrimaryCombination D) :
    ArrayPositive (primaryUnitPart D P) := by
  have hlead := Classical.choose_spec P.positive_leading
  change 0 < P.coefficient (primaryLead P) ∧ ∀ j, j < primaryLead P → P.coefficient j = 0 at hlead
  have hi₀ : primaryLead P ∉ Set.range F.freeNode := P.primary_logs _ hlead.1.ne'
  intro ν hν
  rcases primaryUnitPart_support D P hν with ⟨i, hne, hci, rfl⟩ | hν
  · have hgt : primaryLead P < i :=
      lt_of_le_of_ne (not_lt.1 fun h => hci (hlead.2 i h)) hne.symm
    have hi : i ∉ Set.range F.freeNode := P.primary_logs i hci
    apply flag_exponent_positive D.flag
    have hpos : ∀ q, 0 < D.flag.scale q i / D.flag.scale q (primaryLead P) :=
      fun q => div_pos (D.flag.positive q i) (D.flag.positive q _)
    have h0 : Tendsto (fun q => D.flag.scale q i / D.flag.scale q (primaryLead P)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨D.flag.hierarchy _ _ hgt, Eventually.of_forall hpos⟩
    have hratio : Tendsto (fun q => D.flag.scale q (primaryLead P) / D.flag.scale q i) atTop atTop :=
      h0.inv_tendsto_nhdsGT_zero.congr fun q => by simp only [Pi.inv_apply, inv_div]
    have hβ : Tendsto (fun q => D.flag.background q i - D.flag.background q (primaryLead P)) atTop
        (𝓝 (D.flag.backgroundLimit i - D.flag.backgroundLimit (primaryLead P))) :=
      (((continuous_apply i).tendsto _).comp D.flag.background_converges).sub
        (((continuous_apply (primaryLead P)).tendsto _).comp D.flag.background_converges)
    refine ((Real.tendsto_log_atTop.comp hratio).atTop_add hβ).congr fun q => ?_
    simp only [Function.comp_apply]
    rw [Real.log_div (D.flag.positive q _).ne' (D.flag.positive q i).ne',
      D.flag.exact_dependency q _ hi₀, D.flag.exact_dependency q _ hi]
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  · rw [Set.mem_singleton_iff.1 hν]
    obtain ⟨j, -, hpos, hzero⟩ := F.leading _ hi₀
    exact exponent_positive_of_leading _ j hpos hzero

/-- The powers of the unit part of a primary clock are summable. -/
theorem primaryUnitPart_summable (P : PrimaryCombination D) :
    ArraySummable fun i : ℕ => primaryUnitPart D P ^ i :=
  arraySummable_pow_of_positive _ (primaryUnitPart_positive P)

theorem ArrayLate.zero (i : Fin m) : ArrayLate i (0 : FlagArray m n b) := by
  intro ν hν
  exact absurd rfl hν

theorem ArrayLate.one (i : Fin m) : ArrayLate i (1 : FlagArray m n b) := by
  intro ν hν j _
  have h : ν = 0 := by
    by_contra h0
    apply hν
    rw [Retest.CoefficientArray.coeff_one, if_neg h0]
  rw [h, ← exponentOfCoordinates_zero, exponentCoordinates_ofCoordinates]
  rfl

theorem ArrayLate.add {i : Fin m} {x y : FlagArray m n b} (hx : ArrayLate i x) (hy : ArrayLate i y) :
    ArrayLate i (x + y) := by
  intro ν hν
  rcases Function.support_add _ _ hν with h | h
  · exact hx ν h
  · exact hy ν h

theorem ArrayLate.neg {i : Fin m} {x : FlagArray m n b} (hx : ArrayLate i x) : ArrayLate i (-x) := by
  intro ν hν
  exact hx ν (by simpa [Function.mem_support] using hν)

theorem ArrayLate.sub {i : Fin m} {x y : FlagArray m n b} (hx : ArrayLate i x) (hy : ArrayLate i y) :
    ArrayLate i (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem ArrayLate.pow {i : Fin m} {x : FlagArray m n b} (hx : ArrayLate i x) (j : ℕ) :
    ArrayLate i (x ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact ArrayLate.one i
  | succ j ih => rw [pow_succ]; exact ih.mul hx

theorem ArrayLate.prod {i : Fin m} {ι : Type*} (s : Finset ι) {f : ι → FlagArray m n b}
    (hf : ∀ j, ArrayLate i (f j)) : ArrayLate i (∏ j ∈ s, f j) :=
  Finset.prod_induction _ _ (fun _ _ => ArrayLate.mul) (ArrayLate.one i) fun j _ => hf j

theorem ArrayLate.sum {i : Fin m} {ι : Type*} (s : Finset ι) {f : ι → FlagArray m n b}
    (hf : ∀ j ∈ s, ArrayLate i (f j)) : ArrayLate i (∑ j ∈ s, f j) :=
  Finset.sum_induction _ _ (fun _ _ => ArrayLate.add) (ArrayLate.zero i) hf

theorem ArrayLate.mono {i i' : Fin m} (h : i' ≤ i) {x : FlagArray m n b} (hx : ArrayLate i x) :
    ArrayLate i' x :=
  fun ν hν j hj => hx ν hν j (hj.trans h)

theorem constantSeries_late {i : Fin m} (c : ℕ → ℂ) {x : FlagArray m n b} (hx : ArrayLate i x) :
    ArrayLate i (constantSeries c x) :=
  ArrayLate.germSum _ fun j => hx.pow j

/-- A formal node scale is late after every earlier or equal node. -/
theorem formalScale_late {i j : Fin m} (hij : i ≤ j) : ArrayLate i (formalScale D j) :=
  (ArrayLate.flagMonomial fun l hl => by
    simp [F.triangular j l (hl.trans hij)]).mul (ArrayLate.flagConstant i _)

/-- The formal value of a primary combination is late after its leading node. -/
theorem primaryFormal_late (P : PrimaryCombination D) :
    ArrayLate (primaryLead P) (primaryFormal D P) := by
  have hlead := Classical.choose_spec P.positive_leading
  change 0 < P.coefficient (primaryLead P) ∧ ∀ j, j < primaryLead P → P.coefficient j = 0 at hlead
  refine (ArrayLate.sum _ fun j _ => ?_).add (ArrayLate.flagConstant _ _)
  by_cases hj : j < primaryLead P
  · rw [hlead.2 j hj, Complex.ofReal_zero, flagConstant_zero, zero_mul]
    exact ArrayLate.zero _
  · exact (ArrayLate.flagConstant _ _).mul (formalScale_late (not_lt.1 hj))

/-- The reciprocal leading term of a primary combination is late after its leading node. -/
theorem primaryLeadInverse_late (P : PrimaryCombination D) :
    ArrayLate (primaryLead P) (primaryLeadInverse D P) :=
  ((ArrayLate.flagConstant _ _).mul (ArrayLate.flagMonomial fun l hl => F.triangular _ l hl)).mul
    (ArrayLate.flagConstant _ _)

/-- The unit part of a primary combination is late after its leading node. -/
theorem primaryUnitPart_late (P : PrimaryCombination D) :
    ArrayLate (primaryLead P) (primaryUnitPart D P) :=
  ((primaryFormal_late P).mul (primaryLeadInverse_late P)).sub (ArrayLate.one _)

/-- A rational power of a primary clock is late after its leading node. -/
theorem formalClockPower_late {r : ℕ} {primary : Fin r → PrimaryCombination D} (α : ℝ) (i : Fin r) :
    ArrayLate (primaryLead (primary i))
      (formalClockPower D α (ClockExpression.primary (primary := primary) i)) :=
  ((ArrayLate.flagMonomial fun l hl => by simp [F.triangular _ l hl]).mul
    (ArrayLate.flagConstant _ _)).mul (constantSeries_late _ (primaryUnitPart_late _))

/-- The formal logarithm of a primary clock is late after its leading node. -/
theorem formalClockLog_late {r : ℕ} {primary : Fin r → PrimaryCombination D} (i : Fin r) :
    ArrayLate (primaryLead (primary i))
      (formalClockLog D (ClockExpression.primary (primary := primary) i)) := by
  refine ((ArrayLate.flagConstant _ _).add (ArrayLate.sum _ fun j _ => ?_)).add
    (constantSeries_late _ (primaryUnitPart_late _))
  by_cases hj : j ≤ primaryLead (primary i)
  · rw [F.triangular _ j hj, Complex.ofReal_zero, flagConstant_zero, zero_mul]
    exact ArrayLate.zero _
  · exact (ArrayLate.flagConstant _ _).mul (formalScale_late (not_le.1 hj).le)

end Hilbert16.AdditiveA
