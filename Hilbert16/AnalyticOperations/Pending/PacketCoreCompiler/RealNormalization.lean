import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ModifiedTargets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.LexLeadingCoordinate
import Hilbert16.Retest.PrefixSupport
/-! # Positive exponential normalizations at actual real targets -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- The zero exponent has zero in every displayed coordinate. -/
theorem zeroExponent_coordinates (m : ℕ) :
    exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
  rw [← exponentOfCoordinates_zero m, exponentCoordinates_ofCoordinates]

/-- Every target's selected central representative gives the actual real
function at that same point and real lift. -/
theorem target_actualValue_eq_realFunction (T : PacketTargets C R) (q : ℕ) :
    T.actualValue q = C.realFunction (T.point q) := by
  change (T.central q).value = C.realFunction (T.point q)
  calc
    (T.central q).value =
        (C.realCentral (T.point q) (T.point_admissible q)).value := by
      apply C.central.overlap (T.central q).representative
        (C.realCentral (T.point q) (T.point_admissible q)).representative
      · exact (T.central q).same_lift.trans
          ((T.lift_real q).trans
            (C.realCentral (T.point q) (T.point_admissible q)).same_lift.symm)
      · exact ⟨(T.central q).contains,
          (C.realCentral (T.point q) (T.point_admissible q)).contains⟩
    _ = C.realFunction (T.point q) := C.realFunction_identity _ _

/-- A strict-positive lexicographic exponent has a weighted scale sum
tending to positive infinity on every ordered flag. -/
theorem positive_scale_sum_tendsto (S : FlagSequence F)
    {ν : Retest.FlagExponent m} (hν : 0 < ν) :
    Tendsto (fun q => ∑ j, exponentCoordinates m ν j * S.scale q j) atTop atTop := by
  rcases Hilbert16.ExactZeroCharts.lexNonnegative_leading hν.le with hall | ⟨p, hbefore, hp⟩
  · have hz : ν = 0 := by
      have hcoords : exponentCoordinates m ν = (0 : Space m) := funext hall
      rw [← exponentOfCoordinates_coordinates m ν, hcoords, exponentOfCoordinates_zero]
    exact (hν.ne' hz).elim
  · let g : ℕ → ℝ := fun q =>
      ∑ i : Fin m, exponentCoordinates m ν i * (S.scale q i / S.scale q p)
    have hterm : ∀ i : Fin m, Tendsto
        (fun q => exponentCoordinates m ν i * (S.scale q i / S.scale q p))
        atTop (𝓝 (if i = p then exponentCoordinates m ν p else 0)) := by
      intro i
      rcases lt_trichotomy i p with hlt | heq | hgt
      · simp only [if_neg hlt.ne, hbefore i hlt, zero_mul]
        exact tendsto_const_nhds
      · subst i
        simp only [if_pos rfl, div_self (S.positive _ p).ne', mul_one]
        exact tendsto_const_nhds
      · rw [if_neg hgt.ne']
        simpa only [mul_zero] using (S.hierarchy p i hgt).const_mul
          (exponentCoordinates m ν i)
    have hg : Tendsto g atTop (𝓝 (exponentCoordinates m ν p)) := by
      simpa [g] using tendsto_finset_sum Finset.univ (fun i _ => hterm i)
    have hproduct := (S.diverges p).atTop_mul_pos hp hg
    apply hproduct.congr
    intro q
    dsimp [g]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(S.positive q p).ne']

/-- The modulus of the actual normalization uses precisely the current
real flag scales. -/
theorem target_normalization_norm (T : PacketTargets C R)
    (ν : Retest.FlagExponent m) (q : ℕ) :
    ‖T.normalizedValue ν q‖ =
      Real.exp (∑ j, exponentCoordinates m ν j * T.flag.scale q j) * ‖T.actualValue q‖ := by
  rw [PacketTargets.normalizedValue, norm_mul, Complex.norm_exp, Complex.re_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.re_ofReal_mul, Complex.exp_re, T.logarithm_real q j,
    Real.cos_zero, mul_one, ← T.flag_scale q j]

/-- A positive first exponent and a bounded normalized coefficient force
the unnormalized actual values to tend to zero. -/
theorem positive_leading_actual_tendsto_zero (T : PacketTargets C R)
    {ν : Retest.FlagExponent m} (hν : 0 < ν)
    (hsep : Tendsto (fun q => T.normalizedValue ν q - T.coefficientValue ν q)
      atTop (𝓝 0))
    (M : ℝ) (hbound : ∀ᶠ q in atTop, ‖T.coefficientValue ν q‖ ≤ M) :
    Tendsto T.actualValue atTop (𝓝 0) := by
  have hnormBound : ∀ᶠ q in atTop, ‖T.normalizedValue ν q‖ ≤ M + 1 := by
    have herror : ∀ᶠ q in atTop,
        ‖T.normalizedValue ν q - T.coefficientValue ν q‖ < 1 := by
      have hn := hsep.norm
      simp only [norm_zero] at hn
      exact hn.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hbound, herror] with q hq he
    calc
      ‖T.normalizedValue ν q‖ ≤
          ‖T.normalizedValue ν q - T.coefficientValue ν q‖ + ‖T.coefficientValue ν q‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ M + 1 := by linarith
  let sumScale := fun q => ∑ j, exponentCoordinates m ν j * T.flag.scale q j
  have hdecay : Tendsto (fun q => Real.exp (-sumScale q) * (M + 1)) atTop (𝓝 0) := by
    simpa only [sumScale, Function.comp_def, zero_mul] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (positive_scale_sum_tendsto T.flag hν))).mul_const (M + 1)
  apply squeeze_zero_norm' ?_ hdecay
  filter_upwards [hnormBound] with q hq
  have hidentity : ‖T.actualValue q‖ = Real.exp (-sumScale q) * ‖T.normalizedValue ν q‖ := by
    rw [target_normalization_norm, ← mul_assoc, ← Real.exp_add]
    simp only [sumScale, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hidentity]
  exact mul_le_mul_of_nonneg_left hq (Real.exp_nonneg _)

end Hilbert16.AnalyticOperations
