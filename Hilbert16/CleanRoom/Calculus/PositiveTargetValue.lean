import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.ProbeFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.EliminationCenterPackages.Pending.FlagMonomialDecay
import Hilbert16.EliminationCharts.OrdinaryRequestRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The real target limit from the first paired exponent -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem targetValue_realFunction {R : PacketRequest m n k b}
    (T : PacketTargets C R) (a : ℕ) : T.actualValue a = C.realFunction (T.point a) := by
  let r := C.realCentral (T.point a) (T.point_admissible a)
  have read : (T.central a).value = r.value :=
    C.central.overlap (T.central a).representative r.representative
      ((T.central a).same_lift.trans ((T.lift_real a).trans r.same_lift.symm))
      ⟨(T.central a).contains, r.contains⟩
  exact read.trans (C.realFunction_identity _ _)

private theorem targetPositiveExponent_value_tendsto_zero {R : PacketRequest m n k b}
    (T : PacketTargets C R) {ν : Retest.FlagExponent m} (positive : 0 < ν)
    (leading : Tendsto (fun a => T.normalizedValue ν a - T.coefficientValue ν a) atTop (𝓝 0))
    {M : ℝ} (bounded : ∀ a, ‖T.coefficientValue ν a‖ ≤ M) :
    Tendsto T.actualValue atTop (𝓝 0) := by
  have small : ∀ᶠ a in atTop, ‖T.normalizedValue ν a - T.coefficientValue ν a‖ < 1 := by
    have error := leading.norm
    rw [norm_zero] at error
    exact error.eventually (gt_mem_nhds zero_lt_one)
  have decay := (Hilbert16.EliminationCenterPackages.flag_monomial_tendsto_zero T.flag ν positive).mul_const (M + 1)
  apply squeeze_zero_norm' ?_ (by simpa only [zero_mul] using decay)
  filter_upwards [small] with a ha
  have normFormula :
      ‖T.normalizedValue ν a‖ =
        Real.exp (∑ j, exponentCoordinates m ν j * T.flag.scale a j) * ‖T.actualValue a‖ := by
    rw [PacketTargets.normalizedValue, norm_mul, Complex.norm_exp, Complex.re_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.re_ofReal_mul, Complex.exp_re, T.logarithm_real a j,
      Real.cos_zero, mul_one, ← T.flag_scale a j]
  have sumBound : ‖T.normalizedValue ν a‖ ≤ M + 1 :=
    (norm_le_norm_sub_add _ _).trans (by linarith [bounded a])
  conv_lhs =>
    rw [show ‖T.actualValue a‖ =
      Real.exp (-(∑ j, exponentCoordinates m ν j * T.flag.scale a j)) *
        ‖T.normalizedValue ν a‖ by
      rw [normFormula, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]]
  exact mul_le_mul_of_nonneg_left sumBound (Real.exp_nonneg _)

private theorem targetWeakening_values {R O : PacketRequest m n k b}
    (T : PacketTargets C O) (refinement : R.Refines O) (a : ℕ) :
    (T.weaken refinement).actualValue a = T.actualValue a := rfl

/-- The selected real target values tend to the prescribed exponent-zero
germ of a positive field. The initial paired separation is used on the
actual target sequences after refining the ordinary neighborhood.
Source: `03-separation.tex:222–253`, `04-calculus.tex:561–586`. -/
theorem realPositiveTarget_value (P : RealPacketField Tag F n b) (positive : P.Positive)
    (limit : Space n → ℝ) (analytic : AnalyticAt ℝ limit b)
    (constant : (P.core.tree.array true).coeff 0 = realCoefficientGerm limit analytic)
    (zero : P.core.tree.array.IsZero → ZeroSeparation P.core)
    (leading : ¬ P.core.tree.array.IsZero → LeadingSeparation P.core)
    (request : PacketRequest m n k b) :
    ∃ working : PacketRequest m n k b, request.Refines working ∧
      ∀ T : PacketTargets P.core working,
        Tendsto (fun a => P.value (T.point a) - limit (P.ordinaryInput (T.point a))) atTop (𝓝 0) := by
  classical
  have realTarget {O : PacketRequest m n k b} (T : PacketTargets P.core O) (a : ℕ) :
      (T.actualValue a).re = P.value (T.point a) := by
    rw [targetValue_realFunction, ← P.core.realFunction_identity _ (T.point_admissible a),
      P.actual _ (T.point_admissible a), Complex.ofReal_re]
  have limitZero (hz : (P.core.tree.array true).coeff 0 = 0) :
      ∀ᶠ t in 𝓝 b, limit t = 0 := by
    have H : ((fun t => (limit t : ℂ)) : Germ (𝓝 b) ℂ) = 0 := by
      rw [← show ((realCoefficientGerm limit analytic : ComplexOrdinaryGerm b) :
        Germ (𝓝 b) ℂ) = (fun t => (limit t : ℂ)) from rfl, ← constant, hz]
      rfl
    filter_upwards [Germ.coe_eq.mp H] with t ht
    exact Complex.ofReal_injective ht
  by_cases allZero : P.core.tree.array.IsZero
  · obtain ⟨O, stronger, vanish⟩ := zero allZero request
    obtain ⟨U, inside, openU, baseU⟩ := _root_.mem_nhds_iff.mp (limitZero (allZero true 0))
    obtain ⟨working, refineO, room⟩ := Hilbert16.EliminationCharts.request_refine_ordinary_neighborhood O U openU baseU
    refine ⟨working, stronger.trans refineO, fun T => tendsto_const_nhds.congr' ?_⟩
    filter_upwards [vanish (T.weaken refineO)] with a ha
    rw [targetWeakening_values] at ha
    have read := realTarget T a
    rw [ha, Complex.zero_re] at read
    have ordinary : P.ordinaryInput (T.point a) ∈ U := room _ (T.ordinary_range a)
    rw [← read, inside ordinary, sub_zero]
  · obtain ⟨ν, nonzero, first, _, compare⟩ := leading allZero
    obtain ⟨O, stronger, _, converge⟩ := compare request
    have nonnegative : 0 ≤ ν := by
      by_contra hn
      obtain ⟨sign, hs⟩ := nonzero
      exact hs (positive sign ν (lt_of_not_ge hn))
    by_cases atZero : ν = 0
    · subst ν
      let g := P.core.coefficient true (exponentCoordinates m (0 : Retest.FlagExponent m))
      have germ : ((fun t : Space n => g.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) =
          fun t => (limit t : ℂ) := g.coefficient_germ.trans
        (by rw [show exponentCoordinates m (0 : Retest.FlagExponent m) = 0 by
          rw [← exponentOfCoordinates_zero m, exponentCoordinates_ofCoordinates], exponentOfCoordinates_zero, constant]; rfl)
      obtain ⟨U, read, openU, baseU⟩ := _root_.mem_nhds_iff.mp (Germ.coe_eq.mp germ)
      obtain ⟨working, refineO, room⟩ := Hilbert16.EliminationCharts.request_refine_ordinary_neighborhood O U openU baseU
      refine ⟨working, stronger.trans refineO, fun T => ?_⟩
      have zcoord : exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
        rw [← exponentOfCoordinates_zero m, exponentCoordinates_ofCoordinates]
      have h := (Complex.continuous_re.tendsto 0).comp (converge (T.weaken refineO))
      rw [Complex.zero_re] at h
      apply h.congr
      intro a
      have ordinary : P.ordinaryInput (T.point a) ∈ U := room _ (T.ordinary_range a)
      have coeff : (T.weaken refineO).coefficientValue 0 a = (limit (P.ordinaryInput (T.point a)) : ℂ) :=
        read ordinary
      simp only [Function.comp_apply, Complex.sub_re, PacketTargets.normalizedValue, zcoord, Pi.zero_apply,
        Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, Complex.exp_zero, one_mul,
        targetWeakening_values, realTarget, coeff, Complex.ofReal_re]
    · have hν : 0 < ν := lt_of_le_of_ne nonnegative (Ne.symm atZero)
      let g := P.core.coefficient true (exponentCoordinates m ν)
      let t := fun x : Space n => fun j => (x j : ℂ)
      have continuousT : Continuous t := by fun_prop
      have hcont : ContinuousAt (fun x => ‖g.value (t x)‖) b :=
        ((g.analytic _ g.contains_germ).continuousAt.comp continuousT.continuousAt).norm
      let M := ‖g.value (t b)‖ + 1
      have close := hcont.eventually (gt_mem_nhds (lt_add_one ‖g.value (t b)‖))
      obtain ⟨U, inside, openU, baseU⟩ := _root_.mem_nhds_iff.mp (close.and (limitZero (first true 0 hν)))
      obtain ⟨working, refineO, room⟩ := Hilbert16.EliminationCharts.request_refine_ordinary_neighborhood O U openU baseU
      refine ⟨working, stronger.trans refineO, fun T => ?_⟩
      have bounded (a : ℕ) : ‖(T.weaken refineO).coefficientValue ν a‖ ≤ M :=
        (inside (room _ (T.ordinary_range a))).1.le
      have h := (Complex.continuous_re.tendsto 0).comp
        (targetPositiveExponent_value_tendsto_zero (T.weaken refineO) hν (converge (T.weaken refineO)) bounded)
      rw [Complex.zero_re] at h
      apply h.congr
      intro a
      have ord : P.ordinaryInput (T.point a) ∈ U := room _ (T.ordinary_range a)
      rw [Function.comp_apply, targetWeakening_values, realTarget, (inside ord).2, sub_zero]

#print axioms realPositiveTarget_value

end Hilbert16.CleanRoom
