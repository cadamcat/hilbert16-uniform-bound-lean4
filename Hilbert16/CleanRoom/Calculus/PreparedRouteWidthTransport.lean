import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteWidthMonomial
import Hilbert16.CleanRoom.Calculus.PreparedRouteWidthQuotient
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The width selected by the lower visible monomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.FlagSequences Hilbert16.CleanRoom.PacketFormula
open scoped Topology

/-- Dividing the positive leading exponent by the fixed even order and
inserting zero coefficients leaves it strictly positive.
Source: `05-elimination.tex:750–759`. -/
theorem prepared_center_width_exponent_pos {m M : ℕ} (e : Fin m ↪o Fin M)
    (ν : FlagExponent m) (strict : 0 < ν) (l : ℕ) (hl : 0 < l) :
    0 < exponentOfCoordinates M
      (extendScaleCoefficient e ((1 / (2 * (l : ℝ))) • exponentCoordinates m ν)) := by
  classical
  let β := exponentCoordinates m ν
  let support := Finset.univ.filter fun i => β i ≠ 0
  have nonempty : support.Nonempty := by
    by_contra empty
    have zero : β = 0 := by
      funext i
      by_contra hi
      exact empty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    exact strict.ne' (by rw [← exponentOfCoordinates_coordinates m ν, ← show β = exponentCoordinates m ν from rfl,
      zero, exponentOfCoordinates_zero])
  let j := support.min' nonempty
  have before (i : Fin m) (hi : i < j) : β i = 0 := by
    by_contra different
    exact (not_le_of_gt hi) (support.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, different⟩))
  have hj : 0 < β j := by
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp (support.min'_mem nonempty)).2 with negative | positive
    · have opposed := exponentOfCoordinates_lt_of_first_difference β (0 : Space m) j before negative
      rw [exponentOfCoordinates_zero] at opposed
      exact (lt_asymm strict (by simpa only [β, exponentOfCoordinates_coordinates] using opposed)).elim
    · exact positive
  let c : ℝ := 1 / (2 * (l : ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  let γ := c • β
  have early (i : Fin m) (hi : i < j) : γ i = 0 := by
    simp only [γ, Pi.smul_apply, smul_eq_mul, before i hi, mul_zero]
  have first : 0 < extendScaleCoefficient e γ (e j) := by
    simpa only [extendScaleCoefficient_old, γ, Pi.smul_apply, smul_eq_mul] using mul_pos hc hj
  rw [← exponentOfCoordinates_zero M]
  exact exponentOfCoordinates_lt_of_first_difference 0 (extendScaleCoefficient e γ) (e j)
    (fun i hi => (extendScaleCoefficient_before e γ j early i hi).symm) first

private theorem center_width_ratio_exp
    {Tag Tag' : Type} {m n k M N K : ℕ} {F : FlagSignature m k} {G : FlagSignature M K}
    {b : Space n} {c : Space N} (Q : RealPacketField Tag F n b) (R : RealPacketField Tag' G N c)
    (e : Fin m ↪o Fin M) (ν : FlagExponent m) (l : ℕ)
    (old : Space (n+k)) (new : Space (N+K)) :
    let γ := extendScaleCoefficient e ((1 / (2 * (l : ℝ))) • exponentCoordinates m ν)
    R.monomial (exponentOfCoordinates M γ) new / preparedCenterRoot Q ν l old =
      Real.exp (-(1 / (2 * (l : ℝ))) *
        ∑ i, exponentCoordinates m ν i * (R.scale new (e i) - Q.scale old i)) := by
  intro γ
  let t : ℝ := 1 / (2 * (l : ℝ))
  rw [prepared_centerRoot_as_monomial, RealPacketField.monomial, RealPacketField.monomial]
  rw [exponentCoordinates_ofCoordinates, exponentCoordinates_ofCoordinates, ← Real.exp_sub]
  apply congrArg Real.exp
  rw [show γ = extendScaleCoefficient e (t • exponentCoordinates m ν) from rfl,
    extendScaleCoefficient_sum]
  change -(∑ i, (t • exponentCoordinates m ν) i * R.scale new (e i)) -
      -(∑ i, (t • exponentCoordinates m ν) i * Q.scale old i) =
    -t * (∑ i, exponentCoordinates m ν i * (R.scale new (e i) - Q.scale old i))
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    mul_sub, Finset.sum_sub_distrib]
  ring

/-- The selected width divided by the lower reference width tends to one
when the weighted scale logs of that monomial have vanishing difference
on their common clock. Only those retained scale nodes enter the ratio.
Source: `05-elimination.tex:295–304,750–766`. -/
theorem prepared_center_width_ratio_from_scales
    {Tag Tag' : Type} {m n k M N K : ℕ} {F : FlagSignature m k} {G : FlagSignature M K}
    {b : Space n} {c : Space N} (Q : RealPacketField Tag F n b) (R : RealPacketField Tag' G N c)
    (e : Fin m ↪o Fin M) (ν : FlagExponent m) (l : ℕ)
    (old : ℕ → Space (n+k)) (new : ℕ → Space (N+K))
    (logs : Tendsto (fun a =>
      ∑ i, exponentCoordinates m ν i * (R.scale (new a) (e i) - Q.scale (old a) i)) atTop (𝓝 0)) :
    let γ := extendScaleCoefficient e ((1 / (2 * (l : ℝ))) • exponentCoordinates m ν)
    Tendsto (fun a => R.monomial (exponentOfCoordinates M γ) (new a) /
      preparedCenterRoot Q ν l (old a)) atTop (𝓝 1) := by
  intro γ
  have limit := Real.continuous_exp.continuousAt.tendsto.comp
    (logs.const_mul (-(1 / (2 * (l : ℝ)))))
  rw [mul_zero, Real.exp_zero] at limit
  exact limit.congr fun a => (center_width_ratio_exp Q R e ν l (old a) (new a)).symm

/-- At the fixed positive Taylor order a ratio tending to one suffices
for the weighted scale read of the same retained monomial.
Source: `05-elimination.tex:295–304,750–766`. -/
theorem prepared_center_width_scales_from_ratio
    {Tag Tag' : Type} {m n k M N K : ℕ} {F : FlagSignature m k} {G : FlagSignature M K}
    {b : Space n} {c : Space N} (Q : RealPacketField Tag F n b) (R : RealPacketField Tag' G N c)
    (e : Fin m ↪o Fin M) (ν : FlagExponent m) (l : ℕ) (hl : 0 < l)
    (old : ℕ → Space (n+k)) (new : ℕ → Space (N+K))
    (ratio : Tendsto (fun a => R.monomial (exponentOfCoordinates M
      (extendScaleCoefficient e ((1 / (2 * (l : ℝ))) • exponentCoordinates m ν))) (new a) /
        preparedCenterRoot Q ν l (old a)) atTop (𝓝 1)) :
    Tendsto (fun a =>
      ∑ i, exponentCoordinates m ν i * (R.scale (new a) (e i) - Q.scale (old a) i)) atTop (𝓝 0) := by
  have logLimit := (Real.continuousAt_log one_ne_zero).tendsto.comp ratio
  rw [Real.log_one] at logLimit
  have scaled := logLimit.const_mul (-(2 * (l : ℝ)))
  rw [mul_zero] at scaled
  refine scaled.congr fun a => ?_
  dsimp only [Function.comp_apply]
  rw [center_width_ratio_exp Q R e ν l (old a) (new a), Real.log_exp]
  have h : (2 * (l : ℝ)) ≠ 0 := by positivity
  field_simp

#print axioms prepared_center_width_exponent_pos
#print axioms prepared_center_width_ratio_from_scales
#print axioms prepared_center_width_scales_from_ratio

end Hilbert16.CleanRoom.Route
