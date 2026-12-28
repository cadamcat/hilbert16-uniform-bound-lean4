import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartCoveredCases
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Coverage of the additive prefix data on every request -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise BigOperators

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A test of a request, read as a test of the request with ordinary room `O` and side-weight
floor `v`, when the ordinary values of its rooms lie in `O.larger` and its side weight reaches `v`. -/
private def chartRetarget {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (O : OrdinaryRoom n b) (v : ℝ) (hv : 0 < v) (hsw : v ≤ T.geometry.sideWeight)
    (hO : ∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ (T.geometry.room sign j).domain →
      z ∈ T.ordinary.domain ∧ T.ordinary.value z ∈ O.larger) :
    PacketTest F n b { R with ordinary := O, minimumSideWeight := v, minimumSideWeight_positive := hv } where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := hsw
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := fun sign j z hz _ => hO sign j z hz
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

private theorem chart_flagScales_eq (E : FlagChartExtension D) (x : ComplexSpace (n + k))
    {u : Fin m} (hu : u ∉ Set.range F.freeNode) :
    flagScales E x u = Complex.exp (nodeScaleLog E u x) := by
  have hfix := congrFun (flagScaleVector_fixed_local (F := F)
    (E.background (complexOrdinaryPart x)) (complexFreePart x)) u
  have hdep := flagScaleStep_dependent_local (F := F) (E.background (complexOrdinaryPart x))
    (complexFreePart x) (flagScaleVector F (E.background (complexOrdinaryPart x))
      (complexFreePart x)) hu
  unfold nodeScaleLog flagScales
  exact hfix.symm.trans hdep

private theorem chart_exp_neg_log {c : ℝ} (hc : 0 < c) :
    Complex.exp (-(Real.log c : ℂ)) = (c : ℂ)⁻¹ := by
  rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hc]

private theorem chart_shift_zero (E : FlagChartExtension D) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 ν x = Complex.exp (-∑ l : Fin m, (ν l : ℂ) * flagScales E x l) := by
  simp [flagShiftFrom]

private theorem chart_sum_smul (c : ℝ) (ν : Space m) (s : Fin m → ℂ) :
    ∑ l, ((c • ν) l : ℂ) * s l = (c : ℂ) * ∑ l, (ν l : ℂ) * s l := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

private theorem chart_sum_sub (ν μ : Space m) (s : Fin m → ℂ) :
    ∑ l, ((ν - μ) l : ℂ) * s l = ∑ l, (ν l : ℂ) * s l - ∑ l, (μ l : ℂ) * s l := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.sub_apply]
  push_cast
  ring

private theorem chart_slotBlock_decode (blk : Fin 6) (u : Fin m) :
    ((slotBlock blk u).val - 5) / m = blk.val ∧ ((slotBlock blk u).val - 5) % m = u.val := by
  have hm : 0 < m := u.pos
  have h5 : (slotBlock blk u).val - 5 = u.val + m * blk.val := by
    show 5 + blk.val * m + u.val - 5 = u.val + m * blk.val
    rw [mul_comm]
    omega
  rw [h5]
  exact ⟨by rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt u.isLt, zero_add],
    by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]⟩

private theorem chart_slotBlock_not_lt (blk : Fin 6) (u : Fin m) : ¬ (slotBlock blk u).val < 5 := by
  show ¬ (5 + blk.val * m + u.val < 5)
  omega

private theorem chart_exponent_slotBlock (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (blk : Fin 6) (u : Fin m) :
    additiveGeomExponent hmodel X G (slotBlock blk u) =
      additiveGeomBlockExp hmodel X G blk.val u := by
  obtain ⟨h1, h2⟩ := chart_slotBlock_decode blk u
  unfold additiveGeomExponent
  rw [dif_neg (chart_slotBlock_not_lt blk u)]
  dsimp only
  rw [h1]
  congr 1
  exact Fin.ext h2

private theorem chart_factor_slotBlock (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (blk : Fin 6) (u : Fin m) :
    additiveGeomFactor hmodel X G (slotBlock blk u) =
      additiveGeomBlockFactor hmodel X G blk.val u := by
  obtain ⟨h1, h2⟩ := chart_slotBlock_decode blk u
  unfold additiveGeomFactor
  rw [dif_neg (chart_slotBlock_not_lt blk u)]
  dsimp only
  rw [h1]
  congr 1
  exact Fin.ext h2

private theorem chart_exponent_slotScalar (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m))
    (ht : t.val < 5) :
    additiveGeomExponent hmodel X G t = additiveGeomScalarExp hmodel X G t.val := by
  unfold additiveGeomExponent
  rw [dif_pos ht]

private theorem chart_factor_slotScalar (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m))
    (ht : t.val < 5) :
    additiveGeomFactor hmodel X G t = additiveGeomScalarFactor hmodel X G t.val := by
  unfold additiveGeomFactor
  rw [dif_pos ht]

private theorem chart_argument_apply (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m))
    (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument t x =
      flagShiftFrom (additiveChartExtension G) 0 (additiveGeomExponent hmodel X G t) x *
        additiveGeomFactor hmodel X G t (complexOrdinaryPart x) := rfl

private theorem chart_argument_slotHQ (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument (slotHQ m) x =
      Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G x) := by
  have e : additiveGeomExponent hmodel X G (slotHQ m) =
      (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := by
    rw [chart_exponent_slotScalar hmodel X G (slotHQ m) (by simp [slotHQ])]
    rfl
  have f : ∀ w, additiveGeomFactor hmodel X G (slotHQ m) w = Complex.exp
      (-(1 / (X.denominator : ℂ)) * ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
        (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G))) := by
    intro w
    rw [chart_factor_slotScalar hmodel X G (slotHQ m) (by simp [slotHQ])]
    rfl
  rw [chart_argument_apply, e, f, chart_shift_zero, chart_sum_smul, ← Complex.exp_add]
  congr 1
  unfold outerLeadLog nodeScaleLog
  push_cast
  ring

private theorem chart_argument_slotRho (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) :
    (additiveGeomPresentation hmodel X G).argument (slotRho m) x =
      Complex.exp ((1 / (X.denominator : ℂ)) *
        (innerLeadLog G r0 x - outerLeadLog hmodel G x)) := by
  have e4 : additiveGeomScalarExp hmodel X G 4 =
      (1 / (X.denominator : ℝ)) •
        (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) := by
    simp only [additiveGeomScalarExp, hc]
  have e : additiveGeomExponent hmodel X G (slotRho m) =
      (1 / (X.denominator : ℝ)) •
        (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) := by
    rw [chart_exponent_slotScalar hmodel X G (slotRho m) (by simp [slotRho])]
    exact e4
  have f4 : ∀ w, additiveGeomScalarFactor hmodel X G 4 w = Complex.exp
      ((1 / (X.denominator : ℂ)) * ((((Real.log ((G.primary r0).coefficient
        (primaryLead (G.primary r0))) - Real.log (additiveOuterLeadCoeff hmodel G) : ℝ)) : ℂ) +
        (additiveChartExtension G).background w (primaryLead (G.primary r0)) -
        (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G))) := by
    intro w
    simp only [additiveGeomScalarFactor, hc]
  have f : ∀ w, additiveGeomFactor hmodel X G (slotRho m) w = Complex.exp
      ((1 / (X.denominator : ℂ)) * ((((Real.log ((G.primary r0).coefficient
        (primaryLead (G.primary r0))) - Real.log (additiveOuterLeadCoeff hmodel G) : ℝ)) : ℂ) +
        (additiveChartExtension G).background w (primaryLead (G.primary r0)) -
        (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G))) := by
    intro w
    rw [chart_factor_slotScalar hmodel X G (slotRho m) (by simp [slotRho])]
    exact f4 w
  rw [chart_argument_apply, e, f, chart_shift_zero, chart_sum_smul, chart_sum_sub,
    ← Complex.exp_add]
  congr 1
  simp only [innerLeadLog, outerLeadLog, nodeScaleLog]
  push_cast
  ring

private theorem chart_argument_slotZl (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) :
    (additiveGeomPresentation hmodel X G).argument (slotZlInv m) x =
      Complex.exp (-innerLeadLog G r0 x) := by
  have hA1 : 0 < (G.primary r0).coefficient (primaryLead (G.primary r0)) :=
    (Classical.choose_spec (G.primary r0).positive_leading).1
  have e3 : additiveGeomScalarExp hmodel X G 3 =
      F.coefficient (primaryLead (G.primary r0)) := by
    simp only [additiveGeomScalarExp, hc]
  have e : additiveGeomExponent hmodel X G (slotZlInv m) =
      F.coefficient (primaryLead (G.primary r0)) := by
    rw [chart_exponent_slotScalar hmodel X G (slotZlInv m) (by simp [slotZlInv])]
    exact e3
  have f3 : ∀ w, additiveGeomScalarFactor hmodel X G 3 w =
      Complex.exp (-(additiveChartExtension G).background w (primaryLead (G.primary r0))) /
        ((G.primary r0).coefficient (primaryLead (G.primary r0)) : ℂ) := by
    intro w
    simp only [additiveGeomScalarFactor, hc]
  have f : ∀ w, additiveGeomFactor hmodel X G (slotZlInv m) w =
      Complex.exp (-(additiveChartExtension G).background w (primaryLead (G.primary r0))) /
        ((G.primary r0).coefficient (primaryLead (G.primary r0)) : ℂ) := by
    intro w
    rw [chart_factor_slotScalar hmodel X G (slotZlInv m) (by simp [slotZlInv])]
    exact f3 w
  rw [chart_argument_apply, e, f, chart_shift_zero]
  simp only [innerLeadLog, nodeScaleLog, neg_add, Complex.exp_add]
  rw [chart_exp_neg_log hA1]
  ring

private theorem chart_argument_slotBlock2 (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) (u : Fin m)
    (hlu : primaryLead (G.primary r0) < u) (hcu : (G.primary r0).coefficient u ≠ 0) :
    (additiveGeomPresentation hmodel X G).argument (slotBlock 2 u) x =
      Complex.exp (nodeScaleLog (additiveChartExtension G) u x -
        nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x) := by
  have h : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 := ⟨hlu, hcu⟩
  have e : additiveGeomExponent hmodel X G (slotBlock 2 u) =
      F.coefficient (primaryLead (G.primary r0)) - F.coefficient u := by
    rw [chart_exponent_slotBlock]
    show additiveGeomBlockExp hmodel X G 2 u = _
    unfold additiveGeomBlockExp
    simp only [↓reduceIte, if_neg (by norm_num : ¬ (2 : ℕ) = 0), if_neg (by norm_num : ¬ (2 : ℕ) = 1),
      if_pos (rfl : (2 : ℕ) = 2), hc, if_pos h]
  have f : ∀ w, additiveGeomFactor hmodel X G (slotBlock 2 u) w =
      Complex.exp ((additiveChartExtension G).background w u -
        (additiveChartExtension G).background w (primaryLead (G.primary r0))) := by
    intro w
    rw [chart_factor_slotBlock]
    show additiveGeomBlockFactor hmodel X G 2 u w = _
    unfold additiveGeomBlockFactor
    simp only [↓reduceIte, if_neg (by norm_num : ¬ (2 : ℕ) = 0), if_neg (by norm_num : ¬ (2 : ℕ) = 1),
      if_pos (rfl : (2 : ℕ) = 2), hc, if_pos h]
  rw [chart_argument_apply, e, f, chart_shift_zero, chart_sum_sub, ← Complex.exp_add]
  congr 1
  unfold nodeScaleLog
  ring

/-- Every small argument at its actual value. -/
private def chartGeomPoint (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    (Fin (5 + 6 * m) → ℂ) × ComplexSpace n :=
  (fun t => (additiveGeomPresentation hmodel X G).argument t x, complexOrdinaryPart x)

private theorem chart_exp_div_cancel {A : ℂ} (hA : A ≠ 0) (e f : ℂ) (h : e * f = 1) :
    A * e * (f / A) = 1 := by
  calc A * e * (f / A) = (e * f) * (A * A⁻¹) := by ring
    _ = 1 := by rw [h, mul_inv_cancel₀ hA, mul_one]

/-- At the geometric point of a primary inner clock, `1 + Θ_q` is the inner clock divided by
its leading term. -/
private theorem chart_one_add_thetaInner (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) :
    1 + additiveThetaInner G (chartGeomPoint hmodel X G x) =
      chartClock0Val G x * Complex.exp (-innerLeadLog G r0 x) := by
  have hA1 : 0 < (G.primary r0).coefficient (primaryLead (G.primary r0)) :=
    (Classical.choose_spec (G.primary r0).positive_leading).1
  have hbelow : ∀ j, j < primaryLead (G.primary r0) → (G.primary r0).coefficient j = 0 :=
    (Classical.choose_spec (G.primary r0).positive_leading).2
  have hA1c : ((G.primary r0).coefficient (primaryLead (G.primary r0)) : ℂ) ≠ 0 := by
    exact_mod_cast hA1.ne'
  have hILL : Complex.exp (-innerLeadLog G r0 x) =
      Complex.exp (-nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x) /
        ((G.primary r0).coefficient (primaryLead (G.primary r0)) : ℂ) := by
    simp only [innerLeadLog, neg_add, Complex.exp_add]
    rw [chart_exp_neg_log hA1]
    ring
  have hscale : ∀ u : Fin m, (G.primary r0).coefficient u ≠ 0 →
      flagScales (additiveChartExtension G) x u =
        Complex.exp (nodeScaleLog (additiveChartExtension G) u x) := fun u hu =>
    chart_flagScales_eq (additiveChartExtension G) x ((G.primary r0).primary_logs u hu)
  have hterm : ∀ u : Fin m,
      ((G.primary r0).coefficient u : ℂ) * flagScales (additiveChartExtension G) x u *
          Complex.exp (-innerLeadLog G r0 x) =
        (if u = primaryLead (G.primary r0) then 1 else 0) +
          (if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
            (((G.primary r0).coefficient u /
              (G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ) *
              Complex.exp (nodeScaleLog (additiveChartExtension G) u x -
                nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x)
          else 0) := by
    intro u
    rw [hILL]
    by_cases hcu : (G.primary r0).coefficient u = 0
    · have hne : u ≠ primaryLead (G.primary r0) := by
        intro h
        rw [h] at hcu
        exact hA1.ne' hcu
      rw [if_neg hne,
        if_neg (show ¬ (primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0) from
          fun h => h.2 hcu), hcu]
      simp
    · rcases lt_trichotomy u (primaryLead (G.primary r0)) with hlt | heq | hgt
      · exact absurd (hbelow u hlt) hcu
      · subst heq
        simp only [lt_irrefl, false_and, ↓reduceIte, add_zero]
        rw [hscale _ hcu]
        have hN : Complex.exp (nodeScaleLog (additiveChartExtension G)
              (primaryLead (G.primary r0)) x) *
            Complex.exp (-nodeScaleLog (additiveChartExtension G)
              (primaryLead (G.primary r0)) x) = 1 := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        exact chart_exp_div_cancel hA1c _ _ hN
      · rw [if_neg (show u ≠ primaryLead (G.primary r0) from hgt.ne'),
          if_pos (show primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 from
            ⟨hgt, hcu⟩),
          zero_add, hscale u hcu, Complex.exp_sub, Complex.exp_neg]
        push_cast
        ring
  have hLHS : additiveThetaInner G (chartGeomPoint hmodel X G x) =
      (∑ u : Fin m, if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
          (((G.primary r0).coefficient u /
            (G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ) *
            (additiveGeomPresentation hmodel X G).argument (slotBlock 2 u) x
        else 0) +
        chartClock0Ord G (complexOrdinaryPart x) *
          (additiveGeomPresentation hmodel X G).argument (slotZlInv m) x := by
    unfold additiveThetaInner chartGeomPoint
    rw [hc]
  have hRHS : chartClock0Val G x =
      (∑ u : Fin m, (((G.primary r0).coefficient u : ℝ) : ℂ) *
        flagScales (additiveChartExtension G) x u) +
        chartClock0Ord G (complexOrdinaryPart x) := by
    rw [chartClock0Val_eq_sum]
    simp only [hc, clockCoefficients_local]
  have hL2 : (∑ u : Fin m, if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
          (((G.primary r0).coefficient u /
            (G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ) *
            (additiveGeomPresentation hmodel X G).argument (slotBlock 2 u) x
        else 0) =
      ∑ u : Fin m, if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
          (((G.primary r0).coefficient u /
            (G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ) *
            Complex.exp (nodeScaleLog (additiveChartExtension G) u x -
              nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x)
        else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0
    · rw [if_pos h, if_pos h, chart_argument_slotBlock2 hmodel X G x hc u h.1 h.2]
    · rw [if_neg h, if_neg h]
  have hsumR : (∑ u : Fin m, (((G.primary r0).coefficient u : ℝ) : ℂ) *
        flagScales (additiveChartExtension G) x u) * Complex.exp (-innerLeadLog G r0 x) =
      1 + ∑ u : Fin m, if primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0 then
          (((G.primary r0).coefficient u /
            (G.primary r0).coefficient (primaryLead (G.primary r0)) : ℝ) : ℂ) *
            Complex.exp (nodeScaleLog (additiveChartExtension G) u x -
              nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x)
        else 0 := by
    rw [Finset.sum_mul]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hLHS, hRHS, chart_argument_slotZl hmodel X G x hc, hL2]
  linear_combination -hsumR

private theorem chart_flagFirstIndex_ge {ν : Space m} {j : ℕ} (hj : j ≤ m)
    (hzero : ∀ l : Fin m, l.val < j → ν l = 0) : j ≤ flagFirstIndex ν := by
  classical
  by_contra hlt
  have hltj : flagFirstIndex ν < j := Nat.lt_of_not_ge hlt
  unfold flagFirstIndex at hltj
  by_cases hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0
  · rw [dif_pos hex] at hltj
    obtain ⟨hlm, hne⟩ := Nat.find_spec hex
    exact hne (hzero ⟨Nat.find hex, hlm⟩ hltj)
  · rw [dif_neg hex] at hltj
    omega

private theorem chart_pointAt_argument {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (t : Fin P.count) (x : ComplexSpace (n + k)) (h : ¬ P.Early j t) :
    (P.pointAt j x).1 t = P.argument t x := by
  classical
  unfold FlagPresentation.pointAt
  simp [h]

private theorem chart_slotHQ_not_early (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {j : ℕ}
    (hj : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :
    ¬ (additiveGeomPresentation hmodel X G).Early j (slotHQ m) := by
  intro hE
  have hd : 0 < (1 / (X.denominator : ℝ)) :=
    one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  have he : additiveGeomExponent hmodel X G (slotHQ m) =
      (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := by
    rw [chart_exponent_slotScalar hmodel X G (slotHQ m) (by simp [slotHQ])]
    rfl
  have hidx := (smul_pos_of_pos_local hd (outerLead_coeff_pos_local hmodel G).1).2
  change flagFirstIndex (additiveGeomExponent hmodel X G (slotHQ m)) < j at hE
  rw [he, hidx] at hE
  omega

private theorem chart_slotRho_not_early (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {j : ℕ}
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hj : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0)))) :
    ¬ (additiveGeomPresentation hmodel X G).Early j (slotRho m) := by
  intro hE
  have hd : 0 < (1 / (X.denominator : ℝ)) :=
    one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  have he4 : additiveGeomScalarExp hmodel X G 4 =
      (1 / (X.denominator : ℝ)) • (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) := by
    simp only [additiveGeomScalarExp, hc]
  have he : additiveGeomExponent hmodel X G (slotRho m) =
      (1 / (X.denominator : ℝ)) • (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) := by
    rw [chart_exponent_slotScalar hmodel X G (slotRho m) (by simp [slotRho])]
    exact he4
  have hidx := (smul_pos_of_pos_local hd (inner_retirement_order_local hmodel G hc).2.1).2
  change flagFirstIndex (additiveGeomExponent hmodel X G (slotRho m)) < j at hE
  rw [he, hidx] at hE
  omega

private theorem chart_slotZl_not_early (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {j : ℕ}
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hj : j ≤ (primaryLead (G.primary r0)).val) :
    ¬ (additiveGeomPresentation hmodel X G).Early j (slotZlInv m) := by
  intro hE
  have he3 : additiveGeomScalarExp hmodel X G 3 =
      F.coefficient (primaryLead (G.primary r0)) := by
    simp only [additiveGeomScalarExp, hc]
  have he : additiveGeomExponent hmodel X G (slotZlInv m) =
      F.coefficient (primaryLead (G.primary r0)) := by
    rw [chart_exponent_slotScalar hmodel X G (slotZlInv m) (by simp [slotZlInv])]
    exact he3
  have hgt : (primaryLead (G.primary r0)).val <
      flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) :=
    (dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))).2
  change flagFirstIndex (additiveGeomExponent hmodel X G (slotZlInv m)) < j at hE
  rw [he] at hE
  omega

private theorem chart_rowDiff_zero_low (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (u v : Fin m)
    (hlu : primaryLead (G.primary r0) < u)
    (hv : v.val ≤ (primaryLead (G.primary r0)).val) :
    (F.coefficient (primaryLead (G.primary r0)) - F.coefficient u) v = 0 := by
  have hFl : F.coefficient (primaryLead (G.primary r0)) v = 0 :=
    flagFirstIndex_zero_of_lt_local v.isLt
      (lt_of_le_of_lt hv
        (dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))).2)
  have hFu : F.coefficient u v = 0 :=
    F.triangular u v (Fin.le_iff_val_le_val.mpr (le_of_lt (lt_of_le_of_lt hv hlu)))
  simp [Pi.sub_apply, hFl, hFu]

private theorem chart_slotBlock2_not_early (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {j : ℕ}
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hj : j ≤ (primaryLead (G.primary r0)).val) (u : Fin m)
    (h : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0) :
    ¬ (additiveGeomPresentation hmodel X G).Early j (slotBlock 2 u) := by
  intro hE
  have hexp : additiveGeomExponent hmodel X G (slotBlock 2 u) =
      F.coefficient (primaryLead (G.primary r0)) - F.coefficient u := by
    rw [chart_exponent_slotBlock]
    show additiveGeomBlockExp hmodel X G 2 u = _
    unfold additiveGeomBlockExp
    simp only [↓reduceIte, if_neg (by norm_num : ¬ (2 : ℕ) = 0),
      if_neg (by norm_num : ¬ (2 : ℕ) = 1), if_pos (rfl : (2 : ℕ) = 2), hc, if_pos h]
  have hge : j ≤ flagFirstIndex
      (F.coefficient (primaryLead (G.primary r0)) - F.coefficient u) := by
    refine chart_flagFirstIndex_ge (j := j)
      (le_of_lt (lt_of_le_of_lt hj (primaryLead (G.primary r0)).isLt)) ?_
    intro v hv
    exact chart_rowDiff_zero_low G u v h.1 (le_of_lt (lt_of_lt_of_le hv hj))
  change flagFirstIndex (additiveGeomExponent hmodel X G (slotBlock 2 u)) < j at hE
  rw [hexp] at hE
  omega

private theorem chart_thetaInner_pointAt (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k))
    {j : ℕ} {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hj : j ≤ (primaryLead (G.primary r0)).val) :
    additiveThetaInner G ((additiveGeomPresentation hmodel X G).pointAt j x) =
      additiveThetaInner G (chartGeomPoint hmodel X G x) := by
  classical
  let P := additiveGeomPresentation hmodel X G
  let l := primaryLead (G.primary r0)
  unfold additiveThetaInner
  rw [hc]
  dsimp only
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : l < u ∧ (G.primary r0).coefficient u ≠ 0
    · have hne : ¬ P.Early j (slotBlock 2 u) := chart_slotBlock2_not_early hmodel X G hc hj u hu
      rw [if_pos hu, if_pos hu, chart_pointAt_argument P j (slotBlock 2 u) x hne]
      simp [chartGeomPoint, P]
    · rw [if_neg hu, if_neg hu]
  · have hne : ¬ P.Early j (slotZlInv m) := chart_slotZl_not_early hmodel X G hc hj
    rw [chart_pointAt_argument P j (slotZlInv m) x hne]
    unfold FlagPresentation.pointAt chartGeomPoint
    rfl

private theorem chart_unit_norm {α : ℝ} {θ : ℂ} (hθ : ‖θ‖ < 1 / 2) :
    ‖unitPower α θ‖ = Real.exp (α * Real.log ‖1 + θ‖) := by
  unfold unitPower
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re]
  simp

private theorem chart_exp_scale_norm (c : ℝ) (z : ℂ) :
    ‖Complex.exp ((c : ℂ) * z)‖ = Real.exp (c * z.re) := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  simp

private theorem chart_margin_lt {q θ : ℂ} (hq : 0 < ‖q‖) (hθ : ‖θ‖ < 1 / 16)
    {lhs : ℝ} (heq : lhs = ‖q‖ / ‖1 + θ‖) : lhs < 16 * ‖q‖ := by
  have hlow : 15 / 16 < ‖1 + θ‖ := by
    have htri : 1 - ‖θ‖ ≤ ‖1 + θ‖ := by
      have h := norm_add_le (1 + θ) (-θ)
      simp only [add_neg_cancel_right, norm_neg, norm_one] at h
      linarith
    linarith
  have hpos : 0 < ‖1 + θ‖ := by linarith
  have hinv : 1 / ‖1 + θ‖ < 16 / 15 := by
    calc
      1 / ‖1 + θ‖ < 1 / (15 / 16) :=
        (one_div_lt_one_div hpos (by norm_num : (0 : ℝ) < 15 / 16)).mpr hlow
      _ = 16 / 15 := by norm_num
  have hstep : ‖q‖ / ‖1 + θ‖ < ‖q‖ * (16 / 15) := by
    rw [div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left hinv hq
  have hcoef : ‖q‖ * (16 / 15) < 16 * ‖q‖ := by
    have : (16 / 15 : ℝ) < 16 := by norm_num
    simpa [mul_comm] using mul_lt_mul_of_pos_left this hq
  linarith

private theorem chart_smallArgs_zero_ordinary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) :
    additiveSmallArgs hmodel X G y 0 =
      chargePower X.denominator 1 (chartClock0Ord G y.2) * y.1 (slotHQ m) *
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y) := by
  classical
  unfold additiveSmallArgs
  simp only [hc]
  rfl

private theorem chart_smallArgs_zero_primary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) :
    additiveSmallArgs hmodel X G y 0 =
      y.1 (slotRho m) * unitPower (1 / (X.denominator : ℝ)) (additiveThetaInner G y) *
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y) := by
  classical
  unfold additiveSmallArgs
  simp only [hc]
  rfl

private theorem chart_chargePower_one (d : ℕ) (hd : 0 < d) (q : ℂ) :
    chargePower d 1 q = q ^ ((1 / (d : ℝ) : ℝ) : ℂ) := by
  unfold chargePower
  congr 1
  push_cast
  ring

private theorem chart_ordinary_ratio (d : ℕ) (hd : 0 < d) {q hQ θ : ℂ} (hq : q ≠ 0)
    (hθ : ‖θ‖ < 1 / 2) {L : ℂ} (hhQ : hQ = Complex.exp (-((1 / (d : ℝ) : ℝ) : ℂ) * L)) :
    ‖q ^ ((1 / (d : ℝ) : ℝ) : ℂ) * hQ * unitPower (-1 / (d : ℝ)) θ‖ ^ d * Real.exp L.re =
      ‖q‖ / ‖1 + θ‖ := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hθpos : 0 < ‖1 + θ‖ := by
    have htri : 1 - ‖θ‖ ≤ ‖1 + θ‖ := by
      have h := norm_add_le (1 + θ) (-θ)
      simp only [add_neg_cancel_right, norm_neg, norm_one] at h
      linarith
    linarith
  have hexp : ‖Complex.exp (-((1 / (d : ℝ) : ℝ) : ℂ) * L)‖ =
      Real.exp (-(1 / (d : ℝ)) * L.re) := by
    have hneg : -((1 / (d : ℝ) : ℝ) : ℂ) * L = (((-(1 / (d : ℝ))) : ℝ) : ℂ) * L := by
      push_cast
      ring
    rw [hneg]
    exact chart_exp_scale_norm (-(1 / (d : ℝ))) L
  have hζ : ‖q ^ ((1 / (d : ℝ) : ℝ) : ℂ) * hQ * unitPower (-1 / (d : ℝ)) θ‖ =
      Real.exp ((1 / (d : ℝ)) * Real.log ‖q‖ - (1 / (d : ℝ)) * L.re -
        (1 / (d : ℝ)) * Real.log ‖1 + θ‖) := by
    rw [norm_mul, norm_mul, Complex.norm_cpow_real, hhQ, hexp, chart_unit_norm hθ,
      Real.rpow_def_of_pos hqpos, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring_nf
  rw [hζ, ← Real.exp_nat_mul]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hscale : (d : ℝ) * ((1 / (d : ℝ)) * Real.log ‖q‖ - (1 / (d : ℝ)) * L.re -
      (1 / (d : ℝ)) * Real.log ‖1 + θ‖) =
      Real.log ‖q‖ - L.re - Real.log ‖1 + θ‖ := by
    field_simp [hd0]
  rw [hscale, ← Real.exp_add]
  have hadd : Real.log ‖q‖ - L.re - Real.log ‖1 + θ‖ + L.re =
      Real.log ‖q‖ - Real.log ‖1 + θ‖ := by ring
  rw [hadd, Real.exp_sub, Real.exp_log hqpos, Real.exp_log hθpos]

private theorem chart_primary_ratio (d : ℕ) (hd : 0 < d) {ρ θq θQ : ℂ}
    (hθq : ‖θq‖ < 1 / 2) (hθQ : ‖θQ‖ < 1 / 2) {Li Lo : ℂ}
    (hρ : ρ = Complex.exp (((1 / (d : ℝ) : ℝ) : ℂ) * (Li - Lo))) :
    ‖ρ * unitPower (1 / (d : ℝ)) θq * unitPower (-1 / (d : ℝ)) θQ‖ ^ d * Real.exp Lo.re =
      Real.exp Li.re * ‖1 + θq‖ / ‖1 + θQ‖ := by
  have hqpos : 0 < ‖1 + θq‖ := by
    have htri : 1 - ‖θq‖ ≤ ‖1 + θq‖ := by
      have h := norm_add_le (1 + θq) (-θq)
      simp only [add_neg_cancel_right, norm_neg, norm_one] at h
      linarith
    linarith
  have hQpos : 0 < ‖1 + θQ‖ := by
    have htri : 1 - ‖θQ‖ ≤ ‖1 + θQ‖ := by
      have h := norm_add_le (1 + θQ) (-θQ)
      simp only [add_neg_cancel_right, norm_neg, norm_one] at h
      linarith
    linarith
  have hζ : ‖ρ * unitPower (1 / (d : ℝ)) θq * unitPower (-1 / (d : ℝ)) θQ‖ =
      Real.exp ((1 / (d : ℝ)) * (Li.re - Lo.re) + (1 / (d : ℝ)) * Real.log ‖1 + θq‖ -
        (1 / (d : ℝ)) * Real.log ‖1 + θQ‖) := by
    rw [norm_mul, norm_mul, hρ, chart_exp_scale_norm, chart_unit_norm hθq, chart_unit_norm hθQ,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [Complex.sub_re]
    ring
  rw [hζ, ← Real.exp_nat_mul]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hscale : (d : ℝ) * ((1 / (d : ℝ)) * (Li.re - Lo.re) + (1 / (d : ℝ)) * Real.log ‖1 + θq‖ -
      (1 / (d : ℝ)) * Real.log ‖1 + θQ‖) =
      Li.re - Lo.re + Real.log ‖1 + θq‖ - Real.log ‖1 + θQ‖ := by
    field_simp [hd0]
  rw [hscale, ← Real.exp_add]
  have hadd : Li.re - Lo.re + Real.log ‖1 + θq‖ - Real.log ‖1 + θQ‖ + Lo.re =
      Li.re + Real.log ‖1 + θq‖ - Real.log ‖1 + θQ‖ := by ring
  rw [hadd, Real.exp_sub, Real.exp_add, Real.exp_log hqpos, Real.exp_log hQpos]

/-- On a fringe band, membership of the evaluation point in the geometric room already gives the
ratio margin, with no chart comparison. -/
private theorem chart_ratioMargin_of_extract (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (j : ℕ)
    (x : ComplexSpace (n + k)) (hfr : additiveFringeBand hmodel G j)
    (hx : x ∈ (additiveGeomPresentation hmodel X G).extractDomain j) :
    additiveRatioMargin hmodel X G j x := by
  let P := additiveGeomPresentation hmodel X G
  have hord : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G := hx.1
  have hy : P.pointAt j x ∈ P.room := hx.2
  have hθQ : ‖additiveThetaQ hmodel G (P.pointAt j x)‖ < 1 / 16 := hy.2.1
  have hθq : ‖additiveThetaInner G (P.pointAt j x)‖ < 1 / 16 := hy.2.2.1
  have htarget := additiveGeomOrdDomain_subset_target X G hord
  unfold additiveRatioMargin
  cases hc : G.clockExpression 0 with
  | ordinary v =>
      have hre : 0 < (chartClock0Ord G (complexOrdinaryPart x)).re := by
        have hmatch := htarget.2.2.2.2
        rw [hc] at hmatch
        have hvpos := (ordinary_innerClock_mem_innerRoom X G hc D.ordinary_contains).2.1
        have := X.threshold_large
        linarith [hmatch.1]
      have hqne : chartClock0Ord G (complexOrdinaryPart x) ≠ 0 :=
        fun h => hre.ne' (by simp [h])
      have hfrj : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
        simpa [additiveFringeBand, hc] using hfr
      have hslot : (P.pointAt j x).1 (slotHQ m) = P.argument (slotHQ m) x :=
        chart_pointAt_argument P j (slotHQ m) x (chart_slotHQ_not_early hmodel X G hfrj)
      have hhQ : (P.pointAt j x).1 (slotHQ m) =
          Complex.exp (-((1 / (X.denominator : ℝ) : ℝ) : ℂ) * outerLeadLog hmodel G x) := by
        rw [hslot, chart_argument_slotHQ]
        congr 1
        rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
      have hargs := chart_smallArgs_zero_ordinary hmodel X G hc (P.pointAt j x)
      rw [hargs, chart_chargePower_one X.denominator X.denominator_pos,
        chartClock0Val_ordinary G hc x]
      have hθhalf : ‖additiveThetaQ hmodel G (P.pointAt j x)‖ < 1 / 2 := by linarith
      have heq := chart_ordinary_ratio X.denominator X.denominator_pos hqne hθhalf hhQ
      have hqpos : 0 < ‖chartClock0Ord G (complexOrdinaryPart x)‖ :=
        norm_pos_iff.mpr hqne
      exact chart_margin_lt hqpos hθQ heq
  | primary r0 =>
      have hfrj : j ≤ min (primaryLead (G.primary r0)).val
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r0)))) := by
        simpa [additiveFringeBand, hc] using hfr
      have hjl : j ≤ (primaryLead (G.primary r0)).val := hfrj.trans (min_le_left _ _)
      have hjr : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) := hfrj.trans (min_le_right _ _)
      have hslot : (P.pointAt j x).1 (slotRho m) = P.argument (slotRho m) x :=
        chart_pointAt_argument P j (slotRho m) x (chart_slotRho_not_early hmodel X G hc hjr)
      have hρ : (P.pointAt j x).1 (slotRho m) =
          Complex.exp (((1 / (X.denominator : ℝ) : ℝ) : ℂ) *
            (innerLeadLog G r0 x - outerLeadLog hmodel G x)) := by
        rw [hslot, chart_argument_slotRho hmodel X G x hc]
        congr 1
        rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
      have hθeq := chart_thetaInner_pointAt hmodel X G x hc hjl
      have hone := chart_one_add_thetaInner hmodel X G x hc
      have hq : chartClock0Val G x =
          (1 + additiveThetaInner G (P.pointAt j x)) *
            Complex.exp (innerLeadLog G r0 x) := by
        have hmul := congrArg (fun z => z * Complex.exp (innerLeadLog G r0 x)) hone
        rw [← hθeq] at hmul
        simpa [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one] using
          hmul.symm
      have hargs := chart_smallArgs_zero_primary hmodel X G hc (P.pointAt j x)
      have hθqhalf : ‖additiveThetaInner G (P.pointAt j x)‖ < 1 / 2 := by linarith
      have hθQhalf : ‖additiveThetaQ hmodel G (P.pointAt j x)‖ < 1 / 2 := by linarith
      rw [hargs]
      have heq := chart_primary_ratio X.denominator X.denominator_pos hθqhalf hθQhalf hρ
      have hnormq : ‖chartClock0Val G x‖ =
          ‖1 + additiveThetaInner G (P.pointAt j x)‖ * Real.exp (innerLeadLog G r0 x).re := by
        rw [hq, norm_mul, Complex.norm_exp]
      have hqpos : 0 < ‖chartClock0Val G x‖ := by
        have hden : 0 < ‖1 + additiveThetaInner G (P.pointAt j x)‖ := by
          have htri : 1 - ‖additiveThetaInner G (P.pointAt j x)‖ ≤
              ‖1 + additiveThetaInner G (P.pointAt j x)‖ := by
            have h := norm_add_le (1 + additiveThetaInner G (P.pointAt j x))
              (-additiveThetaInner G (P.pointAt j x))
            simp only [add_neg_cancel_right, norm_neg, norm_one] at h
            linarith
          linarith
        rw [hnormq]
        exact mul_pos hden (Real.exp_pos _)
      have hquot : Real.exp (innerLeadLog G r0 x).re *
          ‖1 + additiveThetaInner G (P.pointAt j x)‖ / ‖1 + additiveThetaQ hmodel G (P.pointAt j x)‖ =
          ‖chartClock0Val G x‖ / ‖1 + additiveThetaQ hmodel G (P.pointAt j x)‖ := by
        rw [hnormq]
        ring
      rw [hquot] at heq
      exact chart_margin_lt hqpos hθQ heq

/-- The chart coverage of the additive prefix data on the controlled families of every request
inside a given one, with rooms
in the plan room of that request and side weight at least its plan's.
Source: `04-calculus.tex:46–50,90–158`; `06-additive.tex:1588–1748`. -/
theorem additivePrefix_coverage_chart (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) :
    ChartCoverageAll
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) := by
  let pd := additivePrefixData_mk hmodel X G word
  let J := additivePrefixJet hmodel X G word pd
  let hm := additiveMap_nodes_pos hmodel G
  let plan := additivePrefixPlan hmodel X G word pd
  let B := additiveBoxRoom X (additiveChartData G) ∩
    Metric.ball (complexify b) (additiveOrdRadius X G)
  refine ⟨B, (isOpen_additiveBoxRoom X (additiveChartData G)).inter Metric.isOpen_ball,
    ⟨germ_mem_additiveBoxRoom X (additiveChartData G),
      Metric.mem_ball_self (additiveOrdRadius_pos X G)⟩,
    0, fun R => ?_⟩
  let P_init := buildInitialPlan_local (J.toCore hm) R
  have hsw_ge : additivePrefixSideWeight hmodel X G word P_init.working ≤
      (plan R).working.minimumSideWeight :=
    le_max_right _ _
  obtain ⟨_, hw_pres, hw_outer, hw_charge, hw_dep, hw_inner⟩ :=
    additivePrefixSideWeight_bounds hmodel X G word P_init.working hsw_ge
  refine ⟨(plan R).working.minimumSideWeight, ?_⟩
  intro O hOin hfit R' _hl hu_uses _hder _hjet ι Tf hrooms hpre hw_family
  have hwpos : 0 < (plan R).working.minimumSideWeight :=
    (plan R).working.minimumSideWeight_positive
  let W : PacketRequest m n k b :=
    { R' with ordinary := O, minimumSideWeight := (plan R).working.minimumSideWeight, minimumSideWeight_positive := hwpos }
  let hT : ∀ i : ι, PacketTest F n b W := fun i =>
    chartRetarget (Tf.test i) O _ hwpos (hw_family i)
      (fun sign j z hz => hpre i sign j hz)
  have hord_ball : ∀ (T : PacketTest F n b W) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ (T.geometry.room sign j).domain →
      T.ordinary.value z ∈ Metric.ball (complexify b) (additiveOrdRadius X G) :=
    fun T sign j z hz => (hOin (T.room_ordinary_range hz).2).2
  have hord_box : ∀ (T : PacketTest F n b W) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ (T.geometry.room sign j).domain →
      T.ordinary.value z ∈ additiveBoxRoom X (additiveChartData G) :=
    fun T sign j z hz => (hOin (T.room_ordinary_range hz).2).1
  have hord_target : ∀ (T : PacketTest F n b W) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ (T.geometry.room sign j).domain →
      T.ordinary.value z ∈ additiveOrdTarget X G := by
    intro T sign j z hz
    have hb_in := hord_ball T sign j z hz
    apply additiveGeomOrdDomain_subset_target X G
    unfold additiveGeomOrdDomain
    rw [Metric.mem_ball] at hb_in ⊢
    linarith [additiveOrdRadius_pos X G]
  let M := Tf.commonBound
  let p := max Tf.bufferBound Tf.polylogBound
  let ε := Tf.geometry_error
  obtain ⟨H_pres, hH_pres, hpres⟩ := additiveGeomPresentation_coverage hmodel X G W
    hord_ball hw_pres M p ε
  obtain ⟨H_cent, hH_cent, hcent⟩ := centralClockRoom_coverage hmodel X G W
    hord_target hw_outer hw_charge (fun r0 hc => (hw_inner r0 hc).1) M p ε
  let H_rat : RateThreshold m := ⟨[]⟩
  have hrat : ∀ (T : PacketTest F n b W), ChartTestRooms (additiveChartExtension G) T →
      T.geometry.constant ≤ M → T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
      (∀ u, T.geometry.error.value u ≤ ε.value u) →
      ∀ (sign : Bool) (j : Fin m) (z : ℂ), (additiveOuterLeadNode hmodel G).val < j.val →
        z ∈ (T.geometry.room sign j).domain →
        T.input z ∈ (additiveGeomPresentation hmodel X G).extractDomain j.val →
        additiveFringeBand hmodel G j.val → H_rat.Ready T.path z.re →
        additiveRatioMargin hmodel X G j.val (T.input z) := by
    intro T _hT _hM _hp _hpoly _herr sign j z _hj _hz hextr hfr _hr
    exact chart_ratioMargin_of_extract hmodel X G j.val (T.input z) hfr hextr
  obtain ⟨H_ext, hH_ext, hext⟩ := prefixExtra_coverage hmodel X G W
    hord_target hw_dep hw_inner M p ε H_rat hrat
  let H : RateThreshold m :=
    ⟨H_pres.comparisons ++ H_cent.comparisons ++ H_ext.comparisons ++ H_rat.comparisons⟩
  refine ⟨H, ?_, fun i => ?_⟩
  · intro e he
    simp only [H, List.mem_append] at he
    rcases he with ((he1 | he2) | he3) | he4
    · exact hH_pres e he1
    · exact hH_cent e he2
    · exact hH_ext e he3
    · nomatch he4
  · let T := hT i
    have herrT : ∀ u, T.errorFromStart.geometry.error.value u ≤ ε.value u :=
      T.errorFromStart_error_le ε (fun v hv => Tf.geometry_error_bound i v (by
        rw [← (Tf.test i).geometry_backstep]
        exact hv))
    apply Hilbert16.OneRateLayers.ChartCovered.of_requests
    · intro sign j α z _hreq hz time _demand
      have hr := time.2
      have hr_pres : H_pres.Ready T.path z.re := fun e he => hr e (by simp [H, he])
      have hr_cent : H_cent.Ready T.path z.re := fun e he => hr e (by simp [H, he])
      have hr_ext : H_ext.Ready T.path z.re := fun e he => hr e (by simp [H, he])
      have hnot_last : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by
        intro h
        exact Nat.ne_of_lt j.isLt (congrArg Fin.val h)
      have hcent_mem : ∀ hle : j ≤ additiveOuterLeadNode hmodel G,
          T.input z ∈ additiveCentralDomain X (additiveChartData G) := by
        intro hle
        have hbox := hord_box T sign j z hz
        have hord_eq := complexOrdinaryPart_test_input_local T z
        refine ⟨by rw [hord_eq]; exact hbox.1, ?_, ?_⟩
        · have hclk := hcent T.errorFromStart (hrooms i) (Tf.geometry_bound i)
            (le_max_of_le_left (Tf.buffer_bound i))
            (le_max_of_le_right (Tf.polylog_bound i))
            herrT sign j z hle hz hr_cent
          cases hsign_eff : effectiveLateralSign sign z
          · rw [hsign_eff] at hclk
            exact Or.inr hclk
          · rw [hsign_eff] at hclk
            exact Or.inl hclk
        · change (additiveChartData G).boundedOrd (complexOrdinaryPart (T.input z)) ∈ X.room
          rw [hord_eq]
          exact hbox.2
      change ∃ r, (additiveRaw X (additiveChartData G) word (additiveTree X G word pd) pd.raw sign
          ⟨j.castSucc, α⟩).tag r = flagBandLift T.path j ∧
        T.input z ∈ (additiveRaw X (additiveChartData G) word (additiveTree X G word pd) pd.raw sign
          ⟨j.castSucc, α⟩).domain r
      unfold additiveRaw
      by_cases hroot : (⟨j.castSucc, α⟩ : PacketLabel m).1 = 0
      · rw [ite_eq_left hroot]
        have hj0 : j.val = 0 := congrArg Fin.val hroot
        exact ⟨flagBandLift T.path j, rfl, hcent_mem (Fin.le_def.mpr (by omega))⟩
      · rw [ite_eq_right hroot]
        by_cases habs : labelAbsent_local (additiveTree X G word pd) sign ⟨j.castSucc, α⟩
        · rw [ite_eq_left habs]
          exact ⟨flagBandLift T.path j, rfl, Set.mem_univ _⟩
        · rw [ite_eq_right habs, dite_eq_right hnot_last]
          by_cases hle : j.val ≤ (additiveOuterLeadNode hmodel G).val
          · exact additivePrefixRaw_mem_of_le hmodel X G word sign ⟨j.castSucc, α⟩ hle
              (flagBandLift T.path j) (hcent_mem (Fin.le_def.mpr hle))
          · have hextr := hpres T.errorFromStart (hrooms i) (Tf.geometry_bound i)
              (le_max_of_le_left (Tf.buffer_bound i))
              (le_max_of_le_right (Tf.polylog_bound i))
              herrT sign j z hz hr_pres
            have hpdom := hext T.errorFromStart (hrooms i) (Tf.geometry_bound i)
              (le_max_of_le_left (Tf.buffer_bound i))
              (le_max_of_le_right (Tf.polylog_bound i))
              herrT sign j z
              (Nat.lt_of_not_ge hle) hz hextr hr_ext (fun e he => nomatch he)
            exact additivePrefixRaw_mem_of_gt hmodel X G word sign ⟨j.castSucc, α⟩ hle
              (flagBandLift T.path j)
              ⟨hpdom, by
                rw [Set.mem_setOf_eq, complexOrdinaryPart_test_input_local]
                exact hord_ball T sign j z hz⟩
    · intro u hu hlast z hz _time _main _owned _region
      have hnot_root : u.label.1 ≠ 0 := by
        rw [hlast]
        intro h0
        have hv := congrArg Fin.val h0
        simp only [Fin.val_last, Fin.val_zero] at hv
        omega
      change ∃ r, (additiveRaw X (additiveChartData G) word (additiveTree X G word pd) pd.raw
          u.sign u.label).tag r = some T.path ∧
        T.input z ∈ (additiveRaw X (additiveChartData G) word (additiveTree X G word pd) pd.raw
          u.sign u.label).domain r
      unfold additiveRaw
      rw [ite_eq_right hnot_root]
      by_cases habs : labelAbsent_local (additiveTree X G word pd) u.sign u.label
      · rw [ite_eq_left habs]
        exact ⟨some T.path, rfl, Set.mem_univ _⟩
      · rw [ite_eq_right habs, dite_eq_left hlast]
        refine ⟨some T.path, rfl, ?_⟩
        change complexOrdinaryPart (T.input z) ∈
          (J.toPacketAtlas.coefficient u.sign (leafExponent_local u.label hlast)).domain
        rw [complexOrdinaryPart_test_input_local T z]
        have hval : T.ordinary.value z ∈ O.larger := (hpre i u.sign u.owner hz).2
        have hleaf : closure O.larger ⊆
            ((J.toCore hm).coefficient u.sign (u.label.terminalExponent hlast)).domain :=
          hfit.1 u.sign u.label hlast
            (Or.inr (Or.inl ⟨u, hu_uses u hu, by simp [PacketRequest.empty], rfl, rfl⟩))
        have hexp : leafExponent_local u.label hlast = u.label.terminalExponent hlast := by
          funext t
          exact congrArg u.label.2 (Fin.ext rfl)
        rw [hexp]
        exact hleaf (subset_closure hval)

end Hilbert16.AdditiveA
