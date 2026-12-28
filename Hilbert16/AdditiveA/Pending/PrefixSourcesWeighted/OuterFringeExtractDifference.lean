import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.FrozenFringeDifference
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.ParamExtractLinear
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.ParamExtractSub
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.Pending.PrefixWeightedScaleBase
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Differences of neighbouring outer fringe extractions -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A bin of the window has anchor at most `2 e^{Lx}`. -/
private lemma binAnchor_le_two_exp_of_window {L0 Lx : ℝ} {p : ℤ}
    (hwin : |16 * Lx - 16 * L0| < 1 / 2)
    (hp : p ∈ Finset.Icc (⌊16 * L0⌋ - 1) (⌊16 * L0⌋ + 2)) :
    binAnchor p ≤ 2 * Real.exp Lx := by
  have hpI := Finset.mem_Icc.mp hp
  have hp' : (p : ℝ) ≤ (⌊16 * L0⌋ : ℝ) + 2 := by exact_mod_cast hpI.2
  have hfloor := Int.floor_le (16 * L0)
  have hw := (abs_lt.mp hwin).1
  have hdiff : (p : ℝ) / 16 ≤ Lx + 5 / 32 := by linarith
  have h52 : Real.exp (5 / 32) ≤ 2 := by
    refine (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_
    norm_num
  unfold binAnchor
  calc Real.exp ((p : ℝ) / 16) ≤ Real.exp (Lx + 5 / 32) := Real.exp_le_exp.mpr hdiff
    _ = Real.exp Lx * Real.exp (5 / 32) := by rw [Real.exp_add]
    _ ≤ Real.exp Lx * 2 := mul_le_mul_of_nonneg_left h52 (Real.exp_pos _).le
    _ = 2 * Real.exp Lx := by ring

private lemma norm_unitPower_eq (α : ℝ) (θ : ℂ) :
    ‖unitPower α θ‖ = Real.exp (α * Real.log ‖1 + θ‖) := by
  unfold unitPower
  rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.log_re]

private lemma one_add_ne_zero_of_norm_lt_one {θ : ℂ} (hθ : ‖θ‖ < 1) : (1 + θ) ≠ 0 := by
  intro h
  have hθ1 : θ = -1 := by linear_combination h
  rw [hθ1, norm_neg, norm_one] at hθ
  exact lt_irrefl _ hθ

private lemma norm_unitPower_pow_pos (d : ℕ) (hd : 0 < d) {θ : ℂ} (hθ : ‖θ‖ < 1) :
    ‖unitPower (1 / (d : ℝ)) θ‖ ^ d = ‖1 + θ‖ := by
  have hpos : 0 < ‖1 + θ‖ := norm_pos_iff.mpr (one_add_ne_zero_of_norm_lt_one hθ)
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [norm_unitPower_eq, ← Real.exp_nat_mul, ← mul_assoc, mul_one_div_cancel hd', one_mul,
    Real.exp_log hpos]

private lemma norm_unitPower_pow_neg (d : ℕ) (hd : 0 < d) {θ : ℂ} (hθ : ‖θ‖ < 1) :
    ‖unitPower (-1 / (d : ℝ)) θ‖ ^ d * ‖1 + θ‖ = 1 := by
  have hpos : 0 < ‖1 + θ‖ := norm_pos_iff.mpr (one_add_ne_zero_of_norm_lt_one hθ)
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hL : Real.exp (Real.log ‖1 + θ‖) = ‖1 + θ‖ := Real.exp_log hpos
  have hexp : (d : ℝ) * (-1 / (d : ℝ) * Real.log ‖1 + θ‖) = -Real.log ‖1 + θ‖ := by
    field_simp
  rw [norm_unitPower_eq, ← Real.exp_nat_mul, hexp, ← hL, ← Real.exp_add]
  simp

private lemma norm_chargePower_eq_local (d : ℕ) (j : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ‖chargePower d j z‖ = ‖z‖ ^ ((j : ℝ) / (d : ℝ)) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold chargePower
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
  have hre : (Complex.log z * ((j : ℂ) / (d : ℂ))).re = Real.log ‖z‖ * ((j : ℝ) / (d : ℝ)) := by
    have hdiv : ((j : ℂ) / (d : ℂ)) = (((j : ℝ) / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, mul_comm, Complex.re_ofReal_mul, Complex.log_re, mul_comm]
  rw [hre, ← Real.rpow_def_of_pos hzn]

private lemma norm_chargePower_one_pow (d : ℕ) (hd : 0 < d) {z : ℂ} (hz : z ≠ 0) :
    ‖chargePower d 1 z‖ ^ d = ‖z‖ := by
  rw [norm_chargePower_eq_local d 1 hz, Int.cast_one, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg z)]
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [show (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 by field_simp, Real.rpow_one]

/-- The first ratio argument on an ordinary inner clock: its `d`-th power is the inner clock times
the inverse outer clock. -/
private lemma ordinary_smallArgs_zero_pow (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v₀ : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v₀)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hθ : ‖additiveThetaQ hmodel G y‖ < 1) (hq : chartClock0Ord G y.2 ≠ 0) :
    ‖additiveSmallArgs hmodel X G y 0‖ ^ X.denominator =
      ‖chartClock0Ord G y.2‖ * ‖invClockQ hmodel X G y‖ := by
  have hd := X.denominator_pos
  have hval : additiveSmallArgs hmodel X G y 0 =
      chargePower X.denominator 1 (chartClock0Ord G y.2) * y.1 (slotHQ m) *
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y) := by
    simp only [additiveSmallArgs, hc, Matrix.cons_val_zero]
  have hpow := norm_unitPower_pow_neg X.denominator hd hθ
  have hu : ‖unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y)‖ ^ X.denominator =
      (‖1 + additiveThetaQ hmodel G y‖)⁻¹ := eq_inv_of_mul_eq_one_left hpow
  have hinv : ‖invClockQ hmodel X G y‖ =
      ‖y.1 (slotHQ m)‖ ^ X.denominator * (‖1 + additiveThetaQ hmodel G y‖)⁻¹ := by
    unfold invClockQ
    rw [norm_mul, norm_pow, norm_inv]
  rw [hval, norm_mul, norm_mul, mul_pow, mul_pow, norm_chargePower_one_pow _ hd hq, hu, hinv]
  ring

/-- The first ratio argument on a primary inner clock: its `d`-th power times the outer unit
equals the slot value to the `d`-th power times the inner unit. -/
private lemma primary_smallArgs_zero_pow (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hθQ : ‖additiveThetaQ hmodel G y‖ < 1) (hθq : ‖additiveThetaInner G y‖ < 1) :
    ‖additiveSmallArgs hmodel X G y 0‖ ^ X.denominator * ‖1 + additiveThetaQ hmodel G y‖ =
      ‖y.1 (slotRho m)‖ ^ X.denominator * ‖1 + additiveThetaInner G y‖ := by
  have hd := X.denominator_pos
  have hval : additiveSmallArgs hmodel X G y 0 =
      y.1 (slotRho m) * unitPower (1 / (X.denominator : ℝ)) (additiveThetaInner G y) *
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y) := by
    simp only [additiveSmallArgs, hc, Matrix.cons_val_zero]
  have h1 := norm_unitPower_pow_pos X.denominator hd hθq
  have h2 := norm_unitPower_pow_neg X.denominator hd hθQ
  rw [hval, norm_mul, norm_mul, mul_pow, mul_pow, h1]
  linear_combination (‖y.1 (slotRho m)‖ ^ X.denominator * ‖1 + additiveThetaInner G y‖) * h2

/-- On a primary inner clock, the slot `ρ` is the outer lead over the inner lead: its value is
`exp (-(1/d) (outer lead − inner lead))`. -/
private lemma argument_slotRho_eq (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument (slotRho m) x =
      Complex.exp (-((1 / (X.denominator : ℝ) : ℝ) : ℂ) *
        (outerLeadLog hmodel G x - innerLeadLog G r0 x)) := by
  classical
  have hexp : additiveGeomExponent hmodel X G (slotRho m) =
      (1 / (X.denominator : ℝ)) • (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) := by
    simp [additiveGeomExponent, additiveGeomScalarExp, slotRho, hc]
  have hfac : additiveGeomFactor hmodel X G (slotRho m) (complexOrdinaryPart x) =
      Complex.exp ((1 / (X.denominator : ℂ)) *
        (((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) -
            Real.log (additiveOuterLeadCoeff hmodel G) : ℝ) : ℂ) +
          (additiveChartExtension G).background (complexOrdinaryPart x)
            (primaryLead (G.primary r0)) -
          (additiveChartExtension G).background (complexOrdinaryPart x)
            (additiveOuterLeadNode hmodel G))) := by
    simp [additiveGeomFactor, additiveGeomScalarFactor, slotRho, hc]
  unfold FlagPresentation.argument
  change flagShiftFrom (additiveChartExtension G) 0 (additiveGeomExponent hmodel X G (slotRho m)) x *
      additiveGeomFactor hmodel X G (slotRho m) (complexOrdinaryPart x) = _
  rw [hexp, hfac]
  unfold flagShiftFrom
  rw [← Complex.exp_add]
  congr 1
  unfold outerLeadLog innerLeadLog nodeScaleLog
  simp only [Nat.zero_le, if_true, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_natCast]
  rw [sub_eq_add_neg]
  have hS : ∑ x_1, 1 / (X.denominator : ℂ) *
      (((F.coefficient (additiveOuterLeadNode hmodel G) x_1 : ℝ) : ℂ) -
        ((F.coefficient (primaryLead (G.primary r0)) x_1 : ℝ) : ℂ)) *
        flagScales (additiveChartExtension G) x x_1 =
      1 / (X.denominator : ℂ) * (∑ x_1, ((F.coefficient (additiveOuterLeadNode hmodel G) x_1 : ℝ) : ℂ) *
        flagScales (additiveChartExtension G) x x_1) -
      1 / (X.denominator : ℂ) * (∑ x_1, ((F.coefficient (primaryLead (G.primary r0)) x_1 : ℝ) : ℂ) *
        flagScales (additiveChartExtension G) x x_1) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hS]
  ring

/-- A positive scalar multiple has the same first nonzero index. -/
private lemma flagFirstIndex_smul_pos {c : ℝ} (hc : 0 < c) (ν : Space m) :
    flagFirstIndex (c • ν) = flagFirstIndex ν := by
  classical
  unfold flagFirstIndex
  by_cases h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0
  · have h' : ∃ l : ℕ, ∃ hl : l < m, (c • ν) ⟨l, hl⟩ ≠ 0 := by
      obtain ⟨l, hl, hne⟩ := h
      exact ⟨l, hl, smul_ne_zero hc.ne' hne⟩
    rw [dif_pos h, dif_pos h']
    apply le_antisymm
    · obtain ⟨hl, hne⟩ := Nat.find_spec h
      exact Nat.find_min' h' ⟨hl, smul_ne_zero hc.ne' hne⟩
    · obtain ⟨hl, hne⟩ := Nat.find_spec h'
      exact Nat.find_min' h ⟨hl, fun h0 => hne (by rw [Pi.smul_apply, h0, smul_zero])⟩
  · have h' : ¬ ∃ l : ℕ, ∃ hl : l < m, (c • ν) ⟨l, hl⟩ ≠ 0 := by
      rintro ⟨l, hl, hne⟩
      exact h ⟨l, hl, fun h0 => hne (by simp [h0])⟩
    rw [dif_neg h, dif_neg h']

/-- The slot `ρ` of a primary inner clock is not early at band `j` when the row `F_i − F_l`
starts at or after `j`. -/
private lemma not_early_slotRho (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hν : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0)))) :
    ¬ (additiveGeomPresentation hmodel X G).Early j (slotRho m) := by
  have hexp : additiveGeomExponent hmodel X G (slotRho m) =
      (1 / (X.denominator : ℝ)) • (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) := by
    simp [additiveGeomExponent, additiveGeomScalarExp, slotRho, hc]
  change ¬ flagFirstIndex (additiveGeomExponent hmodel X G (slotRho m)) < j
  rw [hexp, flagFirstIndex_smul_pos (one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos))]
  exact not_lt.mpr hν

/-- At a non-early slot the band point carries the actual value of the slot. -/
private lemma pointAt_slotRho_add (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (j : ℕ) (x : ComplexSpace (n + k)) (v : Fin (5 + 6 * m) → ℂ)
    (hnot : ¬ (additiveGeomPresentation hmodel X G).Early j (slotRho m))
    (hv : ∀ u, ¬ (additiveGeomPresentation hmodel X G).Early j u → v u = 0) :
    (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v) (slotRho m) =
      (additiveGeomPresentation hmodel X G).argument (slotRho m) x := by
  classical
  simp [FlagPresentation.pointAt, hnot, hv _ hnot]

/-- A sum of nonnegative-or-zero motions before band `j` is at most `m` times the bound. -/
private lemma sum_le_mul_of_le {j : ℕ} {f : Fin m → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ l : Fin m, j ≤ l.val → f l ≤ δ) :
    (∑ l : Fin m, if j ≤ l.val then f l else 0) ≤ (m : ℝ) * δ := by
  calc (∑ l : Fin m, if j ≤ l.val then f l else 0) ≤ ∑ _l : Fin m, δ :=
        Finset.sum_le_sum fun l _ => by
          split_ifs with hl
          · exact h l hl
          · exact hδ
    _ = (m : ℝ) * δ := by simp

/-- Bounds on `‖1 + θ‖` from a bound on `‖θ‖`. -/
private lemma one_add_norm_bounds {θ : ℂ} {r : ℝ} (hθ : ‖θ‖ ≤ r) :
    1 - r ≤ ‖1 + θ‖ ∧ ‖1 + θ‖ ≤ 1 + r := by
  constructor
  · have h := norm_sub_norm_le (1 : ℂ) (-θ)
    rw [norm_neg, sub_neg_eq_add, norm_one] at h
    linarith
  · have h := norm_add_le (1 : ℂ) θ
    rw [norm_one] at h
    linarith

/-- The modulus of the primary slot: `‖ρ‖^d e^{Re outer lead} = e^{Re inner lead}`. -/
private lemma norm_argument_slotRho_pow (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) (x : ComplexSpace (n + k)) :
    ‖(additiveGeomPresentation hmodel X G).argument (slotRho m) x‖ ^ X.denominator *
      Real.exp (outerLeadLog hmodel G x).re = Real.exp (innerLeadLog G r0 x).re := by
  have hd := X.denominator_pos
  have hd' : (X.denominator : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [argument_slotRho_eq hmodel X G hc x, Complex.norm_exp]
  have hw : (-((1 / (X.denominator : ℝ) : ℝ) : ℂ) *
      (outerLeadLog hmodel G x - innerLeadLog G r0 x)).re =
      -(1 / (X.denominator : ℝ)) * ((outerLeadLog hmodel G x).re - (innerLeadLog G r0 x).re) := by
    simp [Complex.mul_re, Complex.sub_re]
  rw [hw, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- Lipschitz bound of an ordinary background on the half-enlarged ball. -/
private lemma background_lipschitz (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (u : Fin m) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w₀ w : ComplexSpace n,
      w₀ ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) →
      w ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) →
      ‖(additiveChartExtension G).background w u -
          (additiveChartExtension G).background w₀ u‖ ≤ L * ‖w - w₀‖ := by
  have hρ : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  have hdom : Metric.ball (complexify b) (4 * additiveOrdRadius X G) ⊆
      (additiveChartExtension G).domain :=
    fun w hw => (ball_four_additiveOrdRadius_subset X G hw).1.1.1.1.1
  have hbg_an : AnalyticOnNhd ℂ (fun w => (additiveChartExtension G).background w u)
      (Metric.ball (complexify b) (4 * additiveOrdRadius X G)) :=
    ((additiveChartExtension G).background_analytic u).mono hdom
  exact exists_lipschitz_on_double_ball_local hρ hbg_an

/-- The outer and inner log motions differ by at most a constant times the motion of the ordinary
part and of the retained scales, because the slot row `F_i − F_l` vanishes before band `j`. -/
private lemma outer_inner_motion (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (j : ℕ) {r0 : Fin G.primaryCount}
    (hν : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0)))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      ∀ δ : ℝ, ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ δ →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x l -
            flagScales (additiveChartExtension G) x₀ l‖ ≤ δ) →
        ‖(outerLeadLog hmodel G x - innerLeadLog G r0 x) -
            (outerLeadLog hmodel G x₀ - innerLeadLog G r0 x₀)‖ ≤ K * δ := by
  obtain ⟨Li, hLi, hi⟩ := background_lipschitz X G (additiveOuterLeadNode hmodel G)
  obtain ⟨Ll, hLl, hl⟩ := background_lipschitz X G (primaryLead (G.primary r0))
  set ν : Fin m → ℝ := F.coefficient (additiveOuterLeadNode hmodel G) -
    F.coefficient (primaryLead (G.primary r0)) with hνdef
  refine ⟨∑ v : Fin m, |ν v| + Li + Ll, by positivity, ?_⟩
  intro x₀ x hx₀ hx δ hcop hscal
  have hb0 : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hx₀
  have hb : complexOrdinaryPart x ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hx
  have hdecomp : (outerLeadLog hmodel G x - innerLeadLog G r0 x) -
      (outerLeadLog hmodel G x₀ - innerLeadLog G r0 x₀) =
      ∑ v : Fin m, ((ν v : ℝ) : ℂ) * (flagScales (additiveChartExtension G) x v -
          flagScales (additiveChartExtension G) x₀ v) +
        (((additiveChartExtension G).background (complexOrdinaryPart x)
            (additiveOuterLeadNode hmodel G) -
          (additiveChartExtension G).background (complexOrdinaryPart x₀)
            (additiveOuterLeadNode hmodel G)) -
        ((additiveChartExtension G).background (complexOrdinaryPart x) (primaryLead (G.primary r0)) -
          (additiveChartExtension G).background (complexOrdinaryPart x₀)
            (primaryLead (G.primary r0)))) := by
    unfold outerLeadLog innerLeadLog nodeScaleLog
    simp only [hνdef, Pi.sub_apply, Complex.ofReal_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdecomp]
  have hterm : ∀ v : Fin m,
      ‖((ν v : ℝ) : ℂ) * (flagScales (additiveChartExtension G) x v -
        flagScales (additiveChartExtension G) x₀ v)‖ ≤ |ν v| * δ := by
    intro v
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hjv : j ≤ v.val
    · exact mul_le_mul_of_nonneg_left (hscal v hjv) (abs_nonneg _)
    · have hlt : v.val < flagFirstIndex ν := lt_of_lt_of_le (not_le.mp hjv) hν
      have hz : ν v = 0 := flagFirstIndex_zero_of_lt_local v.isLt hlt
      rw [hz]
      simp
  have key : ‖∑ v : Fin m, ((ν v : ℝ) : ℂ) * (flagScales (additiveChartExtension G) x v -
      flagScales (additiveChartExtension G) x₀ v)‖ ≤ (∑ v : Fin m, |ν v|) * δ := by
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => hterm v)
  have hI : ‖(additiveChartExtension G).background (complexOrdinaryPart x)
        (additiveOuterLeadNode hmodel G) -
      (additiveChartExtension G).background (complexOrdinaryPart x₀)
        (additiveOuterLeadNode hmodel G)‖ ≤ Li * δ :=
    (hi _ _ hb0 hb).trans (mul_le_mul_of_nonneg_left hcop hLi)
  have hL : ‖(additiveChartExtension G).background (complexOrdinaryPart x)
        (primaryLead (G.primary r0)) -
      (additiveChartExtension G).background (complexOrdinaryPart x₀)
        (primaryLead (G.primary r0))‖ ≤ Ll * δ :=
    (hl _ _ hb0 hb).trans (mul_le_mul_of_nonneg_left hcop hLl)
  have htri := norm_add_le (∑ v : Fin m, ((ν v : ℝ) : ℂ) * (flagScales (additiveChartExtension G) x v -
      flagScales (additiveChartExtension G) x₀ v))
    (((additiveChartExtension G).background (complexOrdinaryPart x)
        (additiveOuterLeadNode hmodel G) -
      (additiveChartExtension G).background (complexOrdinaryPart x₀)
        (additiveOuterLeadNode hmodel G)) -
      ((additiveChartExtension G).background (complexOrdinaryPart x) (primaryLead (G.primary r0)) -
        (additiveChartExtension G).background (complexOrdinaryPart x₀)
          (primaryLead (G.primary r0))))
  have htri2 := norm_sub_le ((additiveChartExtension G).background (complexOrdinaryPart x)
        (additiveOuterLeadNode hmodel G) -
      (additiveChartExtension G).background (complexOrdinaryPart x₀)
        (additiveOuterLeadNode hmodel G))
    ((additiveChartExtension G).background (complexOrdinaryPart x) (primaryLead (G.primary r0)) -
      (additiveChartExtension G).background (complexOrdinaryPart x₀)
        (primaryLead (G.primary r0)))
  linarith

/- Proof sketch. The kernel is analytic at a point of the small ball when the ratio premise
`‖ζ 0‖ ^ d * binAnchor p < 64 ‖q‖` holds there. At a kernel point `((P.pointAt j x).1 + v, (g x, cop x))`
the premise holds as follows. Ordinary inner clock: `‖ζ 0‖ ^ d = ‖q‖ ‖invClockQ‖`, and the outer-anchor
bound `‖invClockQ‖ ≤ 4 / binAnchor p` gives the premise with constant `4`. Primary inner clock: the slot
satisfies `‖ρ‖ ^ d e^{Re outer lead} = e^{Re inner lead}`, so `‖ζ 0‖ ^ d e^{Re outer lead}` is the inner
lead modulus times two unit factors. The ratio margin at the base point bounds the inner lead modulus there,
the motion of the inner lead log is at most `1/32` on the ball, the inner clock at the base point is at least one
and moves by at most `1/64`, and the bin window `binAnchor p ≤ 2 e^{Re outer lead}` closes the bound with constant
below `64`. The radius is shrunk so that these motions are below the stated tolerances. The difference of the
frozen fringe sums is then bounded by `frozenOuterFringeSum_sub_le` and extracted linearly by
`paramExtract_localBall_bound_linear`. -/
/-- Neighbouring frozen outer fringe extractions differ on the moving analytic balls by an amount
exponentially small in the outer clock: the frozen fringe sums of neighbouring anchors differ by
`e^{-c R}` (`frozenOuterFringeSum_sub_le`), and extraction is linear (`paramExtract_sub`,
`paramExtract_localBall_bound_linear`). Source: `06-additive.tex:1436–1460`. -/
theorem additivePrefix_outerFringeExtract_sub_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n')
    (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hjr : ∀ r0, G.clockExpression 0 = .primary r0 →
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))))
    (U : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ)
    (q : ℂ × ComplexSpace n → ℂ) (g : ComplexSpace (n + k) → ℂ)
    (M Lg ηq : ℝ) (hM : 0 ≤ M) (hLg : 0 ≤ Lg) (hηq : 0 < ηq)
    (hUan : ∀ y ∈ additiveGeomWideRoom hmodel X G, AnalyticAt ℂ U y)
    (hUbd : ∀ y ∈ additiveGeomMidRoom hmodel X G, ‖U y‖ ≤ M)
    (hqan : ∀ z w, w ∈ additiveGeomOrdDomain X G → AnalyticAt ℂ q (z, w))
    (hgan : ∀ x, complexOrdinaryPart x ∈ additiveGeomOrdDomain X G → AnalyticAt ℂ g x)
    (hgq : ∀ x, q (g x, complexOrdinaryPart x) = chartClock0Val G x)
    (hqmotion : ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      ‖q (g x, complexOrdinaryPart x) - q (g x₀, complexOrdinaryPart x₀)‖ ≤
        Lg * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
          ∑ l : Fin m, if j ≤ l.val then
            ‖flagScales (additiveChartExtension G) x l -
              flagScales (additiveChartExtension G) x₀ l‖ else 0)) :
    ∃ ρ c K C cd : ℝ, 0 < ρ ∧ 0 ≤ c ∧ 0 ≤ K ∧ 0 ≤ C ∧ 0 < cd ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ x₀ : ComplexSpace (n + k),
        x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j →
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        1 ≤ (outerLeadLog hmodel G x₀).re →
        ‖q (g x₀, complexOrdinaryPart x₀)‖ <
          (1 / 2) * Real.exp (outerLeadLog hmodel G x₀).re →
        Metric.closedBall (q (g x₀, complexOrdinaryPart x₀)) ηq ⊆
          additiveInnerRoom X.threshold X.angle sign →
        additiveRatioMargin hmodel X G j x₀ →
        ∀ p ∈ Finset.Icc (⌊16 * (outerLeadLog hmodel G x₀).re⌋ - 1)
            (⌊16 * (outerLeadLog hmodel G x₀).re⌋ + 2),
          ∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
            ‖paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p) g j hj α x -
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_outerFringeKernel hmodel X G word sign n' π U q
                  ⌊16 * (outerLeadLog hmodel G x₀).re⌋) g j hj α x‖ ≤
              K * Real.exp (C * t) * Real.exp (-(cd * Real.exp (outerLeadLog hmodel G x₀).re)) := by
  classical
  -- Analyticity of the frozen outer kernel at a point, under the ratio premise there.
  have hkernel_an : ∀ (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)),
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G →
      q y.2 ∈ additiveInnerRoom X.threshold X.angle sign →
      ∀ p : ℤ, ‖q y.2‖ < binAnchor p →
        ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 0‖ ^ X.denominator * binAnchor p <
            64 * ‖q y.2‖ →
          AnalyticAt ℂ (additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p) y := by
    intro y hy hqroom p hqanchor hrat
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
      (analyticAt_additiveSmallArgs hmodel X G hy.1
        (lt_trans hy.2.1 (by norm_num)) (lt_trans hy.2.2.1 (by norm_num)))
    have hbnd : AnalyticAt ℂ
        (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G z.2.2) y :=
      analyticAt_comp_of (analyticAt_proj22_local y)
        (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
    have hq_at : AnalyticAt ℂ
        (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => q z.2) y :=
      analyticAt_comp_of (analyticAt_snd (p := y)) (hqan _ _ hy.1)
    refine (analyticAt_comp_of (analyticAt_proj1_22_local y) (hUan _ hy)).mul
      (Finset.analyticAt_fun_sum _ fun r _ => ?_)
    have hf := X.fringe_analytic word sign n' π r (binAnchor p)
      (q y.2, additiveSmallArgs hmodel X G (y.1, y.2.2), chartBoundedOrd G y.2.2)
      ⟨hqroom, hqanchor, hy.2.2.2, htarget.1.2, hrat⟩
    exact (analyticAt_comp_of (hq_at.prod (hargs.prod hbnd)) hf).mul
      ((analyticAt_invClockQ hmodel X G hy).pow r)
  let P := additiveGeomPresentation hmodel X G
  let inner : ComplexSpace (n + k) → ℂ := fun x => q (g x, complexOrdinaryPart x)
  obtain ⟨ρ, ε, Y, c, hρ, hε, hY, hc, hanchor⟩ :=
    additiveGeom_outerAnchorPolydisc hmodel X G j hjs sign inner Lg ηq hLg hηq hqmotion
  obtain ⟨Kd, cd₀, hKd, hcd₀, hFD⟩ := frozenOuterFringeSum_sub_le X G word sign n' π hπ
  -- The motion of the slot row of the primary inner clock (only the primary branch needs it).
  obtain ⟨Km, hKm0, hKm⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ r0 : Fin G.primaryCount,
      G.clockExpression 0 = .primary r0 → ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      ∀ δ : ℝ, ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ δ →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x l - flagScales (additiveChartExtension G) x₀ l‖ ≤
            δ) →
        ‖(outerLeadLog hmodel G x - innerLeadLog G r0 x) -
            (outerLeadLog hmodel G x₀ - innerLeadLog G r0 x₀)‖ ≤ K * δ := by
    by_cases hex : ∃ r1, G.clockExpression 0 = .primary r1
    · obtain ⟨r1, hG⟩ := hex
      obtain ⟨K, hK0, hK⟩ := outer_inner_motion hmodel X G j (hjr r1 hG)
      refine ⟨K, hK0, fun r0 h => ?_⟩
      obtain rfl : r0 = r1 := by
        have h2 := h.symm.trans hG
        injection h2
      exact hK
    · exact ⟨0, le_rfl, fun r0 h => absurd ⟨r0, h⟩ hex⟩
  -- The local radius: the motion of the ordinary part, the scales and the frozen factors is `≤ δ`.
  set Kt : ℝ := Km + Lg * ((m : ℝ) + 1) + 1 with hKt
  have hLgm : 0 ≤ Lg * ((m : ℝ) + 1) := mul_nonneg hLg (by positivity)
  have hKt1 : 1 ≤ Kt := by rw [hKt]; linarith
  set δ : ℝ := 1 / (64 * Kt) with hδdef
  have hδ : 0 < δ := by rw [hδdef]; exact div_pos one_pos (by linarith)
  have hKtδ : Kt * δ = 1 / 64 := by rw [hδdef]; field_simp
  have hKt_expand : Kt * δ = Km * δ + (Lg * ((m : ℝ) + 1) + 1) * δ := by rw [hKt]; ring
  have hKmδ : Km * δ ≤ 1 / 64 := by
    have h1 : 0 ≤ (Lg * ((m : ℝ) + 1) + 1) * δ := mul_nonneg (by linarith) hδ.le
    linarith
  have hLδ : Lg * ((m : ℝ) + 1) * δ ≤ 1 / 64 := by
    have h1 : 0 ≤ Km * δ := mul_nonneg hKm0 hδ.le
    have h2 : 0 ≤ δ := hδ.le
    nlinarith
  obtain ⟨ρl, εl, Yl, cl, hρl, hεl, hYl, hcl, hloc⟩ :=
    additiveGeom_localPolydisc hmodel X G j δ hδ
  set ρf : ℝ := min ρ ρl with hρfdef
  set cf : ℝ := max c cl with hcfdef
  have hρf : 0 < ρf := lt_min hρ hρl
  have hcf : 0 ≤ cf := le_trans hc (le_max_left _ _)
  have hρf_le : ρf ≤ ρ := min_le_left _ _
  have hρf_le' : ρf ≤ ρl := min_le_right _ _
  have hc_le : c ≤ cf := le_max_left _ _
  have hcl_le : cl ≤ cf := le_max_right _ _
  obtain ⟨Kl, Cl, hKl, hCl, hlin⟩ :=
    paramExtract_localBall_bound_linear P j hj α ρf ε Y cf hρf hε hY hcf
  refine ⟨ρf, cf, Kl * (M * Kd), Cl, cd₀ * Real.exp (-(1 / 8)), hρf, hcf,
    mul_nonneg hKl (mul_nonneg hM hKd), hCl, mul_pos hcd₀ (Real.exp_pos _), ?_⟩
  intro t ht x₀ hx₀ hord hscales hre hL1 hq hball hmargin p hp x hx
  have hL : 0 ≤ (outerLeadLog hmodel G x₀).re := le_trans zero_le_one hL1
  have hlocal := hanchor t ht x₀ hx₀ hord hscales hre hL hq hball
  have hexp_c : Real.exp (-(cf * t)) ≤ Real.exp (-(c * t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc_le ht))
  have hexp_l : Real.exp (-(cf * t)) ≤ Real.exp (-(cl * t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hcl_le ht))
  have hsmall_o : ρf * Real.exp (-(cf * t)) ≤ ρ * Real.exp (-(c * t)) :=
    mul_le_mul hρf_le hexp_c (Real.exp_pos _).le hρ.le
  have hsmall_l : ρf * Real.exp (-(cf * t)) ≤ ρl * Real.exp (-(cl * t)) :=
    mul_le_mul hρf_le' hexp_l (Real.exp_pos _).le hρl.le
  have hsub_o : Metric.ball x₀ (ρf * Real.exp (-(cf * t))) ⊆
      Metric.ball x₀ (ρ * Real.exp (-(c * t))) := Metric.ball_subset_ball hsmall_o
  have hsub_l : Metric.ball x₀ (ρf * Real.exp (-(cf * t))) ⊆
      Metric.ball x₀ (ρl * Real.exp (-(cl * t))) := Metric.ball_subset_ball hsmall_l
  have hεv : ε * Real.exp (-(cf * t)) ≤ ε * Real.exp (-(c * t)) :=
    mul_le_mul_of_nonneg_left hexp_c hε.le
  have hwide : ∀ y ∈ additiveGeomMidRoom hmodel X G, y ∈ additiveGeomWideRoom hmodel X G := by
    intro y hy
    refine ⟨Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hy.1, ?_⟩
    refine ⟨lt_of_le_of_lt hy.2.1 (by norm_num), lt_of_le_of_lt hy.2.2.1 (by norm_num), ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hy.2.2.2 (by nlinarith [X.radius_positive])
  set p₀ : ℤ := ⌊16 * (outerLeadLog hmodel G x₀).re⌋ with hp₀def
  have hp₀ : p₀ ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by simp only [Finset.mem_Icc]; omega
  have hpI := Finset.mem_Icc.mp hp
  have hp₀low : 16 * (outerLeadLog hmodel G x₀).re - 1 < (p₀ : ℝ) := by
    have := Int.lt_floor_add_one (16 * (outerLeadLog hmodel G x₀).re)
    rw [← hp₀def] at this
    linarith
  have hp₀16 : (16 : ℤ) ≤ p₀ := by
    have h1 : (16 : ℝ) ≤ 16 * (outerLeadLog hmodel G x₀).re := by linarith
    exact Int.le_floor.mpr (by push_cast; linarith)
  have hanchor_low : ∀ p' : ℤ, p₀ - 1 ≤ p' →
      Real.exp ((outerLeadLog hmodel G x₀).re - 1 / 8) ≤ binAnchor p' ∧ 1 ≤ binAnchor p' := by
    intro p' hp'
    have hp'r : ((p₀ : ℝ) - 1) ≤ (p' : ℝ) := by exact_mod_cast hp'
    constructor
    · unfold binAnchor
      apply Real.exp_le_exp.mpr
      linarith
    · unfold binAnchor
      apply Real.one_le_exp
      have : (15 : ℝ) ≤ (p' : ℝ) := by
        have : (16 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀16
        linarith
      positivity
  set Mf : ℝ := M * Kd * Real.exp (-(cd₀ * Real.exp ((outerLeadLog hmodel G x₀).re - 1 / 8)))
    with hMf
  have hMf0 : 0 ≤ Mf := mul_nonneg (mul_nonneg hM hKd) (Real.exp_pos _).le
  -- The ratio premise at the kernel points of the small ball.
  have hcore : ∀ x' ∈ Metric.ball x₀ (ρf * Real.exp (-(cf * t))), ∀ v : Fin (5 + 6 * m) → ℂ,
      (∀ u, ¬ P.Early j u → v u = 0) → ‖v‖ ≤ ε * Real.exp (-(c * t)) →
      ((P.pointAt j x').1 + v, complexOrdinaryPart x') ∈ additiveGeomWideRoom hmodel X G ∧
      ∀ p ∈ Finset.Icc (p₀ - 1) (p₀ + 2),
        ‖additiveSmallArgs hmodel X G ((P.pointAt j x').1 + v, complexOrdinaryPart x') 0‖ ^
            X.denominator * binAnchor p < 64 * ‖q (g x', complexOrdinaryPart x')‖ := by
    intro x' hx' v hv hvb
    have hx'o : x' ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))) := hsub_o hx'
    have hx'l : x' ∈ Metric.ball x₀ (ρl * Real.exp (-(cl * t))) := hsub_l hx'
    obtain ⟨hordx, -, hscmove, hLmove, -, hpanchors⟩ := hlocal x' hx'o
    obtain ⟨hcopl, hcopmove, hscalmove, -, -, -⟩ := hloc t ht x₀ hx₀ hord hscales hre x' hx'l
    have hord0 : complexOrdinaryPart x₀ ∈
        Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) :=
      Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hord
    -- the inner clock at `x₀` lies in the room, hence has modulus above one
    have hQ0 : 1 < ‖q (g x₀, complexOrdinaryPart x₀)‖ := by
      have hmem := hball (Metric.mem_closedBall_self hηq.le)
      exact (X.threshold_large.trans hmem.1).trans_le (Complex.re_le_norm _)
    -- the inner clock moves by at most `1/64`
    have hmot : ‖q (g x₀, complexOrdinaryPart x₀) - q (g x', complexOrdinaryPart x')‖ ≤ 1 / 64 := by
      have h1 := hqmotion x₀ x' hord0 hcopl
      have hsum : (∑ l : Fin m, if j ≤ l.val then
          ‖flagScales (additiveChartExtension G) x' l - flagScales (additiveChartExtension G) x₀ l‖
          else 0) ≤ (m : ℝ) * δ :=
        sum_le_mul_of_le hδ.le hscalmove
      have h2 : Lg * (‖complexOrdinaryPart x' - complexOrdinaryPart x₀‖ +
          ∑ l : Fin m, if j ≤ l.val then
            ‖flagScales (additiveChartExtension G) x' l - flagScales (additiveChartExtension G) x₀ l‖
          else 0) ≤ Lg * (((m : ℝ) + 1) * δ) :=
        mul_le_mul_of_nonneg_left (by linarith [hcopmove]) hLg
      have h3 : Lg * (((m : ℝ) + 1) * δ) = Lg * ((m : ℝ) + 1) * δ := by ring
      rw [norm_sub_rev]
      linarith
    have hQ'lo : 63 / 64 ≤ ‖q (g x', complexOrdinaryPart x')‖ := by
      have := norm_sub_norm_le (q (g x₀, complexOrdinaryPart x₀)) (q (g x', complexOrdinaryPart x'))
      linarith
    have hQ'pos : 0 < ‖q (g x', complexOrdinaryPart x')‖ := by linarith
    have hQ0le : ‖q (g x₀, complexOrdinaryPart x₀)‖ ≤
        64 / 63 * ‖q (g x', complexOrdinaryPart x')‖ := by
      have := norm_sub_norm_le (q (g x₀, complexOrdinaryPart x₀)) (q (g x', complexOrdinaryPart x'))
      linarith
    obtain ⟨hmid0, -⟩ := (hpanchors p₀ hp₀).2 v hvb hv
    refine ⟨hwide _ hmid0, fun p hp' => ?_⟩
    obtain ⟨-, hpoly⟩ := hpanchors p hp'
    obtain ⟨hmid, hinv⟩ := hpoly v hvb hv
    have hy : ((P.pointAt j x').1 + v, complexOrdinaryPart x') ∈ additiveGeomWideRoom hmodel X G :=
      hwide _ hmid
    have hθQ : ‖additiveThetaQ hmodel G ((P.pointAt j x').1 + v, complexOrdinaryPart x')‖ < 1 / 8 :=
      hy.2.1
    have hθq : ‖additiveThetaInner G ((P.pointAt j x').1 + v, complexOrdinaryPart x')‖ < 1 / 8 :=
      hy.2.2.1
    have hb : 0 < binAnchor p := binAnchor_pos p
    have hinv' := (le_div_iff₀ hb).mp hinv
    cases hG0 : G.clockExpression 0 with
    | ordinary v₀ =>
      have hcq : chartClock0Ord G (complexOrdinaryPart x') =
          q (g x', complexOrdinaryPart x') := by
        rw [← chartClock0Val_ordinary G hG0 x', hgq x']
      have hz := ordinary_smallArgs_zero_pow hmodel X G hG0
        ((P.pointAt j x').1 + v, complexOrdinaryPart x') (by linarith) (by rw [hcq]; exact norm_pos_iff.mp hQ'pos)
      rw [hcq] at hz
      rw [hz]
      calc ‖q (g x', complexOrdinaryPart x')‖ * ‖invClockQ hmodel X G
              ((P.pointAt j x').1 + v, complexOrdinaryPart x')‖ * binAnchor p
            = ‖q (g x', complexOrdinaryPart x')‖ *
                (‖invClockQ hmodel X G ((P.pointAt j x').1 + v, complexOrdinaryPart x')‖ *
                  binAnchor p) := by ring
          _ ≤ ‖q (g x', complexOrdinaryPart x')‖ * 4 :=
              mul_le_mul_of_nonneg_left hinv' hQ'pos.le
          _ < 64 * ‖q (g x', complexOrdinaryPart x')‖ := by linarith
    | primary r0 =>
      have hnotE := not_early_slotRho hmodel X G hG0 j (hjr r0 hG0)
      -- the primary identity at the kernel point
      have hslot : ((P.pointAt j x').1 + v) (slotRho m) = P.argument (slotRho m) x' :=
        pointAt_slotRho_add hmodel X G j x' v hnotE hv
      have I1 := primary_smallArgs_zero_pow hmodel X G hG0
        ((P.pointAt j x').1 + v, complexOrdinaryPart x') (by linarith) (by linarith)
      dsimp only at I1
      rw [hslot] at I1
      have I2 := norm_argument_slotRho_pow hmodel X G hG0 x'
      -- the motion of `Re inner lead` between `x₀` and `x'`
      have hΔ := (hKm r0 hG0 x₀ x' hord0 hcopl δ hcopmove hscalmove).trans hKmδ
      have hdiffI : innerLeadLog G r0 x' - innerLeadLog G r0 x₀ =
          (outerLeadLog hmodel G x' - outerLeadLog hmodel G x₀) -
            ((outerLeadLog hmodel G x' - innerLeadLog G r0 x') -
              (outerLeadLog hmodel G x₀ - innerLeadLog G r0 x₀)) := by ring
      have hRe : |(innerLeadLog G r0 x').re - (innerLeadLog G r0 x₀).re| ≤ 1 / 32 := by
        have h1 : ‖innerLeadLog G r0 x' - innerLeadLog G r0 x₀‖ ≤ 1 / 32 := by
          rw [hdiffI]
          have := norm_sub_le (outerLeadLog hmodel G x' - outerLeadLog hmodel G x₀)
            ((outerLeadLog hmodel G x' - innerLeadLog G r0 x') -
              (outerLeadLog hmodel G x₀ - innerLeadLog G r0 x₀))
          linarith
        have h2 := Complex.abs_re_le_norm (innerLeadLog G r0 x' - innerLeadLog G r0 x₀)
        rw [Complex.sub_re] at h2
        linarith
      have hexp32 : Real.exp (1 / 32) ≤ 32 / 31 := by
        refine (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_
        norm_num
      have hA_le : Real.exp (innerLeadLog G r0 x').re ≤
          32 / 31 * Real.exp (innerLeadLog G r0 x₀).re := by
        have hab := abs_le.mp hRe
        have hle : (innerLeadLog G r0 x').re ≤ (innerLeadLog G r0 x₀).re + 1 / 32 := by linarith
        calc Real.exp (innerLeadLog G r0 x').re
            ≤ Real.exp ((innerLeadLog G r0 x₀).re + 1 / 32) := Real.exp_le_exp.mpr hle
          _ = Real.exp (innerLeadLog G r0 x₀).re * Real.exp (1 / 32) := by rw [Real.exp_add]
          _ ≤ Real.exp (innerLeadLog G r0 x₀).re * (32 / 31) :=
              mul_le_mul_of_nonneg_left hexp32 (Real.exp_pos _).le
          _ = 32 / 31 * Real.exp (innerLeadLog G r0 x₀).re := by ring
      -- the margin at the base point `x₀`
      have hroom0 : (P.pointAt j x₀) ∈ additiveGeomRoom hmodel X G := hx₀.2
      have hslot0 : (P.pointAt j x₀).1 (slotRho m) = P.argument (slotRho m) x₀ := by
        have := pointAt_slotRho_add hmodel X G j x₀ 0 hnotE (fun _ _ => rfl)
        simpa using this
      have J0 := primary_smallArgs_zero_pow hmodel X G hG0 (P.pointAt j x₀)
        (by linarith [hroom0.2.1]) (by linarith [hroom0.2.2.1])
      rw [hslot0] at J0
      have K0 := norm_argument_slotRho_pow hmodel X G hG0 x₀
      have hm : ‖additiveSmallArgs hmodel X G (P.pointAt j x₀) 0‖ ^ X.denominator *
          Real.exp (outerLeadLog hmodel G x₀).re < 16 * ‖chartClock0Val G x₀‖ := hmargin
      rw [← hgq x₀] at hm
      have hθ0 := one_add_norm_bounds hroom0.2.1.le
      have hθ0' := one_add_norm_bounds hroom0.2.2.1.le
      have hθ := one_add_norm_bounds hθQ.le
      have hθ' := one_add_norm_bounds hθq.le
      -- the identity at the base point, then the margin there
      have L0 : ‖additiveSmallArgs hmodel X G (P.pointAt j x₀) 0‖ ^ X.denominator *
            Real.exp (outerLeadLog hmodel G x₀).re *
              ‖1 + additiveThetaQ hmodel G (P.pointAt j x₀)‖ =
          Real.exp (innerLeadLog G r0 x₀).re *
            ‖1 + additiveThetaInner G (P.pointAt j x₀)‖ := by
        linear_combination (Real.exp (outerLeadLog hmodel G x₀).re) * J0 +
          ‖1 + additiveThetaInner G (P.pointAt j x₀)‖ * K0
      have hZE0 : ‖additiveSmallArgs hmodel X G (P.pointAt j x₀) 0‖ ^ X.denominator *
            Real.exp (outerLeadLog hmodel G x₀).re *
              ‖1 + additiveThetaQ hmodel G (P.pointAt j x₀)‖ ≤
          16 * ‖q (g x₀, complexOrdinaryPart x₀)‖ *
            ‖1 + additiveThetaQ hmodel G (P.pointAt j x₀)‖ :=
        mul_le_mul_of_nonneg_right hm.le (norm_nonneg _)
      have hQ0u : 16 * ‖q (g x₀, complexOrdinaryPart x₀)‖ *
          ‖1 + additiveThetaQ hmodel G (P.pointAt j x₀)‖ ≤
          17 * ‖q (g x₀, complexOrdinaryPart x₀)‖ := by
        have := mul_le_mul_of_nonneg_left hθ0.2
          (by positivity : (0 : ℝ) ≤ 16 * ‖q (g x₀, complexOrdinaryPart x₀)‖)
        linarith
      have hB0 : Real.exp (innerLeadLog G r0 x₀).re * (15 / 16) ≤
          Real.exp (innerLeadLog G r0 x₀).re * ‖1 + additiveThetaInner G (P.pointAt j x₀)‖ :=
        mul_le_mul_of_nonneg_left (by linarith [hθ0'.1]) (Real.exp_pos _).le
      have hB0bd : Real.exp (innerLeadLog G r0 x₀).re ≤
          272 / 15 * ‖q (g x₀, complexOrdinaryPart x₀)‖ := by
        linarith
      -- the identity at the kernel point
      have L1 : ‖additiveSmallArgs hmodel X G ((P.pointAt j x').1 + v, complexOrdinaryPart x') 0‖ ^
            X.denominator * Real.exp (outerLeadLog hmodel G x').re *
              ‖1 + additiveThetaQ hmodel G ((P.pointAt j x').1 + v, complexOrdinaryPart x')‖ =
          Real.exp (innerLeadLog G r0 x').re *
            ‖1 + additiveThetaInner G ((P.pointAt j x').1 + v, complexOrdinaryPart x')‖ := by
        linear_combination (Real.exp (outerLeadLog hmodel G x').re) * I1 +
          ‖1 + additiveThetaInner G ((P.pointAt j x').1 + v, complexOrdinaryPart x')‖ * I2
      have hZE : ‖additiveSmallArgs hmodel X G ((P.pointAt j x').1 + v, complexOrdinaryPart x') 0‖ ^
            X.denominator * Real.exp (outerLeadLog hmodel G x').re ≤
          9 / 7 * Real.exp (innerLeadLog G r0 x').re := by
        have hW : 0 ≤ ‖additiveSmallArgs hmodel X G ((P.pointAt j x').1 + v, complexOrdinaryPart x') 0‖ ^
            X.denominator * Real.exp (outerLeadLog hmodel G x').re := by positivity
        have h1 := mul_le_mul_of_nonneg_left (by linarith [hθ.1] :
          (7 / 8 : ℝ) ≤ ‖1 + additiveThetaQ hmodel G ((P.pointAt j x').1 + v, complexOrdinaryPart x')‖) hW
        have h2 := mul_le_mul_of_nonneg_left (by linarith [hθ'.2] :
          ‖1 + additiveThetaInner G ((P.pointAt j x').1 + v, complexOrdinaryPart x')‖ ≤ (9 / 8 : ℝ))
          (Real.exp_pos (innerLeadLog G r0 x').re).le
        linarith
      have hbA : binAnchor p ≤ 2 * Real.exp (outerLeadLog hmodel G x').re :=
        binAnchor_le_two_exp_of_window hscmove hp'
      have hfin : ‖additiveSmallArgs hmodel X G ((P.pointAt j x').1 + v, complexOrdinaryPart x') 0‖ ^
            X.denominator * binAnchor p ≤
          ‖additiveSmallArgs hmodel X G ((P.pointAt j x').1 + v, complexOrdinaryPart x') 0‖ ^
            X.denominator * (2 * Real.exp (outerLeadLog hmodel G x').re) :=
        mul_le_mul_of_nonneg_left hbA (by positivity)
      linarith [hfin, hZE, hA_le, hB0bd, hQ0le, hQ'pos]
  -- The difference of the two kernels, and its extraction, on the small ball.
  have hdiff : ∀ x' ∈ Metric.ball x₀ (ρf * Real.exp (-(cf * t))), ∀ v : Fin P.count → ℂ,
      (∀ u, ¬ P.Early j u → v u = 0) → ‖v‖ ≤ ε * Real.exp (-(cf * t)) →
      AnalyticAt ℂ (fun y => additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p y -
          additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p₀ y)
        ((P.pointAt j x').1 + v, (g x', complexOrdinaryPart x')) ∧
      ‖additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p
            ((P.pointAt j x').1 + v, (g x', complexOrdinaryPart x')) -
          additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p₀
            ((P.pointAt j x').1 + v, (g x', complexOrdinaryPart x'))‖ ≤
        Mf * Real.exp (cf * t) := by
    intro x' hx' v hearly hv
    have hvb : ‖v‖ ≤ ε * Real.exp (-(c * t)) := hv.trans hεv
    obtain ⟨-, -, -, -, hqroom, hpanchors⟩ := hlocal x' (hsub_o hx')
    obtain ⟨hqanchor, hpoly⟩ := hpanchors p hp
    obtain ⟨hmid, hinv⟩ := hpoly v hvb hearly
    obtain ⟨hqanchor₀, hpoly₀⟩ := hpanchors p₀ hp₀
    obtain ⟨-, hinv₀⟩ := hpoly₀ v hvb hearly
    have hy := hwide _ hmid
    obtain ⟨-, hratio⟩ := hcore x' hx' v hearly hvb
    let y : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) :=
      ((P.pointAt j x').1 + v, (g x', complexOrdinaryPart x'))
    refine ⟨(hkernel_an y hy hqroom p hqanchor (hratio p hp)).sub
      (hkernel_an y hy hqroom p₀ hqanchor₀ (hratio p₀ hp₀)), ?_⟩
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    set ζ := additiveSmallArgs hmodel X G (y.1, y.2.2) with hζ
    set w := chartBoundedOrd G y.2.2 with hw
    set zi := invClockQ hmodel X G (y.1, y.2.2) with hzi
    have hsub : additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p y -
        additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p₀ y =
        U (y.1, y.2.2) *
          ((∑ r ∈ Finset.range (binOrderOuter X G word sign n' p),
              X.fringe word sign n' π r (binAnchor p) (q y.2) ζ w * zi ^ r) -
            ∑ r ∈ Finset.range (binOrderOuter X G word sign n' p₀),
              X.fringe word sign n' π r (binAnchor p₀) (q y.2) ζ w * zi ^ r) := by
      simp only [additivePrefix_outerFringeKernel]
      ring
    have hFDy : ‖(∑ r ∈ Finset.range (binOrderOuter X G word sign n' p),
              X.fringe word sign n' π r (binAnchor p) (q y.2) ζ w * zi ^ r) -
            ∑ r ∈ Finset.range (binOrderOuter X G word sign n' p₀),
              X.fringe word sign n' π r (binAnchor p₀) (q y.2) ζ w * zi ^ r‖ ≤
          Kd * Real.exp (-(cd₀ * Real.exp ((outerLeadLog hmodel G x₀).re - 1 / 8))) := by
      rcases le_total p p₀ with hle | hle
      · have hb := hanchor_low p hpI.1
        refine (hFD p p₀ hle (by omega) (q y.2) ζ w zi hqroom hqanchor hy.2.2.2 htarget.1.2
          (hratio p₀ hp₀) hb.2 hinv₀).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_left hb.1 hcd₀.le))) hKd
      · have hb := hanchor_low p₀ (by omega)
        rw [norm_sub_rev]
        refine (hFD p₀ p hle (by omega) (q y.2) ζ w zi hqroom hqanchor₀ hy.2.2.2 htarget.1.2
          (hratio p hp) hb.2 hinv).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_left hb.1 hcd₀.le))) hKd
    change ‖additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p y -
        additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p₀ y‖ ≤ _
    rw [hsub, norm_mul]
    calc _ ≤ M * (Kd * Real.exp (-(cd₀ * Real.exp ((outerLeadLog hmodel G x₀).re - 1 / 8)))) :=
          mul_le_mul (hUbd _ hmid) hFDy (norm_nonneg _) hM
      _ = Mf := by rw [hMf]; ring
      _ ≤ Mf * Real.exp (cf * t) :=
          le_mul_of_one_le_right hMf0 (Real.one_le_exp (mul_nonneg hcf ht))
  -- Analyticity of the two kernels at the band points, at the base point of each small ball.
  have han_at : ∀ p' ∈ Finset.Icc (p₀ - 1) (p₀ + 2), ∀ x' ∈ Metric.ball x₀ (ρf * Real.exp (-(cf * t))),
      AnalyticAt ℂ (additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p')
        ((P.pointAt j x').1, (g x', complexOrdinaryPart x')) := by
    intro p' hp' x' hx'
    have hz0 : ‖(0 : Fin (5 + 6 * m) → ℂ)‖ ≤ ε * Real.exp (-(c * t)) := by
      rw [norm_zero]
      exact mul_nonneg hε.le (Real.exp_pos _).le
    obtain ⟨-, hratio⟩ := hcore x' hx' 0 (fun _ _ => rfl) hz0
    obtain ⟨-, -, -, -, hqroom, hpanchors⟩ := hlocal x' (hsub_o hx')
    obtain ⟨hqanchor, hpoly⟩ := hpanchors p' hp'
    obtain ⟨hmid, -⟩ := hpoly 0 hz0 (fun _ _ => rfl)
    have hy := hwide _ hmid
    simpa using hkernel_an ((P.pointAt j x').1 + 0, (g x', complexOrdinaryPart x')) hy hqroom p'
      hqanchor (hratio p' hp')
  have hshiftf : ∀ x' ∈ Metric.ball x₀ (ρf * Real.exp (-(cf * t))), ∀ u,
      ‖P.shifted j u x'‖ ≤ Y * Real.exp (cf * t) := by
    intro x' hx' u
    have h1 := (hlocal x' (hsub_o hx')).2.1 u
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc_le ht)) (by linarith))
  have hbound := hlin Mf hMf0 (fun y => additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p y -
      additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p₀ y) g t x₀ ht
    (fun x' hx' => by
      have hordx : complexOrdinaryPart x' ∈ additiveGeomOrdDomain X G :=
        Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G])
          (hlocal x' (hsub_o hx')).1
      exact ⟨hordx, hgan x' hordx⟩)
    hdiff hshiftf x hx
  rw [paramExtract_sub P _ _ g j hj α x (han_at p hp x hx) (han_at p₀ hp₀ x hx)]
  refine hbound.trans (le_of_eq ?_)
  rw [hMf]
  have hcd : cd₀ * Real.exp ((outerLeadLog hmodel G x₀).re - 1 / 8) =
      cd₀ * Real.exp (-(1 / 8)) * Real.exp (outerLeadLog hmodel G x₀).re := by
    rw [sub_eq_add_neg, Real.exp_add]; ring
  rw [hcd]
  ring

end Hilbert16.AdditiveA
