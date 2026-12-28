import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.MatchSum
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TaylorHomogeneous
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-! # Truncation of the bounded formal kernels -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped ContDiff

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The slots of first index `σ(i)` entering the bounded formal kernels: `h_Q` and the blocks of the
logarithm of the outer clock. -/
def outerOrderSlots (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D) :
    Finset (Fin (5 + 6 * m)) :=
  (insert (slotHQ m) ((Finset.univ.filter fun u : Fin m => F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0).image (slotBlock 1)))

private lemma outerOrderSlots_mem_hq (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) : slotHQ m ∈ outerOrderSlots hmodel G := by
  simp [outerOrderSlots]

private lemma outerOrderSlots_mem_blockOne (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) {u : Fin m}
    (hu : F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0) :
    slotBlock 1 u ∈ outerOrderSlots hmodel G := by
  unfold outerOrderSlots
  apply Finset.mem_insert_of_mem
  apply Finset.mem_image.mpr
  refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩

private lemma outerOrderSlots_not_mem_ziInv (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) : slotZiInv m ∉ outerOrderSlots hmodel G := by
  intro h
  simp only [outerOrderSlots, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at h
  rcases h with h | ⟨u, _, h⟩
  · have := congrArg Fin.val h
    norm_num [slotHQ, slotZiInv] at this
  · have := congrArg Fin.val h
    simp [slotBlock, slotZiInv] at this
    omega

private lemma outerOrderSlots_not_mem_blockZero (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) (u : Fin m) :
    slotBlock 0 u ∉ outerOrderSlots hmodel G := by
  intro h
  simp only [outerOrderSlots, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at h
  rcases h with h | ⟨v, _, h⟩
  · have := congrArg Fin.val h
    simp [slotBlock, slotHQ] at this
  · have heq := congrArg Fin.val h
    simp [slotBlock] at heq
    omega

private lemma slotScale_hq {S : Finset (Fin (5 + 6 * m))} {c : ℂ}
    (y : Fin (5 + 6 * m) → ℂ) (h : slotHQ m ∈ S) :
    slotScale S c y (slotHQ m) = c * y (slotHQ m) := by
  simp [slotScale, h]

private lemma slotScale_ziInv {S : Finset (Fin (5 + 6 * m))} {c : ℂ}
    (y : Fin (5 + 6 * m) → ℂ) (h : slotZiInv m ∉ S) :
    slotScale S c y (slotZiInv m) = y (slotZiInv m) := by
  simp [slotScale, h]

private lemma slotScale_blockZero {S : Finset (Fin (5 + 6 * m))} {c : ℂ}
    (y : Fin (5 + 6 * m) → ℂ) (u : Fin m) (h : slotBlock 0 u ∉ S) :
    slotScale S c y (slotBlock 0 u) = y (slotBlock 0 u) := by
  simp [slotScale, h]

private lemma slotScale_blockOne {S : Finset (Fin (5 + 6 * m))} {c : ℂ}
    (y : Fin (5 + 6 * m) → ℂ) (u : Fin m) (h : slotBlock 1 u ∈ S) :
    slotScale S c y (slotBlock 1 u) = c * y (slotBlock 1 u) := by
  simp [slotScale, h]

private lemma additiveThetaQ_outerOrderSlots_scale (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) (c : ℂ) (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) :
    additiveThetaQ hmodel G (slotScale (outerOrderSlots hmodel G) c y.1, y.2) =
      additiveThetaQ hmodel G y := by
  have hzi := slotScale_ziInv (c := c) y.1 (outerOrderSlots_not_mem_ziInv hmodel G)
  have hsum :
      (∑ u : Fin m,
        if additiveOuterLeadNode hmodel G < u ∧
            (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0 then
          (( (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u /
              additiveOuterLeadCoeff hmodel G : ℝ) : ℂ) *
              slotScale (outerOrderSlots hmodel G) c y.1 (slotBlock 0 u)
        else 0) =
      ∑ u : Fin m,
        if additiveOuterLeadNode hmodel G < u ∧
            (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0 then
          (((G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u /
              additiveOuterLeadCoeff hmodel G : ℝ) : ℂ) * y.1 (slotBlock 0 u)
        else 0 := by
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hcond : additiveOuterLeadNode hmodel G < u ∧
        (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0
    · rw [if_pos hcond, if_pos hcond,
        slotScale_blockZero y.1 u (outerOrderSlots_not_mem_blockZero hmodel G u)]
    · rw [if_neg hcond, if_neg hcond]
  unfold additiveThetaQ
  dsimp only
  rw [hzi, hsum]

private lemma additiveSmallArgs_two_outerOrderSlots_scale (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (c : ℂ)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) :
    additiveSmallArgs hmodel X G (slotScale (outerOrderSlots hmodel G) c y.1, y.2) 2 =
      c * additiveSmallArgs hmodel X G y 2 := by
  have htheta := additiveThetaQ_outerOrderSlots_scale hmodel G c y
  have hhq := slotScale_hq (c := c) y.1 (outerOrderSlots_mem_hq hmodel G)
  let L (z : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) : ℂ :=
    z.1 (slotHQ m) *
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          (additiveChartExtension G).background z.2 (additiveOuterLeadNode hmodel G) +
          Complex.log (1 + additiveThetaQ hmodel G z)) +
      (∑ u : Fin m,
        if F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0 then
          (F.coefficient (additiveOuterLeadNode hmodel G) u : ℂ) * z.1 (slotBlock 1 u)
        else 0)
  have hsum :
      (∑ u : Fin m,
        if F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0 then
          (F.coefficient (additiveOuterLeadNode hmodel G) u : ℂ) *
            slotScale (outerOrderSlots hmodel G) c y.1 (slotBlock 1 u)
        else 0) =
      c * (∑ u : Fin m,
        if F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0 then
          (F.coefficient (additiveOuterLeadNode hmodel G) u : ℂ) * y.1 (slotBlock 1 u)
        else 0) := by
    calc
      _ = ∑ u : Fin m, c * (if F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0 then
            (F.coefficient (additiveOuterLeadNode hmodel G) u : ℂ) * y.1 (slotBlock 1 u)
          else 0) := by
        apply Finset.sum_congr rfl
        intro u hu
        by_cases hcoef : F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0
        · rw [if_pos hcoef, if_pos hcoef,
            slotScale_blockOne y.1 u (outerOrderSlots_mem_blockOne hmodel G hcoef)]
          ring
        · rw [if_neg hcoef, if_neg hcoef]
          simp
      _ = _ := by rw [← Finset.mul_sum]
  have hlin : L (slotScale (outerOrderSlots hmodel G) c y.1, y.2) = c * L y := by
    dsimp only [L]
    rw [hhq, htheta, hsum]
    ring
  unfold additiveSmallArgs
  rw [hc]
  change unitPower (-1 / (X.denominator : ℝ))
      (additiveThetaQ hmodel G (slotScale (outerOrderSlots hmodel G) c y.1, y.2)) *
      L (slotScale (outerOrderSlots hmodel G) c y.1, y.2) =
    c * (unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y) * L y)
  rw [htheta, hlin]
  ring

private def additiveBoundedInnerTerm (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℕ) (vExp : ℕ)
    (κ0 κ1 : ℕ) :
    (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ := fun y =>
  boundedPrefactorUnit hmodel X G π.1 vExp (y.1, y.2.2) *
    X.boundedFormal word sign n' π ![κ0, κ1]
      (chartClock0Ord G y.2.2) (chartBoundedOrd G y.2.2) *
    (y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ))
      (additiveThetaQ hmodel G (y.1, y.2.2))) ^ κ0 *
    (additiveSmallArgs hmodel X G (y.1, y.2.2) 2) ^ κ1

private lemma analyticAt_additiveBoundedInnerTerm (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℕ) (vExp κ0 κ1 : ℕ)
    (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n))
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ (additiveBoundedInnerTerm hmodel X G word sign n' π vExp κ0 κ1) y := by
  have htarget := additiveGeomOrdDomain_subset_target X G hy.1
  have hE_y : y.2.2 ∈ (additiveChartExtension G).domain := htarget.1.1.1.1.1
  have hc0_y : y.2.2 ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
  have hroom_y : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
  obtain ⟨hq_in, _⟩ := ordinary_clock0_mem_innerRoom_on_geomOrd X G hc sign hy.1
  have hqv : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartClock0Ord G z.2.2) y :=
    analyticAt_comp_of (analyticAt_proj22_local y) (analyticAt_chartClock0Ord G hc0_y)
  have haθQ := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveThetaQ hmodel X G hy.1)
  have hlogQ : AnalyticAt ℂ
      (fun z => Complex.log (1 + additiveThetaQ hmodel G (z.1, z.2.2))) y :=
    (analyticAt_const.add haθQ).clog
      (slitPlane_one_add_of_norm_lt_half (lt_trans hy.2.1 (by norm_num)))
  have hbg_i : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        (additiveChartExtension G).background z.2.2 (additiveOuterLeadNode hmodel G)) y :=
    analyticAt_comp_of (analyticAt_proj22_local y)
      ((additiveChartExtension G).background_analytic _ _ hE_y)
  have hpref : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        boundedPrefactorUnit hmodel X G π.1 vExp (z.1, z.2.2)) y := by
    exact ((analyticAt_const.mul hlogQ).cexp).mul
      (((analyticAt_const.add hbg_i).add hlogQ).pow _)
  have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveSmallArgs hmodel X G hy.1
      (lt_trans hy.2.1 (by norm_num)) (lt_trans hy.2.2.1 (by norm_num)))
  have hbnd : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G z.2.2) y :=
    analyticAt_comp_of (analyticAt_proj22_local y)
      (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
  have hslot0 : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => z.1 (slotHQ m)) y :=
    analyticAt_comp_of (analyticAt_fst (p := y))
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (5 + 6 * m) => ℂ)
        (slotHQ m)).analyticAt y.1)
  have hbf := X.boundedFormal_analytic word sign n' π ![κ0, κ1]
    (chartClock0Ord G y.2.2, chartBoundedOrd G y.2.2) ⟨hq_in, hroom_y⟩
  unfold additiveBoundedInnerTerm
  exact (((hpref.mul (analyticAt_comp_of (hqv.prod hbnd) hbf)).mul
    ((hslot0.mul ((analyticAt_const.mul hlogQ).cexp)).pow κ0)).mul
    (((analyticAt_pi_iff.mp hargs) 2).pow κ1))

private lemma additiveBoundedInnerTerm_outerOrderSlots_homogeneous (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℕ) (vExp κ0 κ1 : ℕ)
    (c : ℂ) (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) :
    additiveBoundedInnerTerm hmodel X G word sign n' π vExp κ0 κ1
        (slotScale (outerOrderSlots hmodel G) c y.1, y.2) =
      c ^ (κ0 + κ1) * additiveBoundedInnerTerm hmodel X G word sign n' π vExp κ0 κ1 y := by
  have htheta := additiveThetaQ_outerOrderSlots_scale hmodel G c (y.1, y.2.2)
  have hhq := slotScale_hq (c := c) y.1 (outerOrderSlots_mem_hq hmodel G)
  have hsmall := additiveSmallArgs_two_outerOrderSlots_scale hmodel X G hc c (y.1, y.2.2)
  have hpref :
      boundedPrefactorUnit hmodel X G π.1 vExp
          (slotScale (outerOrderSlots hmodel G) c y.1, y.2.2) =
        boundedPrefactorUnit hmodel X G π.1 vExp (y.1, y.2.2) := by
    simp [boundedPrefactorUnit, unitLogFactorQ, htheta]
  unfold additiveBoundedInnerTerm
  dsimp only
  rw [hpref, htheta, hhq, hsmall]
  simp only [mul_pow]
  rw [pow_add]
  ring

private theorem smallTaylorCoeffParam_finset_sum {p : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (y : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (β : Fin p → ℕ)
    (han : ∀ i ∈ s, AnalyticAt ℂ (f i) y) :
    smallTaylorCoeffParam (fun z => ∑ i ∈ s, f i z) y β =
      ∑ i ∈ s, smallTaylorCoeffParam (f i) y β := by
  classical
  unfold smallTaylorCoeffParam
  have hcont : ∀ i ∈ s,
      ContDiffAt ℂ (multiIndexList β).length (f i) y := by
    intro i hi
    exact (han i hi).contDiffAt.of_le (m := (multiIndexList β).length) le_top
  rw [iteratedFDeriv_fun_sum_apply hcont]
  simp only [ContinuousMultilinearMap.sum_apply]
  rw [Finset.sum_div]

private theorem smallTaylorCoeffParam_additiveBoundedInner (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℕ) (vExp B : ℕ)
    (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n))
    (β : Fin (5 + 6 * m) → ℕ)
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    smallTaylorCoeffParam (additiveBoundedInner hmodel X G word sign n' π vExp B) y β =
      ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
        smallTaylorCoeffParam
          (additiveBoundedInnerTerm hmodel X G word sign n' π vExp κ0 κ1) y β := by
  classical
  have hterm (κ0 κ1 : ℕ) :
      AnalyticAt ℂ (additiveBoundedInnerTerm hmodel X G word sign n' π vExp κ0 κ1) y :=
    analyticAt_additiveBoundedInnerTerm hmodel X G hc word sign n' π vExp κ0 κ1 y hy
  have houter : ∀ κ0 ∈ Finset.range B,
      AnalyticAt ℂ (fun z =>
        ∑ κ1 ∈ Finset.range B,
          additiveBoundedInnerTerm hmodel X G word sign n' π vExp κ0 κ1 z) y := by
    intro κ0 hκ0
    refine Finset.analyticAt_fun_sum _ fun κ1 hκ1 => ?_
    exact hterm κ0 κ1
  have hfun : additiveBoundedInner hmodel X G word sign n' π vExp B =
      fun z => ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
        additiveBoundedInnerTerm hmodel X G word sign n' π vExp κ0 κ1 z := by
    funext z
    change boundedPrefactorUnit hmodel X G π.1 vExp (z.1, z.2.2) *
        (∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
          X.boundedFormal word sign n' π ![κ0, κ1]
              (chartClock0Ord G z.2.2) (chartBoundedOrd G z.2.2) *
            (z.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ))
              (additiveThetaQ hmodel G (z.1, z.2.2))) ^ κ0 *
              (additiveSmallArgs hmodel X G (z.1, z.2.2) 2) ^ κ1) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro κ0 hκ0
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro κ1 hκ1
    simp [additiveBoundedInnerTerm, mul_assoc]
  rw [hfun]
  rw [smallTaylorCoeffParam_finset_sum (Finset.range B)
    (fun κ0 z => ∑ κ1 ∈ Finset.range B,
      additiveBoundedInnerTerm hmodel X G word sign n' π vExp κ0 κ1 z) y β houter]
  apply Finset.sum_congr rfl
  intro κ0 hκ0
  rw [smallTaylorCoeffParam_finset_sum (Finset.range B)
    (fun κ1 => additiveBoundedInnerTerm hmodel X G word sign n' π vExp κ0 κ1) y β
    (fun κ1 hκ1 => hterm κ0 κ1)]

private lemma slotBlock_decode_local (blk : Fin 6) (u : Fin m) :
    ((slotBlock blk u).val - 5) / m = blk.val ∧
      ((slotBlock blk u).val - 5) % m = u.val := by
  have hm : 0 < m := u.pos
  have h5 : (slotBlock blk u).val - 5 = u.val + m * blk.val := by
    change 5 + blk.val * m + u.val - 5 = u.val + m * blk.val
    rw [Nat.mul_comm blk.val m]
    omega
  rw [h5]
  exact ⟨by rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt u.isLt, zero_add],
    by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]⟩

private lemma slotBlock_not_lt_local (blk : Fin 6) (u : Fin m) :
    ¬ (slotBlock blk u).val < 5 := by
  simp [slotBlock]
  omega

private lemma additiveGeomExponent_slotBlock_local (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (blk : Fin 6)
    (u : Fin m) :
    additiveGeomExponent hmodel X G (slotBlock blk u) =
      additiveGeomBlockExp hmodel X G blk.val u := by
  obtain ⟨h1, h2⟩ := slotBlock_decode_local blk u
  unfold additiveGeomExponent
  rw [dif_neg (slotBlock_not_lt_local blk u)]
  dsimp only
  rw [h1]
  congr 1
  exact Fin.ext h2

private theorem outerOrderSlots_same_first_exponent (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (hFi : 0 < exponentOfCoordinates m
      (F.coefficient (additiveOuterLeadNode hmodel G))) :
    ∀ t ∈ outerOrderSlots hmodel G,
      flagFirstIndex (additiveGeomExponent hmodel X G t) =
        flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) ∧
      additiveGeomExponent hmodel X G t
          ⟨flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)),
            flagFirstIndex_lt_of_pos_local hFi⟩ =
        (1 / (X.denominator : ℝ)) *
          F.coefficient (additiveOuterLeadNode hmodel G)
            ⟨flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)),
              flagFirstIndex_lt_of_pos_local hFi⟩ := by
  classical
  intro t ht
  let i := additiveOuterLeadNode hmodel G
  let ν := F.coefficient i
  let s : Fin m := ⟨flagFirstIndex ν, flagFirstIndex_lt_of_pos_local hFi⟩
  have hspos : 0 < ν s := by
    simpa [s, ν, i] using flagFirstIndex_pos_local hFi
  have hdpos : 0 < (1 / (X.denominator : ℝ)) :=
    one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  have hscale : flagFirstIndex ((1 / (X.denominator : ℝ)) • ν) = flagFirstIndex ν :=
    (smul_pos_of_pos_local hdpos hFi).2
  have hHQ : additiveGeomExponent hmodel X G (slotHQ m) =
      (1 / (X.denominator : ℝ)) • ν := by
    simp [additiveGeomExponent, slotHQ, additiveGeomScalarExp, i, ν]
  have hHQcoord :
      ((1 / (X.denominator : ℝ)) • ν) s =
        (1 / (X.denominator : ℝ)) * ν s := by
    simp [Pi.smul_apply, smul_eq_mul]
  unfold outerOrderSlots at ht
  simp only [Finset.mem_insert] at ht
  rcases ht with htHQ | ht
  · subst t
    rw [hHQ]
    constructor
    · exact hscale
    · rw [hHQcoord]
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨u, hu, rfl⟩
    have hsu : s.val ≤ u.val := by
      by_contra hnot
      have hzero := flagFirstIndex_zero_of_lt_local u.isLt (Nat.lt_of_not_ge hnot)
      exact hu hzero
    have htri : F.coefficient u s = 0 := F.triangular u s hsu
    have hlead : 0 < ((1 / (X.denominator : ℝ)) • ν - F.coefficient u) s := by
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, htri, sub_zero]
      exact mul_pos hdpos hspos
    have hbefore : ∀ l : Fin m, l < s →
        ((1 / (X.denominator : ℝ)) • ν - F.coefficient u) l = 0 := by
      intro l hls
      have hlsNat : l.val < flagFirstIndex ν := by
        simpa [s] using (Fin.lt_iff_val_lt_val.mp hls)
      have hνl := flagFirstIndex_zero_of_lt_local l.isLt hlsNat
      have hFl : F.coefficient u l = 0 := F.triangular u l (by omega)
      simp [Pi.sub_apply, Pi.smul_apply, hνl, hFl]
    have hfirst :
        flagFirstIndex ((1 / (X.denominator : ℝ)) • ν - F.coefficient u) = s.val :=
      flagFirstIndex_eq_of_leading_local s hlead hbefore
    have hblock : additiveGeomExponent hmodel X G (slotBlock 1 u) =
        (1 / (X.denominator : ℝ)) • ν - F.coefficient u := by
      rw [additiveGeomExponent_slotBlock_local]
      simp [additiveGeomBlockExp, i, ν, hu]
    constructor
    · rw [hblock, hfirst]
    · rw [hblock, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, htri, sub_zero]

private theorem matchedSlots_sum_lt_matchesBoundAux {E : FlagChartExtension D}
    (P : FlagPresentation E) (hp : 0 < P.count) (j : ℕ) (hj : j ≤ m) (α : Space j)
    {β : Fin P.count → ℕ} (hβ : P.Matches j hj α β) (u : ℕ) (hu : u < j)
    (S : Finset (Fin P.count)) (hS : S.Nonempty) (e : ℝ) (he : 0 < e)
    (hSu : ∀ t ∈ S, flagFirstIndex (P.exponent t) = u ∧
      P.exponent t ⟨u, lt_of_lt_of_le hu hj⟩ = e) :
    (∑ t ∈ S, β t) < matchesBoundAux P j hj α (u + 1) := by
  classical
  let prev := matchesBoundAux P j hj α u
  let hum : u < m := lt_of_lt_of_le hu hj
  let numer : ℝ := |α ⟨u, hu⟩| +
    ∑ t : Fin P.count, (prev : ℝ) * |P.exponent t ⟨u, hum⟩|
  let same : ℝ := ∑ t : Fin P.count,
    if flagFirstIndex (P.exponent t) = u then
      (β t : ℝ) * P.exponent t ⟨u, hum⟩ else 0
  let lower : ℝ := ∑ t : Fin P.count,
    if flagFirstIndex (P.exponent t) < u then
      (β t : ℝ) * P.exponent t ⟨u, hum⟩ else 0
  obtain ⟨t₀, ht₀⟩ := hS
  have hfirst₀ : flagFirstIndex (P.exponent t₀) = u := (hSu t₀ ht₀).1
  have hexp₀ : P.exponent t₀ ⟨u, hum⟩ = e := by
    simpa using (hSu t₀ ht₀).2
  have hterm_nonneg (t : Fin P.count) :
      0 ≤ if flagFirstIndex (P.exponent t) = u then
        (β t : ℝ) * P.exponent t ⟨u, hum⟩ else 0 := by
    by_cases ht : flagFirstIndex (P.exponent t) = u
    · rw [if_pos ht]
      have hexp : 0 < P.exponent t ⟨u, hum⟩ := by
        have hpos := flagFirstIndex_pos_local (P.exponent_positive t)
        have hidx :
            (⟨flagFirstIndex (P.exponent t),
              flagFirstIndex_lt_of_pos_local (P.exponent_positive t)⟩ : Fin m) =
                ⟨u, hum⟩ := Fin.ext ht
        simpa [hidx] using hpos
      positivity
    · rw [if_neg ht]
  have hsel :
      (∑ t ∈ S, (β t : ℝ) * e) ≤ same := by
    calc
      _ = ∑ t ∈ S,
          (if flagFirstIndex (P.exponent t) = u then
            (β t : ℝ) * P.exponent t ⟨u, hum⟩ else 0) := by
        apply Finset.sum_congr rfl
        intro t ht
        obtain ⟨hfirst, hexp⟩ := hSu t ht
        rw [if_pos hfirst, hexp]
      _ ≤ ∑ t : Fin P.count,
          (if flagFirstIndex (P.exponent t) = u then
            (β t : ℝ) * P.exponent t ⟨u, hum⟩ else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun t ht hnot => hterm_nonneg t)
      _ = same := rfl
  have htotal :
      (∑ t : Fin P.count, (β t : ℝ) * P.exponent t ⟨u, hum⟩) = same + lower := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rcases lt_trichotomy (flagFirstIndex (P.exponent t)) u with hlt | heq | hgt
    · simp [same, lower, hlt, ne_of_lt hlt]
    · simp [same, lower, heq, show ¬ flagFirstIndex (P.exponent t) < u by omega]
    · have hzero : P.exponent t ⟨u, hum⟩ = 0 :=
        flagFirstIndex_zero_of_lt_local hum hgt
      simp [same, lower, hgt, ne_of_gt hgt, hzero]
  have hprev_bound (t : Fin P.count) (ht : flagFirstIndex (P.exponent t) < u) :
      β t ≤ prev :=
    matches_le_boundAux P j hj α hp hβ u (le_of_lt hu) t ht
  have hlower_abs : -lower ≤
      ∑ t : Fin P.count, (prev : ℝ) * |P.exponent t ⟨u, hum⟩| := by
    calc
      -lower ≤ |lower| := neg_le_abs _
      _ ≤ ∑ t : Fin P.count,
          |if flagFirstIndex (P.exponent t) < u then
            (β t : ℝ) * P.exponent t ⟨u, hum⟩ else 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t : Fin P.count, (prev : ℝ) * |P.exponent t ⟨u, hum⟩| := by
        apply Finset.sum_le_sum
        intro t ht
        by_cases hlt : flagFirstIndex (P.exponent t) < u
        · rw [if_pos hlt, abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (hprev_bound t hlt)) (abs_nonneg _)
        · rw [if_neg hlt, abs_zero]
          positivity
  have hsame_bound : same ≤ numer := by
    have heq := hβ.2 ⟨u, hu⟩
    change (∑ t : Fin P.count, (β t : ℝ) * P.exponent t ⟨u, hum⟩) =
      α ⟨u, hu⟩ at heq
    rw [htotal] at heq
    dsimp [same, lower, numer, prev] at *
    linarith [le_abs_self (α ⟨u, hu⟩)]
  have hcast : ((∑ t ∈ S, β t : ℕ) : ℝ) = ∑ t ∈ S, (β t : ℝ) := by
    simp
  have hmul : e * ((∑ t ∈ S, β t : ℕ) : ℝ) =
      ∑ t ∈ S, (β t : ℝ) * e := by
    rw [hcast, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    ring
  have hnumer : e * ((∑ t ∈ S, β t : ℕ) : ℝ) ≤ numer :=
    hmul.le.trans hsel
      |>.trans hsame_bound
  have hdiv : ((∑ t ∈ S, β t : ℕ) : ℝ) ≤ numer / e := by
    rw [le_div_iff₀ he]
    nlinarith
  have hceil : ((∑ t ∈ S, β t : ℕ) : ℝ) ≤ ⌈numer / e⌉₊ :=
    hdiv.trans (Nat.le_ceil _)
  have hceil_nat : (∑ t ∈ S, β t) ≤ ⌈numer / e⌉₊ := by
    exact_mod_cast hceil
  have hceil_lt : (∑ t ∈ S, β t) < ⌈numer / e⌉₊ + 1 := by
    omega
  have hsup : (⌈numer / e⌉₊ + 1 : ℕ) ≤ matchesBoundAux P j hj α (u + 1) := by
    simp only [matchesBoundAux, dif_pos hu]
    have hle := Finset.le_sup (f := fun t : Fin P.count =>
      if flagFirstIndex (P.exponent t) = u then
        max prev (⌈numer / P.exponent t ⟨u, hum⟩⌉₊ + 1) else prev)
      (Finset.mem_univ t₀)
    rw [if_pos hfirst₀, hexp₀] at hle
    exact (le_max_right _ _).trans hle
  exact lt_of_lt_of_le hceil_lt hsup

private lemma list_sum_finRange_local {p : ℕ} (f : Fin p → ℕ) :
    ((List.finRange p).map f).sum = ∑ i, f i := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      exact congrArg (fun n => f 0 + n) (ih (fun i => f i.succ))

private lemma multiIndexList_count_local {p : ℕ} (β : Fin p → ℕ) (t : Fin p) :
    (multiIndexList β).count t = β t := by
  unfold multiIndexList
  rw [List.count_flatMap]
  simp only [Function.comp_def]
  rw [list_sum_finRange_local]
  rw [Finset.sum_eq_single t (fun s _ hs => ?_) (fun ht => absurd (Finset.mem_univ t) ht)]
  · simp [List.count_replicate_self]
  · rw [List.count_replicate]
    simp [beq_iff_eq, hs]

private lemma list_card_filter_get_mem {p : ℕ} (L : List (Fin p))
    (S : Finset (Fin p)) :
    (Finset.univ.filter fun r : Fin L.length => L.get r ∈ S).card =
      ∑ t ∈ S, L.count t := by
  classical
  induction L with
  | nil => simp
  | cons a L ih =>
      have hcard :
          (Finset.univ.filter fun r : Fin (a :: L).length => (a :: L).get r ∈ S).card =
            (if a ∈ S then 1 else 0) +
              (Finset.univ.filter fun r : Fin L.length => L.get r ∈ S).card := by
        rw [Finset.card_filter, Finset.card_filter]
        erw [Fin.sum_univ_succ]
        simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
        by_cases ha : a ∈ S <;> simp [ha]
      have hsum : ∑ t ∈ S, (a :: L).count t =
          (if a ∈ S then 1 else 0) + ∑ t ∈ S, L.count t := by
        have hcnt (t : Fin p) :
            (a :: L).count t = (if a = t then 1 else 0) + L.count t := by
          rw [List.count_cons]
          by_cases h : a = t
          · subst t
            simp <;> omega
          · cases hab : (a == t) with
            | false => simp [hab, h]
            | true =>
              have heq : a = t := by simpa using hab
              exact (h heq).elim
        have hs : ∑ t ∈ S, (if a = t then 1 else 0) = (if a ∈ S then 1 else 0) := by
          by_cases ha : a ∈ S
          · rw [if_pos ha]
            rw [Finset.sum_eq_single a]
            · simp
            · intro t ht hta
              simp [Ne.symm hta]
            · simp [ha]
          · rw [if_neg ha]
            apply Finset.sum_eq_zero
            intro t ht
            have hne : a ≠ t := by
              intro hEq
              apply ha
              simpa [hEq] using ht
            simp [hne]
        calc
          _ = ∑ t ∈ S, ((if a = t then 1 else 0) + L.count t) := by
            apply Finset.sum_congr rfl
            intro t ht
            exact hcnt t
          _ = (∑ t ∈ S, (if a = t then 1 else 0)) + ∑ t ∈ S, L.count t :=
            by rw [Finset.sum_add_distrib]
          _ = _ := by rw [hs]
      rw [hcard, ih, hsum]

private lemma slotScale_single_local {p : ℕ} (S : Finset (Fin p)) (u : Fin p) :
    slotScale S 2 (Pi.single u 1) = (if u ∈ S then (2 : ℂ) else 1) • Pi.single u 1 := by
  ext t
  by_cases hu : u ∈ S <;> by_cases ht : t ∈ S
  · simp [slotScale, hu, ht, Pi.single_apply, smul_eq_mul]
  · have hne : t ≠ u := by
      intro hEq
      subst t
      exact ht hu
    simp [slotScale, hu, ht, Pi.single_apply, hne, smul_eq_mul]
  · have hne : t ≠ u := by
      intro hEq
      subst t
      exact hu ht
    simp [slotScale, hu, ht, Pi.single_apply, hne, smul_eq_mul]
  · simp [slotScale, hu, ht, Pi.single_apply, smul_eq_mul]

private theorem smallTaylorCoeffParam_eq_zero_of_homogeneous_local {p : ℕ}
    (f : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ) (S : Finset (Fin p)) (d : ℕ)
    (hom : ∀ (c : ℂ) (y : (Fin p → ℂ) × (ℂ × ComplexSpace n)),
      f (slotScale S c y.1, y.2) = c ^ d * f y)
    (y₀ : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (hy₀ : ∀ t ∈ S, y₀.1 t = 0)
    (hf : AnalyticAt ℂ f y₀) (β : Fin p → ℕ)
    (hβ : (∑ t ∈ S, β t) ≠ d) : smallTaylorCoeffParam f y₀ β = 0 := by
  classical
  let r := (multiIndexList β).length
  let L₁ : (Fin p → ℂ) →L[ℂ] (Fin p → ℂ) := ContinuousLinearMap.pi fun t =>
    (if t ∈ S then (2 : ℂ) else 1) •
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) t)
  let L : (Fin p → ℂ) × (ℂ × ComplexSpace n) →L[ℂ]
      (Fin p → ℂ) × (ℂ × ComplexSpace n) :=
    L₁.prodMap (ContinuousLinearMap.id ℂ (ℂ × ComplexSpace n))
  have hL₁_apply (z : Fin p → ℂ) : L₁ z = slotScale S 2 z := by
    funext t
    change (ContinuousLinearMap.pi (fun q : Fin p =>
      (if q ∈ S then (2 : ℂ) else 1) •
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) q)) z) t =
      slotScale S 2 z t
    rw [ContinuousLinearMap.pi_apply]
    by_cases ht : t ∈ S
    · simp [ht, slotScale, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    · simp [ht, slotScale, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hL_apply (z : (Fin p → ℂ) × (ℂ × ComplexSpace n)) :
      L z = (slotScale S 2 z.1, z.2) := by
    change (L₁ z.1, z.2) = (slotScale S 2 z.1, z.2)
    rw [hL₁_apply]
  have hL_y₀ : L y₀ = y₀ := by
    rw [hL_apply]
    apply Prod.ext
    · funext t
      by_cases ht : t ∈ S
      · simp [slotScale, ht, hy₀ t ht]
      · simp [slotScale, ht]
    · rfl
  let rset := (Finset.univ.filter fun j : Fin r => (multiIndexList β).get j ∈ S)
  have hrset : rset.card = ∑ t ∈ S, β t := by
    dsimp [rset]
    calc
      _ = ∑ t ∈ S, (multiIndexList β).count t := list_card_filter_get_mem _ S
      _ = ∑ t ∈ S, β t := by
        apply Finset.sum_congr rfl
        intro t ht
        exact multiIndexList_count_local β t
  have hcoeff_prod :
      (∏ j : Fin r, if (multiIndexList β).get j ∈ S then (2 : ℂ) else 1) =
        (2 : ℂ) ^ (∑ t ∈ S, β t) := by
    calc
      _ = ∏ j ∈ rset, (2 : ℂ) := by
        rw [show (∏ j : Fin r, if (multiIndexList β).get j ∈ S then (2 : ℂ) else 1) =
            ∏ j : Fin r, if j ∈ rset then (2 : ℂ) else 1 by
              apply Finset.prod_congr rfl
              intro j hj
              simp [rset]]
        rw [Finset.prod_ite_mem_eq]
      _ = (2 : ℂ) ^ rset.card := by simp
      _ = _ := by rw [hrset]
  let dirs : Fin r → (Fin p → ℂ) × (ℂ × ComplexSpace n) := fun j =>
    ((Pi.single ((multiIndexList β).get j) 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n))
  let dirScale : Fin r → ℂ := fun j =>
    if (multiIndexList β).get j ∈ S then 2 else 1
  have hL_dirs : ∀ j : Fin r, L (dirs j) = dirScale j • dirs j := by
    intro j
    rw [hL_apply]
    change (slotScale S 2
        (Pi.single ((multiIndexList β).get j) 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n)) =
      dirScale j •
        ((Pi.single ((multiIndexList β).get j) 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n))
    rw [slotScale_single_local]
    change ((if (multiIndexList β).get j ∈ S then (2 : ℂ) else 1) •
        (Pi.single ((multiIndexList β).get j) 1 : Fin p → ℂ),
          (0 : ℂ × ComplexSpace n)) =
      (if (multiIndexList β).get j ∈ S then (2 : ℂ) else 1) •
        ((Pi.single ((multiIndexList β).get j) 1 : Fin p → ℂ),
          (0 : ℂ × ComplexSpace n))
    rw [Prod.smul_mk, smul_zero]
  have hfAt : ContDiffAt ℂ r f y₀ :=
    hf.contDiffAt.of_le (m := r) le_top
  obtain ⟨U, hUopen, hy₀U, hfU⟩ :=
    (hf.contDiffAt (n := ω)).contDiffOn' (m := r) (by simp) (by simp)
  have hfU' : ContDiffOn ℂ r f U := by simpa [hy₀U] using hfU
  have hpreOpen : IsOpen (L ⁻¹' U) := hUopen.preimage L.continuous
  have hLy₀U : L y₀ ∈ U := by simpa [hL_y₀] using hy₀U
  have hLy₀pre : y₀ ∈ L ⁻¹' U := hLy₀U
  have hcompWithin := L.iteratedFDerivWithin_comp_right hfU'
    hUopen.uniqueDiffOn hpreOpen.uniqueDiffOn hLy₀U (i := r) le_rfl
  have hcompPre := iteratedFDerivWithin_of_isOpen (𝕜 := ℂ)
    (f := fun z => f (L z)) r hpreOpen (x := y₀) hLy₀pre
  have hcompF := iteratedFDerivWithin_of_isOpen (𝕜 := ℂ) (f := f)
    r hUopen (x := L y₀) hLy₀U
  have hcomp :
      iteratedFDeriv ℂ r (fun z => f (L z)) y₀ =
        (iteratedFDeriv ℂ r f (L y₀)).compContinuousLinearMap (fun _ => L) := by
    calc
      _ = iteratedFDerivWithin ℂ r (fun z => f (L z)) (L ⁻¹' U) y₀ := hcompPre.symm
      _ = _ := hcompWithin
      _ = _ := by rw [hcompF]
  have hhomFun : (fun z => f (L z)) = fun z => (2 : ℂ) ^ d * f z := by
    funext z
    rw [hL_apply]
    exact hom 2 z
  have hmulFun :
      iteratedFDeriv ℂ r (fun z => f (L z)) y₀ dirs =
        (2 : ℂ) ^ d * iteratedFDeriv ℂ r f y₀ dirs := by
    rw [hhomFun]
    have hscalar : (fun z => (2 : ℂ) ^ d * f z) = (2 : ℂ) ^ d • f := by
      funext z
      simp [smul_eq_mul]
    rw [hscalar, iteratedFDeriv_const_smul_apply hfAt]
    simp [smul_eq_mul]
  have hcompEval :
      iteratedFDeriv ℂ r (fun z => f (L z)) y₀ dirs =
        iteratedFDeriv ℂ r f y₀ (fun j => L (dirs j)) := by
    rw [hcomp, hL_y₀]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hdirsEval :
      iteratedFDeriv ℂ r f y₀ (fun j => L (dirs j)) =
        (∏ j : Fin r, dirScale j) • iteratedFDeriv ℂ r f y₀ dirs := by
    rw [show (fun j => L (dirs j)) = (fun j => dirScale j • dirs j) by
      funext j
      exact hL_dirs j]
    exact (iteratedFDeriv ℂ r f y₀).map_smul_univ dirScale dirs
  have hcoef_eq :
      (2 : ℂ) ^ (∑ t ∈ S, β t) * iteratedFDeriv ℂ r f y₀ dirs =
        (2 : ℂ) ^ d * iteratedFDeriv ℂ r f y₀ dirs := by
    calc
      _ = (∏ j : Fin r, dirScale j) • iteratedFDeriv ℂ r f y₀ dirs := by
        rw [← hcoeff_prod]
        simp [dirScale, smul_eq_mul]
      _ = iteratedFDeriv ℂ r f y₀ (fun j => L (dirs j)) := hdirsEval.symm
      _ = iteratedFDeriv ℂ r (fun z => f (L z)) y₀ dirs := hcompEval.symm
      _ = _ := hmulFun
  have hpow : (2 : ℂ) ^ (∑ t ∈ S, β t) ≠ (2 : ℂ) ^ d := by
    intro hpw
    have hpwnorm := congrArg (fun z : ℂ => ‖z‖) hpw
    have hpw' : (2 : ℝ) ^ (∑ t ∈ S, β t) = (2 : ℝ) ^ d := by
      simpa only [Complex.norm_pow, Complex.norm_ofNat] using hpwnorm
    exact hβ ((pow_right_injective₀ (by norm_num) (by norm_num)) hpw')
  have hiter : iteratedFDeriv ℂ r f y₀ dirs = 0 := by
    have hmul :
        ((2 : ℂ) ^ (∑ t ∈ S, β t) - (2 : ℂ) ^ d) *
            iteratedFDeriv ℂ r f y₀ dirs = 0 := by
      rw [sub_mul]
      exact sub_eq_zero.mpr hcoef_eq
    rcases mul_eq_zero.mp hmul with hfactor | hvalue
    · exact (sub_ne_zero.mpr hpow hfactor).elim
    · exact hvalue
  unfold smallTaylorCoeffParam
  rw [hiter, zero_div]

private theorem nestedRangeSquare_eq_of_vanishing {Bₛ Bₗ : ℕ} (hB : Bₛ ≤ Bₗ)
    (f : ℕ → ℕ → ℂ) (hzero : ∀ κ₀ κ₁, Bₛ ≤ κ₀ + κ₁ → f κ₀ κ₁ = 0) :
    (∑ κ₀ ∈ Finset.range Bₛ, ∑ κ₁ ∈ Finset.range Bₛ, f κ₀ κ₁) =
      ∑ κ₀ ∈ Finset.range Bₗ, ∑ κ₁ ∈ Finset.range Bₗ, f κ₀ κ₁ := by
  classical
  have hinner (κ₀ : ℕ) (hκ₀ : κ₀ ∈ Finset.range Bₛ) :
      (∑ κ₁ ∈ Finset.range Bₛ, f κ₀ κ₁) =
        ∑ κ₁ ∈ Finset.range Bₗ, f κ₀ κ₁ := by
    apply Finset.sum_subset (Finset.range_mono hB)
    intro κ₁ hκ₁ hκ₁not
    have hκ₁small : Bₛ ≤ κ₁ := by
      have : ¬ κ₁ < Bₛ := by simpa using hκ₁not
      omega
    exact hzero κ₀ κ₁ (by omega)
  calc
    _ = ∑ κ₀ ∈ Finset.range Bₛ, ∑ κ₁ ∈ Finset.range Bₗ, f κ₀ κ₁ := by
      apply Finset.sum_congr rfl
      intro κ₀ hκ₀
      exact hinner κ₀ hκ₀
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono hB)
      intro κ₀ hκ₀ hκ₀not
      have hκ₀small : Bₛ ≤ κ₀ := by
        have : ¬ κ₀ < Bₛ := by simpa using hκ₀not
        omega
      have hterms : ∀ κ₁ ∈ Finset.range Bₗ, f κ₀ κ₁ = 0 := by
        intro κ₁ hκ₁
        exact hzero κ₀ κ₁ (by omega)
      apply Finset.sum_eq_zero
      intro κ₁ hκ₁
      exact hterms κ₁ hκ₁

private theorem additiveBoundedInnerCoeff_truncation (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℕ) (vExp : ℕ)
    (Bₛ Bₗ : ℕ) (hB : Bₛ ≤ Bₗ)
    (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n))
    (β : Fin (5 + 6 * m) → ℕ) (hβdeg : (∑ t ∈ outerOrderSlots hmodel G, β t) < Bₛ)
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G)
    (hyS : ∀ t ∈ outerOrderSlots hmodel G, y.1 t = 0) :
    smallTaylorCoeffParam
        (additiveBoundedInner hmodel X G word sign n' π vExp Bₛ) y β =
      smallTaylorCoeffParam
        (additiveBoundedInner hmodel X G word sign n' π vExp Bₗ) y β := by
  classical
  rw [smallTaylorCoeffParam_additiveBoundedInner hmodel X G hc word sign n' π vExp Bₛ y β hy,
    smallTaylorCoeffParam_additiveBoundedInner hmodel X G hc word sign n' π vExp Bₗ y β hy]
  apply nestedRangeSquare_eq_of_vanishing hB
  intro κ₀ κ₁ hsum
  have hneq : (∑ t ∈ outerOrderSlots hmodel G, β t) ≠ κ₀ + κ₁ := by omega
  have hhom := additiveBoundedInnerTerm_outerOrderSlots_homogeneous hmodel X G hc
    word sign n' π vExp κ₀ κ₁
  exact smallTaylorCoeffParam_eq_zero_of_homogeneous_local
    (additiveBoundedInnerTerm hmodel X G word sign n' π vExp κ₀ κ₁)
    (outerOrderSlots hmodel G) (κ₀ + κ₁)
    (fun c z => hhom c z) y hyS
    (analyticAt_additiveBoundedInnerTerm hmodel X G hc word sign n' π vExp κ₀ κ₁ y hy)
    β hneq

/-- After `σ(i)`, for an ordinary inner clock, the parameterized extraction of the bounded formal
kernel does not depend on its truncation order once the order exceeds the degree bound of the
matched multi-indices at `σ(i)`.

Proof sketch: write `s := σ(i)`, `S := outerOrderSlots hmodel G`. (1) Every `t ∈ S` has first index `s`
and `s`-th exponent `F_{i s}/d`: `slotHQ m` has exponent `(1/d) F_i` (`additiveGeomScalarExp`, idx `0`), a
block `slotBlock 1 u` with `F_{iu} ≠ 0` has `(1/d) F_i - F_u` (`additiveGeomBlockExp`, `blk = 1`; decode the
index as in `additiveGeom_argument_formulas`, `Pending/PrefixLeadJets/GeomArguments.lean`), `F_u` vanishes at the
indices `≤ u` and `u ≥ s` (`F_i` vanishes before `s`). (2) So for every `β` in `matchingFinset P j' hj' γ`
(`mem_matchingFinset_iff`) `Σ_{t ∈ S} β t < matchesBoundAux P j' hj' γ (s + 1) ≤ min B₁ B₂`
(`sum_matched_lt_matchesBoundAux`, `MatchSum.lean`). (3) `additiveBoundedInner … B` (`PrefixBallDefs.lean:45`) is
`Σ_{κ0, κ1 < B} g_κ` with `g_κ y := U(y) c_κ(y.2.2) h(y)^κ0 ζ₂(y)^κ1`, `h = y_{hQ} · unitPower (-1/d) Θ_Q`,
`ζ₂ = additiveSmallArgs … 2`; scaling the `S`-slots by `c` leaves `Θ_Q` (blocks `0`, `slotZiInv m`), `U`,
`c_κ` unchanged and multiplies `h` and `ζ₂` by `c` (`additiveSmallArgs`, ordinary case: `ζ₂ = uQm ·
(y_{hQ} L + Σ_u F_{iu} y_{block 1 u})`), so `g_κ (slotScale S c y.1, y.2) = c^(κ0+κ1) g_κ y`. (4) The two
kernels differ by `Σ_{κ ∈ [0,B₂)² \ [0,B₁)²} ± g_κ` with `κ0 + κ1 ≥ min B₁ B₂`; at the point
`((P.pointAt j' x).1, (qFn x, ord x))` (the `S`-slots are early at `j' > s`, hence zero) all `g_κ` are analytic
(`hroom`, as `analyticOnNhd_additiveBoundedInner_wide`, `Pending/PrefixBallOrdinary.lean:317`), so the Taylor
coefficients are additive (`iteratedFDeriv_sum`/`iteratedFDeriv_add_apply`) and each difference term has
coefficient `0` (`smallTaylorCoeffParam_eq_zero_of_homogeneous`, `TaylorHomogeneous.lean`). (5) Sum over
`matchingFinset` (`paramExtract`, `Finset.sum_congr`). Source: `06-additive.tex:1385–1434`. -/
theorem paramExtract_additiveBoundedInner_truncation (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℕ) (vExp : ℕ)
    (j' : ℕ) (hj' : j' ≤ m) (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j')
    (γ : Space j') (B₁ B₂ : ℕ)
    (h₁ : matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ B₁)
    (h₂ : matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ B₂)
    (qFn : ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt j' x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (additiveBoundedInner hmodel X G word sign n' π vExp B₁) qFn j' hj' γ x =
      paramExtract (additiveGeomPresentation hmodel X G)
        (additiveBoundedInner hmodel X G word sign n' π vExp B₂) qFn j' hj' γ x := by
  classical
  let P := additiveGeomPresentation hmodel X G
  let i := additiveOuterLeadNode hmodel G
  let s := flagFirstIndex (F.coefficient i)
  let S := outerOrderSlots hmodel G
  let y₀ : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) :=
    ((P.pointAt j' x).1, (qFn x, complexOrdinaryPart x))
  have hFi : 0 < exponentOfCoordinates m (F.coefficient i) :=
    (outerLead_coeff_pos_local hmodel G).1
  have hs_m : s < m := by
    dsimp [s, i]
    exact flagFirstIndex_lt_of_pos_local hFi
  have hs_j : s < j' := hs
  let e : ℝ := (1 / (X.denominator : ℝ)) *
    F.coefficient i ⟨s, hs_m⟩
  have he : 0 < e := by
    dsimp [e]
    exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos))
      (flagFirstIndex_pos_local hFi)
  have hPpos : 0 < P.count := by
    change 0 < 5 + 6 * m
    omega
  have hS : S.Nonempty := ⟨slotHQ m, outerOrderSlots_mem_hq hmodel G⟩
  have hSu : ∀ t ∈ S,
      flagFirstIndex (P.exponent t) = s ∧
        P.exponent t ⟨s, lt_of_lt_of_le hs_j hj'⟩ = e := by
    intro t ht
    obtain ⟨hfirst, hcoord⟩ :=
      outerOrderSlots_same_first_exponent hmodel X G hFi t ht
    constructor
    · simpa [P, s, i] using hfirst
    · simpa [P, e, s, i] using hcoord
  have hsumβ_lt (β : Fin P.count → ℕ) (hβ : β ∈ matchingFinset P j' hj' γ) :
      (∑ t ∈ S, β t) < matchesBoundAux P j' hj' γ (s + 1) := by
    have hmatch : P.Matches j' hj' γ β :=
      (mem_matchingFinset_iff P j' hj' γ hPpos β).mp hβ
    exact matchedSlots_sum_lt_matchesBoundAux P hPpos j' hj' γ hmatch s hs_j S hS e he hSu
  have hbelow1 (β : Fin P.count → ℕ) (hβ : β ∈ matchingFinset P j' hj' γ) :
      (∑ t ∈ S, β t) < B₁ := (hsumβ_lt β hβ).trans_le h₁
  have hbelow2 (β : Fin P.count → ℕ) (hβ : β ∈ matchingFinset P j' hj' γ) :
      (∑ t ∈ S, β t) < B₂ := (hsumβ_lt β hβ).trans_le h₂
  have hy₀ : (y₀.1, y₀.2.2) ∈ additiveGeomWideRoom hmodel X G := by
    simpa [y₀] using hroom
  have hy₀S : ∀ t ∈ S, y₀.1 t = 0 := by
    intro t ht
    have hEarly : P.Early j' t := by
      change flagFirstIndex (P.exponent t) < j'
      rw [(outerOrderSlots_same_first_exponent hmodel X G hFi t ht).1]
      exact hs_j
    change (if P.Early j' t then (0 : ℂ) else P.argument t x) = 0
    simp [hEarly]
  have hcoeffEq (β : Fin P.count → ℕ) (hβ : β ∈ matchingFinset P j' hj' γ) :
      smallTaylorCoeffParam
          (additiveBoundedInner hmodel X G word sign n' π vExp B₁) y₀ β =
        smallTaylorCoeffParam
          (additiveBoundedInner hmodel X G word sign n' π vExp B₂) y₀ β := by
    by_cases h12 : B₁ ≤ B₂
    · exact additiveBoundedInnerCoeff_truncation hmodel X G hc word sign n' π vExp
        B₁ B₂ h12 y₀ β (hbelow1 β hβ) hy₀ hy₀S
    · have h21 : B₂ ≤ B₁ := le_of_not_ge h12
      exact (additiveBoundedInnerCoeff_truncation hmodel X G hc word sign n' π vExp
        B₂ B₁ h21 y₀ β (hbelow2 β hβ) hy₀ hy₀S).symm
  unfold paramExtract
  apply Finset.sum_congr rfl
  intro β hβ
  rw [hcoeffEq β hβ]

end Hilbert16.AdditiveA
