import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3rDefs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3rKernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3rTruncation
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Truncation
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-! # The transition at the inner replacement of the infinite-anchor kernels -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Appending a coordinate does not change the charge when the outer lead coordinate is earlier. -/
private theorem p3p4_charge_snoc (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    {j : ℕ} (α : Space j) (c : ℝ) (hi : (additiveOuterLeadNode hmodel G).val < j) :
    additiveCharge hmodel G (Fin.snoc α c : Space (j + 1)) = additiveCharge hmodel G α := by
  have h' : (additiveOuterLeadNode hmodel G).val < j + 1 := Nat.lt_succ_of_lt hi
  have hidx : (⟨(additiveOuterLeadNode hmodel G).val, h'⟩ : Fin (j + 1)) =
      Fin.castSucc ⟨(additiveOuterLeadNode hmodel G).val, hi⟩ := rfl
  unfold additiveCharge
  rw [dif_pos h', dif_pos hi, hidx, Fin.snoc_castSucc]

/-- The matching bounds are monotone in the order index. -/
private theorem p3p4_mba_le {E : FlagChartExtension D} (P : FlagPresentation E)
    (hp : 0 < P.count) (j : ℕ) (hj : j ≤ m) (α : Space j) {u v : ℕ} (h : u ≤ v) :
    matchesBoundAux P j hj α u ≤ matchesBoundAux P j hj α v :=
  monotone_nat_of_le_succ (matchesBoundAux_mono P j hj α hp) h

/-- Appending a coordinate leaves the matching bounds below the old length unchanged. -/
private theorem p3p4_mba_snoc {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (hj : j + 1 ≤ m) (α : Space j) (a : ℝ) (u : ℕ) (hu : u ≤ j) :
    matchesBoundAux P (j + 1) hj (Fin.snoc α a : Space (j + 1)) u =
      matchesBoundAux P j (Nat.le_of_succ_le hj) α u := by
  induction u with
  | zero => simp [matchesBoundAux]
  | succ u ih =>
    have hu' : u < j := by omega
    have hlt : u < j + 1 := by omega
    have hcoord : (Fin.snoc α a : Space (j + 1)) ⟨u, hlt⟩ = α ⟨u, hu'⟩ := by
      simp [Fin.snoc, hu']
    simp only [matchesBoundAux, dif_pos hlt, dif_pos hu', ih (by omega), hcoord]

/-- Subtracting a restricted shift from an appended label appends the last coordinate of the shift. -/
private theorem p3p4_snoc_sub {j : ℕ} (hj1 : j + 1 ≤ m) (α : Space j) (c : ℝ) (ν : Space m) :
    (Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν =
      Fin.snoc (α - restrictSpacePrefix j (Nat.le_of_succ_le hj1) ν)
        (c - ν ⟨j, Nat.lt_of_succ_le hj1⟩) := by
  funext u
  induction u using Fin.lastCases with
  | last => simp [restrictSpacePrefix]
  | cast i => simp [restrictSpacePrefix]

/-- The Taylor coefficient of a difference is the difference of the Taylor coefficients. -/
private theorem p3p4_stc_sub {p : ℕ} (f g : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (y : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (β : Fin p → ℕ)
    (hf : ContDiffAt ℂ (multiIndexList β).length f y) (hg : ContDiffAt ℂ (multiIndexList β).length g y) :
    smallTaylorCoeffParam (fun z => f z - g z) y β =
      smallTaylorCoeffParam f y β - smallTaylorCoeffParam g y β := by
  unfold smallTaylorCoeffParam
  have hsub : iteratedFDeriv ℂ (multiIndexList β).length (fun z => f z - g z) y =
      iteratedFDeriv ℂ (multiIndexList β).length f y - iteratedFDeriv ℂ (multiIndexList β).length g y :=
    iteratedFDeriv_sub_apply hf hg
  rw [hsub, ContinuousMultilinearMap.sub_apply, sub_div]

/-- The parameterized extraction is additive in kernels analytic at the extraction point. -/
private theorem p3p4_pe_sub (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D)
    (f g : (Fin (additiveGeomPresentation hmodel X G).count → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (qFn : ComplexSpace (n + k) → ℂ) (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hf : AnalyticAt ℂ f (((additiveGeomPresentation hmodel X G).pointAt j x).1, (qFn x, complexOrdinaryPart x)))
    (hg : AnalyticAt ℂ g (((additiveGeomPresentation hmodel X G).pointAt j x).1, (qFn x, complexOrdinaryPart x))) :
    paramExtract (additiveGeomPresentation hmodel X G) (fun z => f z - g z) qFn j hj α x =
      paramExtract (additiveGeomPresentation hmodel X G) f qFn j hj α x -
        paramExtract (additiveGeomPresentation hmodel X G) g qFn j hj α x := by
  unfold paramExtract
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [p3p4_stc_sub f g _ β hf.contDiffAt hg.contDiffAt, sub_mul]

/-- The bin bumps reduce a finite sum over the integers to a sum over a finite window. -/
private theorem p3p4_bump_Icc (u : ℝ) (f : ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * f p) =
      ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) * f p := by
  have h := finsum_binBump_mul u f
  simpa [Complex.real_smul] using h

/-- The bin bumps sum to one on their window. -/
private theorem p3p4_sum_Icc (u : ℝ) :
    ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) = 1 := by
  have h1 : ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), binBump (u - p) = 1 := by
    have h := finsum_binBump_mul u (fun _ : ℤ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at h
    rw [← h]
    exact finsum_binBump_eq_one u
  have hc : (∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ)) =
      ((∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), binBump (u - p) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hc, h1]
  simp

/-- A parent constant minus bin-weighted children equals the bin-weighted difference, since the bins sum to one. -/
private theorem p3p4_alg {ι : Type*} (u : ℝ) (P : ℂ) (T : Finset ι) (ec : ι → ℂ) (Z : ι → ℤ → ℂ) :
    P - ∑ c ∈ T, ec c * (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * Z c p) =
      ∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * (P - ∑ c ∈ T, ec c * Z c p) := by
  simp only [p3p4_bump_Icc]
  have hR : ∀ p : ℤ, (binBump (u - p) : ℂ) * (P - ∑ c ∈ T, ec c * Z c p) =
      (binBump (u - p) : ℂ) * P - ∑ c ∈ T, ec c * ((binBump (u - p) : ℂ) * Z c p) := by
    intro p
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by ring
  simp only [hR]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, p3p4_sum_Icc u, one_mul]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- Pointwise assembly of the parent split and the children conversion over a finite index set. -/
private theorem p3p4_pointwise {ι κ : Type*} (S : Finset ι) (T : Finset κ) (ec : κ → ℂ)
    (A D Pa : ι → ℂ) (Z W : κ → ι → ℂ)
    (hAD : ∀ e ∈ S, A e + D e = Pa e) (hWZ : ∀ c ∈ T, ∀ e ∈ S, W c e = Z c e) :
    (∑ e ∈ S, Pa e) - ∑ c ∈ T, ec c * ∑ e ∈ S, Z c e =
      ((∑ e ∈ S, A e) - ∑ c ∈ T, ec c * ∑ e ∈ S, W c e) + ∑ e ∈ S, D e := by
  have h1 : (∑ e ∈ S, A e) + ∑ e ∈ S, D e = ∑ e ∈ S, Pa e := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hAD
  have h2 : ∑ c ∈ T, ec c * ∑ e ∈ S, W c e = ∑ c ∈ T, ec c * ∑ e ∈ S, Z c e :=
    Finset.sum_congr rfl fun c hc => by
      rw [Finset.sum_congr rfl fun e he => hWZ c hc e he]
  rw [h2]
  linear_combination -h1

/-- The parameterized extraction does not depend on the second coordinate of the parameter slot
when the kernel does not read it. -/
private theorem p3p4_qFn {E : FlagChartExtension D} (P : FlagPresentation E)
    (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (hf : ∀ (v : Fin P.count → ℂ) (q q' : ℂ) (w : ComplexSpace n), f (v, (q, w)) = f (v, (q', w)))
    (qFn₁ qFn₂ : ComplexSpace (n + k) → ℂ) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (x : ComplexSpace (n + k)) :
    paramExtract P f qFn₁ j hj α x = paramExtract P f qFn₂ j hj α x := by
  unfold paramExtract
  refine Finset.sum_congr rfl fun β _ => ?_
  unfold smallTaylorCoeffParam
  have hτ : (fun z : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) =>
      f (z + ((0 : Fin P.count → ℂ), (qFn₁ x - qFn₂ x, (0 : ComplexSpace n))))) = f := by
    funext z
    obtain ⟨v, q, w⟩ := z
    have h := hf v (q + (qFn₁ x - qFn₂ x)) q w
    simpa using h
  have hy : ((P.pointAt j x).1, (qFn₁ x, complexOrdinaryPart x)) =
      ((P.pointAt j x).1, (qFn₂ x, complexOrdinaryPart x)) +
        ((0 : Fin P.count → ℂ), (qFn₁ x - qFn₂ x, (0 : ComplexSpace n))) := by
    refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
    show qFn₁ x = qFn₂ x + (qFn₁ x - qFn₂ x)
    ring
  rw [hy, ← iteratedFDeriv_comp_add_right, hτ]

/-- The infinite-anchor inner function of a primary inner clock is holomorphic on the wide room
with inner clock in the inner room of the charge data. -/
private theorem p3p4_analytic_inner (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp B : ℕ) :
    AnalyticOnNhd ℂ (additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp B)
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧
        y.2.1 ∈ additiveInnerRoom X.threshold X.angle sign} := by
  intro y hy
  unfold additiveInfiniteInner
  have htarget := additiveGeomOrdDomain_subset_target X G hy.1.1
  have hroom_y : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
  have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveSmallArgs hmodel X G hy.1.1
      (lt_trans hy.1.2.1 (by norm_num)) (lt_trans hy.1.2.2.1 (by norm_num)))
  have htail : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        chargeTail (additiveSmallArgs hmodel X G (z.1, z.2.2))) y := by
    apply analyticAt_pi_iff.mpr
    intro idx
    fin_cases idx
    · exact (analyticAt_pi_iff.mp hargs) 2
    · exact (analyticAt_pi_iff.mp hargs) 3
    · exact (analyticAt_pi_iff.mp hargs) 4
  have htail_ball :
      chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)) ∈ Metric.ball 0 X.radius := by
    have hb5 := hy.1.2.2.2
    rw [Metric.mem_ball, dist_zero_right] at hb5 ⊢
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_ |>.trans_lt hb5
    intro idx
    fin_cases idx
    · exact norm_le_pi_norm _ 2
    · exact norm_le_pi_norm _ 3
    · exact norm_le_pi_norm _ 4
  have hbnd : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G z.2.2) y :=
    analyticAt_comp_of (analyticAt_proj22_local y)
      (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
  have hq_snd : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => z.2.1) y :=
    analyticAt_comp_of (analyticAt_snd (p := y)) (analyticAt_fst (p := y.2))
  refine (analyticAt_largePrefactorUnit hmodel X G r0 π uExp vExp hy.1).mul
    (Finset.analyticAt_fun_sum _ fun jQ _ =>
      Finset.analyticAt_fun_sum _ fun κ0 _ =>
        Finset.analyticAt_fun_sum _ fun κ1 _ => ?_)
  have hinf := X.infinite_analytic word sign n' π jQ ![κ0, κ1]
    (y.2.1, chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)),
      chartBoundedOrd G y.2.2) ⟨hy.2, htail_ball, hroom_y⟩
  exact ((((analyticAt_comp_of (hq_snd.prod (htail.prod hbnd)) hinf).mul
    (((analyticAt_pi_iff.mp hargs) 0).pow κ0)).mul
    (((analyticAt_pi_iff.mp hargs) 1).pow κ1)).mul
    ((analyticAt_invClockQ hmodel X G hy.1).pow jQ))

/-- Splitting the infinite-anchor kernel of a parent at a bin into the formal kernel and the difference. -/
private theorem p3p4_parent_split (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (r0 : Fin G.primaryCount) (uExp vExp B : ℕ) (p : ℤ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt j x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G)
    (hq : chartClock0Val G x ∈ additiveInnerRoom X.threshold X.angle sign) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp B) (chartClock0Val G) j hj α x =
      paramExtract (additiveGeomPresentation hmodel X G)
          (additiveInfiniteFormalKernel hmodel X G word sign n' π r0 uExp vExp B p) (chartClock0Val G) j hj α x +
        paramExtract (additiveGeomPresentation hmodel X G)
          (fun y => additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp B y -
            additiveInfiniteFormalKernel hmodel X G word sign n' π r0 uExp vExp B p y)
          (chartClock0Val G) j hj α x := by
  have hin := p3p4_analytic_inner hmodel X G r0 word sign n' π uExp vExp B
    (((additiveGeomPresentation hmodel X G).pointAt j x).1, (chartClock0Val G x, complexOrdinaryPart x))
    ⟨hroom, hq⟩
  have hfo := analyticOnNhd_additiveInfiniteFormalKernel_wideRoom hmodel X G word sign n' π r0 uExp vExp B p
    (((additiveGeomPresentation hmodel X G).pointAt j x).1, (chartClock0Val G x, complexOrdinaryPart x))
    hroom
  rw [p3p4_pe_sub hmodel X G _ _ (chartClock0Val G) j hj α x hin hfo]
  ring

/-- The third branch of the prefix value on the band of the primary lead, with the infinite-anchor
kernel and the inner clock in the parameter slot. -/
private theorem p3p4_parent_nested (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hlj : j = (primaryLead (G.primary r0)).val)
    (hr : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) < j)
    (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
        ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
          flagShiftFrom (additiveChartExtension G) j
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ) x *
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ (complexOrdinaryPart x) *
            paramExtract (additiveGeomPresentation hmodel X G)
              (additiveInfiniteInner hmodel X G r0 word sign (additiveCharge hmodel G α) π
                (logChoiceUnitCount γ) (logChoiceUnitCount δ)
                (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
                  (α - restrictSpacePrefix j hj
                    (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) j + 1))
              (chartClock0Val G) j hj
              (α - restrictSpacePrefix j hj
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) x := by
  unfold additivePrefixValue
  rw [hc]
  dsimp only
  have h1 : ¬ (j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))))) :=
    fun h => absurd (le_trans h (min_le_right _ _)) (not_le.mpr hr)
  have h2 : ¬ ((primaryLead (G.primary r0)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) := by
    intro h
    omega
  have h3 : j ≤ (primaryLead (G.primary r0)).val := le_of_eq hlj
  rw [if_neg h1, if_neg h2, if_pos h3]
  rfl

/-- The third-branch prefix value written as a sum over the large term index. -/
private theorem p3p4_parent (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hlj : j = (primaryLead (G.primary r0)).val)
    (hr : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) < j)
    (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ e ∈ largeTermIndex X word sign (additiveCharge hmodel G α),
        largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2
            (complexOrdinaryPart x) *
          (flagShiftFrom (additiveChartExtension G) j
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2) x *
            paramExtract (additiveGeomPresentation hmodel X G)
              (additiveInfiniteInner hmodel X G r0 word sign (additiveCharge hmodel G α) e.1
                (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
                (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
                  (α - restrictSpacePrefix j hj
                    (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2)) j + 1))
              (chartClock0Val G) j hj
              (α - restrictSpacePrefix j hj
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2)) x) := by
  rw [p3p4_parent_nested hmodel X G word sign hc j hj α hlj hr x]
  simp only [largeTermIndex, Finset.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  ring

/-- The fourth branch of the prefix value on a band after the primary lead, with the formal inner kernels
and the parameter slot equal to zero (nested form). -/
private theorem p3p4_child_nested (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hl : (primaryLead (G.primary r0)).val < j)
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hsl : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))))
    (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - p) : ℂ) *
        ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
          ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
            flagShiftFrom (additiveChartExtension G) j
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ) x *
              largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ (complexOrdinaryPart x) *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_innerFormalKernel hmodel X G word sign (additiveCharge hmodel G α) π r0
                  (logChoiceUnitCount γ) (logChoiceUnitCount δ)
                  (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
                    (α - restrictSpacePrefix j hj
                      (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) j + 1) p)
                (fun _ => 0) j hj
                (α - restrictSpacePrefix j hj
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) x := by
  unfold additivePrefixValue
  rw [hc]
  dsimp only
  have h1 : ¬ (j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))))) :=
    fun h => absurd (le_trans h (min_le_left _ _)) (not_le.mpr hl)
  have h2 : ¬ ((primaryLead (G.primary r0)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :=
    fun h => absurd h.2 (not_le.mpr hs)
  have h3 : ¬ (j ≤ (primaryLead (G.primary r0)).val) := not_le.mpr hl
  rw [if_neg h1, if_neg h2, if_neg h3, if_pos hsl]
  rfl

/-- The fourth-branch prefix value written as a bin series over the large term index. -/
private theorem p3p4_child_sigma (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (J : ℕ) (hJ : J ≤ m) (hl : (primaryLead (G.primary r0)).val < J)
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < J)
    (hsl : J ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))))
    (x : ComplexSpace (n + k)) (α : Space J) :
    additivePrefixValue hmodel X G word sign J hJ α x =
      ∑ᶠ p : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - p) : ℂ) *
        ∑ e ∈ largeTermIndex X word sign (additiveCharge hmodel G α),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) J
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_innerFormalKernel hmodel X G word sign (additiveCharge hmodel G α) e.1 r0
                  (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
                  (matchesBoundAux (additiveGeomPresentation hmodel X G) J hJ
                    (α - restrictSpacePrefix J hJ
                      (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2)) J + 1) p)
                (fun _ => 0) J hJ
                (α - restrictSpacePrefix J hJ
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2)) x) := by
  rw [p3p4_child_nested hmodel X G word sign hc J hJ α hl hs hsl x]
  refine finsum_congr fun p => ?_
  congr 1
  simp only [largeTermIndex, Finset.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  ring

/-- On a child band, the prefix formal kernel of the fourth branch, with the parameter slot equal to zero,
has the same extraction as the infinite-anchor formal kernel with the inner clock in the parameter slot,
at the parent's order.

Proof sketch: the parameter change `p3p4_qFn`; truncation of the order at `j + 1` to the parent's order
(`paramExtract_additivePrefix_innerFormalKernel_truncation`, both orders above the bound at `s + 1`); and
`paramExtract_innerFormalKernel_eq_infiniteFormalKernel` at `j + 1` with `r + 1 ≤ j`. The bound
`matchesBoundAux (j+1) γ' u = matchesBoundAux j α' u` for `u ≤ j` is `matchesBoundAux_snoc` after the
decomposition `snoc α c - restrict = snoc (α - restrict) (c - ν_j)`. -/
private theorem p3p4_child_conv (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m) (hj1 : j + 1 ≤ m) (α : Space j) (c : ℝ) (p : ℤ)
    (x : ComplexSpace (n + k))
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hr : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) < j)
    (hroom₁ : (((additiveGeomPresentation hmodel X G).pointAt (j + 1) x).1,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (additivePrefix_innerFormalKernel hmodel X G word sign n' π r0 (logChoiceUnitCount γ)
          (logChoiceUnitCount δ)
          (matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
            ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1
              (largePrefactorShift hmodel X G r0 n' π γ δ)) (j + 1) + 1) p)
        (fun _ => 0) (j + 1) hj1
        ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1
          (largePrefactorShift hmodel X G r0 n' π γ δ)) x =
      paramExtract (additiveGeomPresentation hmodel X G)
        (additiveInfiniteFormalKernel hmodel X G word sign n' π r0 (logChoiceUnitCount γ)
          (logChoiceUnitCount δ)
          (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
            (α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)) j + 1) p)
        (chartClock0Val G) (j + 1) hj1
        ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1
          (largePrefactorShift hmodel X G r0 n' π γ δ)) x := by
  have hp : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  set s := flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) with hsdef
  set rr := flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) with hrdef
  set P := additiveGeomPresentation hmodel X G with hP
  set ν := largePrefactorShift hmodel X G r0 n' π γ δ with hν
  set γ' : Space (j + 1) := (Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν with hγ'
  set α' : Space j := α - restrictSpacePrefix j hj ν with hα'
  set Bp : ℕ := matchesBoundAux P (j + 1) hj1 γ' (j + 1) + 1 with hBp
  set Be : ℕ := matchesBoundAux P j hj α' j + 1 with hBe
  have hkey : ∀ u : ℕ, u ≤ j →
      matchesBoundAux P (j + 1) hj1 γ' u = matchesBoundAux P j hj α' u := by
    intro u hu
    rw [hγ', hα', p3p4_snoc_sub hj1 α c ν]
    exact p3p4_mba_snoc P j hj1 _ _ u hu
  have hA' : matchesBoundAux P (j + 1) hj1 γ' (s + 1) ≤ Bp :=
    le_trans (p3p4_mba_le P hp (j + 1) hj1 γ' (show s + 1 ≤ j + 1 by omega)) (Nat.le_succ _)
  have hA : matchesBoundAux P (j + 1) hj1 γ' (s + 1) ≤ Be := by
    rw [hkey (s + 1) (by omega)]
    exact le_trans (p3p4_mba_le P hp j hj α' (show s + 1 ≤ j by omega)) (Nat.le_succ _)
  have hB : matchesBoundAux P (j + 1) hj1 γ' (rr + 1) ≤ Be := by
    rw [hkey (rr + 1) (by omega)]
    exact le_trans (p3p4_mba_le P hp j hj α' (show rr + 1 ≤ j by omega)) (Nat.le_succ _)
  rw [p3p4_qFn P (additivePrefix_innerFormalKernel hmodel X G word sign n' π r0 (logChoiceUnitCount γ)
      (logChoiceUnitCount δ) Bp p) (fun _ _ _ _ => rfl) (fun _ => 0) (chartClock0Val G) (j + 1) hj1 γ' x]
  rw [paramExtract_additivePrefix_innerFormalKernel_truncation hmodel X G word sign n' π r0
    (logChoiceUnitCount γ) (logChoiceUnitCount δ) p (j + 1) hj1 (show s < j + 1 by omega) γ' Bp Be
    hA' hA (chartClock0Val G) x hroom₁]
  exact paramExtract_innerFormalKernel_eq_infiniteFormalKernel hmodel X G hc word sign n' π
    (logChoiceUnitCount γ) (logChoiceUnitCount δ) Be p (j + 1) hj1 (show rr < j + 1 by omega) γ' hB
    (chartClock0Val G) x hroom₁

/-- At the band `l` of a primary inner clock with `r < l` (the parent on the infinite-anchor branch, the children
on the inner-binned formal branch), at points of the ordinary ball whose band points lie in the wide room and
whose inner clock lies in the inner room: the transition function is, in the inner bins, the family transition of
the profile-truncated formal kernels (with the inner clock in the parameter slot) at the parent's order, plus the
extraction at the band `l` of the difference of the infinite-anchor kernel and that formal kernel.

Proof sketch: `additiveTransitionFun_later_eq` (`LaterValues.lean`). The parent is the third primary branch of
`additivePrefixValue` at `j = l` (`PrefixShifts.lean:190`; `¬ j ≤ min l r` since `r < l`, `¬ (l < j ∧ j ≤ s)`,
`j ≤ l`), with kernel `additiveInfiniteInner … B_e` and parameter `chartClock0Val G` (as in
`additiveTransitionFun_P3_family`, `P3Family.lean`). Insert the bins: `Σ_e A_e = Σᶠ p, ψ_p Σ_e A_e`
(`finsum_binBump_mul`, `finsum_binBump_eq_one`), and split each parent term
`paramExtract (additiveInfiniteInner …) = paramExtract (additiveInfiniteFormalKernel … p) + paramExtract (difference)`
at `x` (Taylor coefficients of a difference of kernels analytic at the point: `hroom₀`, `hq`; the private
`analyticOn_additiveInfiniteInner` of `Pending/PrefixBallInfinite.lean:228` and `P3rKernel.lean`; as
`smallTaylorCoeffParam_sub_local`, `P45Family.lean`). The children are the fourth primary branch at `j + 1 = l + 1`
(`¬ j + 1 ≤ min l r`; `¬ (l < j + 1 ∧ j + 1 ≤ s)` since `s ≤ r < l`, `inner_retirement_order_local`; `¬ j + 1 ≤ l`;
`j + 1 ≤ σ(l)` by `dependent_coeff_pos_local`), with charge of the parent (`additiveCharge_snoc_local`) and kernel
`additivePrefix_innerFormalKernel … B' p` (`PrefixWeightedScale.lean:96`, `rfl`) and parameter `fun _ => 0`:
change the parameter to `chartClock0Val G` (`paramExtract_qFn_eq_of_indep`, `ParamIrrelevance.lean`; the kernel does
not read the parameter slot), the order `B'` to `B_e` (`paramExtract_additivePrefix_innerFormalKernel_truncation`,
`P4Truncation.lean`) and the kernel to `additiveInfiniteFormalKernel` (`paramExtract_innerFormalKernel_eq_infiniteFormalKernel`,
`P3rTruncation.lean`); the order conditions at `s + 1` and `r + 1` hold for `B'` and `B_e` by `matchesBoundAux_snoc`
(`MatchSum.lean`) and `matchesBoundAux_mono` (`s ≤ r < l`). Collect the bins as in `additiveTransitionFun_P4P5_family`
(`P45Family.lean`: `assembly_local`, `sum_split_local`). Source: `06-additive.tex:1385–1420`. -/
theorem additiveTransitionFun_P3P4_family (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hr : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) < t.band.val)
    (hj : t.band.val = (primaryLead (G.primary r0)).val)
    (hlast : t.band.val + 1 < m) (terms : Finset ℝ)
    (hterms : ∀ c ∈ terms, c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues)
    (x : ComplexSpace (n + k))
    (hroom₀ : (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G)
    (hroom₁ : (((additiveGeomPresentation hmodel X G).pointAt (t.band.val + 1) x).1,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G)
    (hq : chartClock0Val G x ∈ additiveInnerRoom X.threshold X.angle t.sign) :
    additiveTransitionFun hmodel X G word t terms x =
      ∑ᶠ p : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - p) : ℂ) *
        ((((∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                  (additiveInfiniteFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
                    (matchesBoundAux (additiveGeomPresentation hmodel X G) t.band.val t.band.isLt.le
                      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
                      t.band.val + 1) p)
                  (chartClock0Val G) t.band.val t.band.isLt.le
                  (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) -
        (∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
                (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additiveInfiniteFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
                    (matchesBoundAux (additiveGeomPresentation hmodel X G) t.band.val t.band.isLt.le
                      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
                      t.band.val + 1) p)
                  (chartClock0Val G) (t.band.val + 1) t.band.isLt
                  ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                    restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)))) +
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
                (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) t.band.val (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                (fun y => additiveInfiniteInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
                    (matchesBoundAux (additiveGeomPresentation hmodel X G) t.band.val t.band.isLt.le
                      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
                      t.band.val + 1) y -
                  additiveInfiniteFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
                    (matchesBoundAux (additiveGeomPresentation hmodel X G) t.band.val t.band.isLt.le
                      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
                      t.band.val + 1) p y)
                (chartClock0Val G) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) := by
  have hi : (additiveOuterLeadNode hmodel G).val < t.band.val := hband
  have hsr : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) ≤
      flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) :=
    (inner_retirement_order_local hmodel G hc).2.2.2.1
  have hsl_pos : (primaryLead (G.primary r0)).val <
      flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) :=
    (dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))).2
  have hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val :=
    lt_of_le_of_lt hsr hr
  have hsl1 : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) := by
    omega
  have hl1 : (primaryLead (G.primary r0)).val < t.band.val + 1 := by omega
  have hs1 : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val + 1 := by
    omega
  have hcharge : ∀ c : ℝ,
      additiveCharge hmodel G (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) =
        additiveCharge hmodel G t.prefixValues :=
    fun c => p3p4_charge_snoc hmodel G t.prefixValues c hi
  rw [additiveTransitionFun_later_eq hmodel X G word t hband hpres terms hterms hlast x,
    p3p4_parent hmodel X G word t.sign hc t.band.val t.band.isLt.le t.prefixValues hj hr x]
  simp only [p3p4_child_sigma hmodel X G word t.sign hc (t.band.val + 1) (le_of_lt hlast) hl1 hs1 hsl1 x,
    hcharge]
  rw [p3p4_alg]
  refine finsum_congr fun p => ?_
  congr 1
  refine p3p4_pointwise _ _ _ _ _ _ _ _ ?_ ?_
  · intro e _
    rw [p3p4_parent_split hmodel X G word t.sign _ e.1 r0 _ _ _ p t.band.val t.band.isLt.le
      _ x hroom₀ hq]
    ring
  · intro c _ e _
    rw [p3p4_child_conv hmodel X G word t.sign _ e.1 e.2.1 e.2.2 hc t.band.val t.band.isLt.le
      (le_of_lt hlast) t.prefixValues c p x hs hr hroom₁]

end Hilbert16.AdditiveA
