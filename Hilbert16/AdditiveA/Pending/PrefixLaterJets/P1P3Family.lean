import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Defs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3Truncation
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # The transition at the replacement of the finite-anchor kernels by infinite-anchor jets -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Matching bounds are monotone in the order index. -/
private theorem matchesBoundAux_le_of_le' {E : FlagChartExtension D} (P : FlagPresentation E)
    (hp : 0 < P.count) (j : ℕ) (hj : j ≤ m) (α : Space j) {u v : ℕ} (h : u ≤ v) :
    matchesBoundAux P j hj α u ≤ matchesBoundAux P j hj α v :=
  monotone_nat_of_le_succ (matchesBoundAux_mono P j hj α hp) h

/-- Appending a coordinate does not change the charge when the outer lead coordinate is earlier. -/
private theorem additiveCharge_snoc' (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    {j : ℕ} (α : Space j) (c : ℝ) (hi : (additiveOuterLeadNode hmodel G).val < j) :
    additiveCharge hmodel G (Fin.snoc α c : Space (j + 1)) = additiveCharge hmodel G α := by
  have h' : (additiveOuterLeadNode hmodel G).val < j + 1 := Nat.lt_succ_of_lt hi
  have hidx : (⟨(additiveOuterLeadNode hmodel G).val, h'⟩ : Fin (j + 1)) =
      Fin.castSucc ⟨(additiveOuterLeadNode hmodel G).val, hi⟩ := rfl
  unfold additiveCharge
  rw [dif_pos h', dif_pos hi, hidx, Fin.snoc_castSucc]

/-- The Taylor coefficient of a difference is the difference of the Taylor coefficients. -/
private theorem smallTaylorCoeffParam_sub' {p : ℕ} (f g : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (y : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (β : Fin p → ℕ)
    (hf : ContDiffAt ℂ (multiIndexList β).length f y) (hg : ContDiffAt ℂ (multiIndexList β).length g y) :
    smallTaylorCoeffParam (fun z => f z - g z) y β =
      smallTaylorCoeffParam f y β - smallTaylorCoeffParam g y β := by
  unfold smallTaylorCoeffParam
  have hsub : iteratedFDeriv ℂ (multiIndexList β).length (fun z => f z - g z) y =
      iteratedFDeriv ℂ (multiIndexList β).length f y - iteratedFDeriv ℂ (multiIndexList β).length g y :=
    iteratedFDeriv_sub_apply hf hg
  rw [hsub, ContinuousMultilinearMap.sub_apply, sub_div]

/-- The parameterized extraction is linear in functions that are analytic at the extraction point. -/
private theorem paramExtract_sub' (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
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
  rw [smallTaylorCoeffParam_sub' f g _ β hf.contDiffAt hg.contDiffAt, sub_mul]

/-- The finite-anchor kernel of a primary inner clock in an outer bin is analytic at each point of its room. -/
private theorem fringeKernel_analyticAt (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (r₀ : Fin G.primaryCount) (uExp vExp : ℕ) (p : ℤ)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : y ∈ additiveFringeRoomPrim hmodel X G sign p) :
    AnalyticAt ℂ (additivePrefix_largeFringeKernel hmodel X G word sign n' π r₀ uExp vExp p) y := by
  obtain ⟨hw, hin, hlt, hr⟩ := hy
  have htarget := additiveGeomOrdDomain_subset_target X G hw.1
  have hroom_y : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
  have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveSmallArgs hmodel X G hw.1
      (lt_trans hw.2.1 (by norm_num)) (lt_trans hw.2.2.1 (by norm_num)))
  have hbnd : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G z.2.2) y :=
    analyticAt_comp_of (analyticAt_proj22_local y)
      (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
  have hq_snd : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => z.2.1) y :=
    analyticAt_comp_of (analyticAt_snd (p := y)) (analyticAt_fst (p := y.2))
  unfold additivePrefix_largeFringeKernel
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hw).mul
    (Finset.analyticAt_fun_sum _ fun jQ _ => ?_)
  have hf_at := X.fringe_analytic word sign n' π jQ (binAnchor p)
    (y.2.1, additiveSmallArgs hmodel X G (y.1, y.2.2), chartBoundedOrd G y.2.2)
    ⟨hin, hlt, hw.2.2.2, hroom_y, hr⟩
  exact (analyticAt_comp_of (hq_snd.prod (hargs.prod hbnd)) hf_at).mul
    ((analyticAt_invClockQ hmodel X G hw).pow jQ)

/-- Splitting the extraction of a fringe kernel minus an infinite-anchor kernel, at a point of the fringe room. -/
private theorem paramExtract_split_bin (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (r₀ : Fin G.primaryCount) (uExp vExp Nn : ℕ) (p : ℤ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt j x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G)
    (hq : chartClock0Val G x ∈ additiveInnerRoom X.threshold X.angle sign)
    (hfr : (((additiveGeomPresentation hmodel X G).pointAt j x).1,
      (chartClock0Val G x, complexOrdinaryPart x)) ∈ additiveFringeRoomPrim hmodel X G sign p) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (fun y => additivePrefix_largeFringeKernel hmodel X G word sign n' π r₀ uExp vExp p y -
          additiveInfiniteInner hmodel X G r₀ word sign n' π uExp vExp Nn y)
        (chartClock0Val G) j hj α x =
      paramExtract (additiveGeomPresentation hmodel X G)
          (additivePrefix_largeFringeKernel hmodel X G word sign n' π r₀ uExp vExp p)
          (chartClock0Val G) j hj α x -
        paramExtract (additiveGeomPresentation hmodel X G)
          (additiveInfiniteInner hmodel X G r₀ word sign n' π uExp vExp Nn)
          (chartClock0Val G) j hj α x := by
  have hf := fringeKernel_analyticAt hmodel X G word sign n' π r₀ uExp vExp p hfr
  have hg : AnalyticAt ℂ (additiveInfiniteInner hmodel X G r₀ word sign n' π uExp vExp Nn)
      (((additiveGeomPresentation hmodel X G).pointAt j x).1,
        (chartClock0Val G x, complexOrdinaryPart x)) :=
    analyticOnNhd_additiveInfiniteInner_innerRoom hmodel X G r₀ word sign n' π uExp vExp Nn _ ⟨hroom, hq⟩
  exact paramExtract_sub' hmodel X G _ _ (chartClock0Val G) j hj α x hf hg

/-- Finite windows of the bin sums: the sum over the bins of a function is a sum over four bins. -/
private theorem finsum_binBump_mul_c (u : ℝ) (f : ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * f p) =
      ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) * f p := by
  have h := finsum_binBump_mul u f
  simpa only [Complex.real_smul] using h

/-- The bin weights sum to one over the window. -/
private theorem binBump_window_sum_c (u : ℝ) :
    ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) = 1 := by
  have h := finsum_binBump_mul u (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  have hreal : ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), binBump (u - p) = 1 := by
    rw [← h, finsum_binBump_eq_one]
  rw [← Complex.ofReal_one, ← hreal, Complex.ofReal_sum]

/-- Bin sums of a term that is constant in the bin up to a difference in the bins where the bin weight is nonzero. -/
private theorem key_window_c (u : ℝ) (Φ C : ℤ → ℂ) (Ψ Bt : ℂ)
    (hC : ∀ p : ℤ, (binBump (u - p) : ℂ) ≠ 0 → C p = Φ p - Ψ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * (Ψ - Bt + C p)) =
      (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * Φ p) - Bt := by
  simp only [finsum_binBump_mul_c]
  have hpt : ∀ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2),
      (binBump (u - p) : ℂ) * (Ψ - Bt + C p) =
        (binBump (u - p) : ℂ) * Φ p - (binBump (u - p) : ℂ) * Bt := by
    intro p _
    by_cases h : (binBump (u - p) : ℂ) = 0
    · simp [h]
    · rw [hC p h]; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_mul,
    binBump_window_sum_c u, one_mul]

/-- The inner-family truncation at a child band, in the form used by the transition. -/
private theorem child_inf_truncation (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ)
    (j : ℕ) (hj : j ≤ m)
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) ≤ j)
    (hr : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) = j)
    (hJ : j + 1 ≤ m) (γ : Space (j + 1)) (N : ℕ)
    (hN : matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hJ γ
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ N ∧
      matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hJ γ
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) + 1) ≤ N)
    (x : ComplexSpace (n + k))
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt (j + 1) x).1,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G)
    (hq : chartClock0Val G x ∈ additiveInnerRoom X.threshold X.angle sign) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp
          (matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hJ γ (j + 1) + 1))
        (chartClock0Val G) (j + 1) hJ γ x =
      paramExtract (additiveGeomPresentation hmodel X G)
        (additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp N)
        (chartClock0Val G) (j + 1) hJ γ x := by
  have hp : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  have h1 : matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hJ γ
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤
      matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hJ γ (j + 1) :=
    matchesBoundAux_le_of_le' _ hp (j + 1) hJ γ (by omega)
  have h2 : matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hJ γ
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) + 1) ≤
      matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hJ γ (j + 1) :=
    matchesBoundAux_le_of_le' _ hp (j + 1) hJ γ (by omega)
  exact paramExtract_additiveInfiniteInner_truncation hmodel X G hc word sign n' π uExp vExp (j + 1) hJ
    (by omega) (by omega) γ
    (matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hJ γ (j + 1) + 1) N
    ⟨le_trans h1 (Nat.le_succ _), le_trans h2 (Nat.le_succ _)⟩ hN (chartClock0Val G) x hroom hq

/-- The value of the prefix function on the first primary branch `j ≤ min l r`, as a sum over the outer bins. -/
private theorem additivePrefixValue_outer_apply (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m)
    (hA : j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))))
    (α : Space j) (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
          ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
            flagShiftFrom (additiveChartExtension G) j
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ) x *
              largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ
                (complexOrdinaryPart x) *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_largeFringeKernel hmodel X G word sign (additiveCharge hmodel G α) π r0
                  (logChoiceUnitCount γ) (logChoiceUnitCount δ) p)
                (chartClock0Val G) j hj
                (α - restrictSpacePrefix j hj
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) x := by
  unfold additivePrefixValue
  simp only [hc]
  rw [if_pos hA]
  rfl

/-- The value of the prefix function on the third primary branch `l < j` excluded, `j ≤ l`, as a sum over the
large prefactor terms with the infinite-anchor kernels. -/
private theorem additivePrefixValue_inf_apply (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m)
    (hA : ¬ j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))))
    (hB : ¬ ((primaryLead (G.primary r0)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))))
    (hC : j ≤ (primaryLead (G.primary r0)).val)
    (α : Space j) (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
        ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
          flagShiftFrom (additiveChartExtension G) j
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ) x *
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ
              (complexOrdinaryPart x) *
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
  simp only [hc]
  rw [if_neg hA, if_neg hB, if_pos hC]
  rfl

/-- If the first index of `F_i - F_l` lies below `l`, the first index of `F_i` is at most it. -/
private theorem flagFirst_le_of_lt (i l : Fin m)
    (hr : flagFirstIndex (F.coefficient i - F.coefficient l) < l.val) :
    flagFirstIndex (F.coefficient i) ≤ flagFirstIndex (F.coefficient i - F.coefficient l) := by
  classical
  have hex : ∃ q : ℕ, ∃ hq : q < m, (F.coefficient i - F.coefficient l) ⟨q, hq⟩ ≠ 0 := by
    by_contra hcon
    have h0 : flagFirstIndex (F.coefficient i - F.coefficient l) = m := by
      unfold flagFirstIndex
      rw [dif_neg hcon]
    have := l.isLt
    omega
  have hfind : flagFirstIndex (F.coefficient i - F.coefficient l) = Nat.find hex := by
    unfold flagFirstIndex
    rw [dif_pos hex]
  obtain ⟨hqm, hnz⟩ := Nat.find_spec hex
  have hFl : F.coefficient l ⟨Nat.find hex, hqm⟩ = 0 := by
    apply F.triangular l ⟨Nat.find hex, hqm⟩
    rw [Fin.le_def]
    rw [hfind] at hr
    exact le_of_lt hr
  have hFi : F.coefficient i ⟨Nat.find hex, hqm⟩ ≠ 0 := by
    intro h
    apply hnz
    simp [Pi.sub_apply, h, hFl]
  have hexi : ∃ q : ℕ, ∃ hq : q < m, F.coefficient i ⟨q, hq⟩ ≠ 0 := ⟨Nat.find hex, hqm, hFi⟩
  have hfi : flagFirstIndex (F.coefficient i) = Nat.find hexi := by
    unfold flagFirstIndex
    rw [dif_pos hexi]
  rw [hfi, hfind]
  exact Nat.find_min' hexi ⟨hqm, hFi⟩

/-- At the band `j = r = s` of a primary inner clock with `r < l` (the parent on the finite-anchor branch, the children on
the infinite-anchor branch), at points of the ordinary ball whose band points lie in the wide room, whose band-`j` point lies
in the fringe room of every outer bin that meets it and whose inner clock lies in the inner room: in the outer bins, the
transition is the family transition of the infinite-anchor kernels of order `Nn e` (with the inner clock in the parameter
slot), plus the extraction at `j` of the difference of the fringe kernel and that infinite-anchor kernel.

Proof sketch: `additiveTransitionFun_later_eq` (`LaterValues.lean`). The parent is the first primary branch at `j`
(`j ≤ min l r`), kernel `additivePrefix_largeFringeKernel … p` (`P1Defs.lean`, `rfl`), parameter `chartClock0Val G`; the
children are the third primary branch at `j + 1` (`¬ j + 1 ≤ min l r`; `¬ (l < j + 1 ∧ …)` since `j + 1 ≤ l`; `j + 1 ≤ l`),
kernel `additiveInfiniteInner … B'` (`PrefixBallDefs.lean:60`, as `additiveTransitionFun_P3_family`, `P3Family.lean`),
replaced by order `Nn e` with `paramExtract_additiveInfiniteInner_truncation` (`P3Truncation.lean`; both orders are at least
the bounds at `s + 1` and `r + 1`: `B'` by `matchesBoundAux_mono`, `Nn e` by `hNch`; `hroom₁`, `hq`). Insert the outer bins
in the children (partition of unity: `finsum_binBump_mul`, `finsum_binBump_eq_one`) and split each parent extraction as the
extraction of the infinite-anchor kernel plus that of the difference (both analytic at the band point for bins that meet it:
`hroomP` and `additivePrefix_largeFringeKernel_room`; `analyticOnNhd_additiveInfiniteInner_innerRoom`, `P3Case.lean`, with
`hroom₀`, `hq`; as `smallTaylorCoeffParam_sub_local`, `P45Family.lean`). Collect the bins (finite windows).
Source: `06-additive.tex:1385–1400`. -/
theorem additiveTransitionFun_P1P3_family (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hrl : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0))) < (primaryLead (G.primary r0)).val) (hj : t.band.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0))))
    (hlast : t.band.val + 1 < m) (terms : Finset ℝ)
    (hterms : ∀ c ∈ terms, c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues)
    (Nn : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ)
    (hNch : ∀ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues), ∀ c ∈ terms,
      matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ Nn e ∧
        matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0))) + 1) ≤ Nn e)
    (x : ComplexSpace (n + k))
    (hroom₀ : (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G)
    (hroom₁ : (((additiveGeomPresentation hmodel X G).pointAt (t.band.val + 1) x).1,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G)
    (hroomP : ∀ p : ℤ, binBump (16 * (outerLeadLog hmodel G x).re - p) ≠ 0 →
      (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, (chartClock0Val G x, complexOrdinaryPart x)) ∈
        additiveFringeRoomPrim hmodel X G t.sign p)
    (hq : chartClock0Val G x ∈ additiveInnerRoom X.threshold X.angle t.sign) :
    additiveTransitionFun hmodel X G word t terms x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ((((∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G) (additiveInfiniteInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e)) (chartClock0Val G) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) -
        (∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G) (additiveInfiniteInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e)) (chartClock0Val G) (t.band.val + 1) t.band.isLt
                  ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                    restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)))) +
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) t.band.val (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G) (fun y => additivePrefix_largeFringeKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p y - additiveInfiniteInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) y) (chartClock0Val G) t.band.val t.band.isLt.le
                  (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) := by
  have hi : (additiveOuterLeadNode hmodel G).val < t.band.val := hband
  have hlr : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) < (primaryLead (G.primary r0)).val := hrl
  have hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) ≤ t.band.val := by
    rw [hj]
    exact flagFirst_le_of_lt (additiveOuterLeadNode hmodel G) (primaryLead (G.primary r0)) hlr
  have hA0 : t.band.val ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) :=
    le_min (by omega) (le_of_eq hj)
  have hjl : t.band.val + 1 ≤ (primaryLead (G.primary r0)).val := by omega
  have hA1 : ¬ t.band.val + 1 ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) := by
    intro h
    have h' := le_trans h (min_le_right _ _)
    omega
  have hB1 : ¬ ((primaryLead (G.primary r0)).val < t.band.val + 1 ∧
      t.band.val + 1 ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) := by
    intro h
    omega
  have hcharge : ∀ c : ℝ, additiveCharge hmodel G (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) =
      additiveCharge hmodel G t.prefixValues :=
    fun c => additiveCharge_snoc' hmodel G t.prefixValues c hi
  have hr0 : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) = t.band.val := hj.symm
  have hpar : additivePrefixValue hmodel X G word t.sign t.band.val (le_of_lt t.band.isLt) t.prefixValues x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_largeFringeKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues)
                  e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p)
                (chartClock0Val G) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x) := by
    rw [additivePrefixValue_outer_apply hmodel X G word t.sign hc t.band.val (le_of_lt t.band.isLt) hA0
      t.prefixValues x]
    refine finsum_congr fun p => ?_
    congr 1
    simp only [largeTermIndex, Finset.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    ring
  have hchild : ∀ c ∈ terms, additivePrefixValue hmodel X G word t.sign (t.band.val + 1) (le_of_lt hlast)
        (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x =
      ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
        largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
            (complexOrdinaryPart x) *
          (flagShiftFrom (additiveChartExtension G) (t.band.val + 1)
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
            paramExtract (additiveGeomPresentation hmodel X G)
              (additiveInfiniteInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e))
              (chartClock0Val G) (t.band.val + 1) t.band.isLt
              ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                restrictSpacePrefix (t.band.val + 1) t.band.isLt
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x) := by
    intro c hc'
    rw [additivePrefixValue_inf_apply hmodel X G word t.sign hc (t.band.val + 1) (le_of_lt hlast) hA1 hB1 hjl
      (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x, hcharge c]
    simp only [largeTermIndex, Finset.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π hπ => Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    have he : (⟨π, (γ, δ)⟩ : Σ π : ℤ × ℤ × ℕ × ℕ,
        (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) ∈
        largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues) :=
      Finset.mem_sigma.mpr ⟨hπ, Finset.mem_univ _⟩
    rw [child_inf_truncation hmodel X G hc word t.sign (additiveCharge hmodel G t.prefixValues) π
      (logChoiceUnitCount γ) (logChoiceUnitCount δ) t.band.val (le_of_lt t.band.isLt) hs hr0 (le_of_lt hlast) _
      (Nn ⟨π, (γ, δ)⟩) (hNch _ he c hc') x hroom₁ hq]
    ring
  rw [additiveTransitionFun_later_eq hmodel X G word t hband hpres terms hterms hlast x, hpar, key_window_c]
  · congr 1
    refine Finset.sum_congr rfl fun c hc' => ?_
    rw [hchild c hc']
  · intro p hb
    have hb' : binBump (16 * (outerLeadLog hmodel G x).re - p) ≠ 0 := fun h => hb (by simp [h])
    have hfr := hroomP p hb'
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [paramExtract_split_bin hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) p t.band.val (le_of_lt t.band.isLt) _ x
      hroom₀ hq hfr]
    ring

end Hilbert16.AdditiveA
