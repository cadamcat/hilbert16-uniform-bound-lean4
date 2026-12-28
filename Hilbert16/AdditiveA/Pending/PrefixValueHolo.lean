import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Holomorphy of the prefix values on the bands without bin weights
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem analyticOnNhd_boundedPrefactorOrd_shift (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (n' : ℕ) (bpow : ℤ) {fpow : ℕ} (δ : Fin fpow → Option (Fin m)) (j : ℕ)
    {Ω : Set (ComplexSpace (n + k))}
    (hΩ : Ω ⊆ {x | complexOrdinaryPart x ∈ additiveGeomOrdDomain X G}) :
    AnalyticOnNhd ℂ
      (fun x => flagShiftFrom (additiveChartExtension G) j
          (boundedPrefactorShift hmodel X G n' bpow δ) x *
        boundedPrefactorOrd hmodel X G n' bpow δ (complexOrdinaryPart x)) Ω := by
  intro x hx
  let E := additiveChartExtension G
  have htarget := additiveGeomOrdDomain_subset_target X G (hΩ hx)
  have hE : complexOrdinaryPart x ∈ E.domain := htarget.1.1.1.1.1
  have hc0 : complexOrdinaryPart x ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
  have hc1 : complexOrdinaryPart x ∈ (additiveChartData G).clock1.domain := htarget.1.1.1.2
  have hord := analyticAt_complexOrdinaryPart_local x
  have hbg (u : Fin m) : AnalyticAt ℂ
      (fun z => E.background (complexOrdinaryPart z) u) x :=
    analyticAt_comp_of hord (E.background_analytic u _ hE)
  have hshift := analyticAt_flagShiftFrom_local E j
    (boundedPrefactorShift hmodel X G n' bpow δ) hE
  have h1 : AnalyticAt ℂ
      (fun z => Complex.exp (-(n' : ℂ) *
        (chartClock1Ord G (complexOrdinaryPart z) -
          chartClock0Ord G (complexOrdinaryPart z)))) x :=
    (analyticAt_const.mul ((analyticAt_comp_of hord (analyticAt_chartClock1Ord G hc1)).sub
      (analyticAt_comp_of hord (analyticAt_chartClock0Ord G hc0)))).cexp
  have h2 : AnalyticAt ℂ
      (fun z => Complex.exp (((bpow : ℂ) / (X.denominator : ℂ)) *
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          E.background (complexOrdinaryPart z) (additiveOuterLeadNode hmodel G)))) x :=
    (analyticAt_const.mul (analyticAt_const.add (hbg _))).cexp
  have hchoice (o : Option (Fin m)) :
      AnalyticAt ℂ
        (fun z => logChoiceOrd E (additiveOuterLeadNode hmodel G) (complexOrdinaryPart z) o) x := by
    cases o with
    | none => exact analyticAt_const
    | some v =>
        by_cases hv : F.coefficient (additiveOuterLeadNode hmodel G) v ≠ 0
        · have heq :
              (fun z : ComplexSpace (n + k) => logChoiceOrd E
                (additiveOuterLeadNode hmodel G) (complexOrdinaryPart z) (some v)) =
              fun z : ComplexSpace (n + k) =>
                (F.coefficient (additiveOuterLeadNode hmodel G) v : ℂ) *
                  Complex.exp (E.background (complexOrdinaryPart z) v) := by
            ext z
            unfold logChoiceOrd
            exact ite_eq_left hv
          rw [heq]
          exact analyticAt_const.mul ((hbg v).cexp)
        · have heq :
              (fun z : ComplexSpace (n + k) => logChoiceOrd E
                (additiveOuterLeadNode hmodel G) (complexOrdinaryPart z) (some v)) =
              fun _ : ComplexSpace (n + k) => 0 := by
            ext z
            unfold logChoiceOrd
            exact ite_eq_right hv
          rw [heq]
          exact analyticAt_const
  have hp : AnalyticAt ℂ
      (fun z => ∏ t : Fin fpow,
        logChoiceOrd E (additiveOuterLeadNode hmodel G) (complexOrdinaryPart z) (δ t)) x :=
    Finset.analyticAt_fun_prod _ fun t _ => hchoice (δ t)
  exact hshift.mul ((h1.mul h2).mul hp)

private theorem analyticOnNhd_largePrefactorOrd_shift (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)) (j : ℕ)
    {Ω : Set (ComplexSpace (n + k))}
    (hΩ : Ω ⊆ {x | complexOrdinaryPart x ∈ additiveGeomOrdDomain X G}) :
    AnalyticOnNhd ℂ
      (fun x => flagShiftFrom (additiveChartExtension G) j
          (largePrefactorShift hmodel X G r0 n' π γ δ) x *
        largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x)) Ω := by
  intro x hx
  let E := additiveChartExtension G
  have htarget := additiveGeomOrdDomain_subset_target X G (hΩ hx)
  have hE : complexOrdinaryPart x ∈ E.domain := htarget.1.1.1.1.1
  have hc0 : complexOrdinaryPart x ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
  have hc1 : complexOrdinaryPart x ∈ (additiveChartData G).clock1.domain := htarget.1.1.1.2
  have hord := analyticAt_complexOrdinaryPart_local x
  have hbg (u : Fin m) : AnalyticAt ℂ
      (fun z => E.background (complexOrdinaryPart z) u) x :=
    analyticAt_comp_of hord (E.background_analytic u _ hE)
  have hshift := analyticAt_flagShiftFrom_local E j
    (largePrefactorShift hmodel X G r0 n' π γ δ) hE
  have h1 : AnalyticAt ℂ
      (fun z => Complex.exp (-(n' : ℂ) *
        (chartClock1Ord G (complexOrdinaryPart z) -
          chartClock0Ord G (complexOrdinaryPart z)))) x :=
    (analyticAt_const.mul ((analyticAt_comp_of hord (analyticAt_chartClock1Ord G hc1)).sub
      (analyticAt_comp_of hord (analyticAt_chartClock0Ord G hc0)))).cexp
  have h2 : AnalyticAt ℂ
      (fun z => Complex.exp (((π.1 : ℂ) / (X.denominator : ℂ)) *
        ((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) +
          E.background (complexOrdinaryPart z) (primaryLead (G.primary r0))))) x :=
    (analyticAt_const.mul (analyticAt_const.add (hbg _))).cexp
  have h3 : AnalyticAt ℂ
      (fun z => Complex.exp (((π.2.1 : ℂ) / (X.denominator : ℂ)) *
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          E.background (complexOrdinaryPart z) (additiveOuterLeadNode hmodel G)))) x :=
    (analyticAt_const.mul (analyticAt_const.add (hbg _))).cexp
  have hchoice (uLead : Fin m) (o : Option (Fin m)) :
      AnalyticAt ℂ (fun z => logChoiceOrd E uLead (complexOrdinaryPart z) o) x := by
    cases o with
    | none => exact analyticAt_const
    | some v =>
        by_cases hv : F.coefficient uLead v ≠ 0
        · have heq :
              (fun z : ComplexSpace (n + k) => logChoiceOrd E uLead
                (complexOrdinaryPart z) (some v)) =
              fun z : ComplexSpace (n + k) =>
                (F.coefficient uLead v : ℂ) * Complex.exp (E.background (complexOrdinaryPart z) v) := by
            ext z
            unfold logChoiceOrd
            exact ite_eq_left hv
          rw [heq]
          exact analyticAt_const.mul ((hbg v).cexp)
        · have heq :
              (fun z : ComplexSpace (n + k) => logChoiceOrd E uLead
                (complexOrdinaryPart z) (some v)) =
              fun _ : ComplexSpace (n + k) => 0 := by
            ext z
            unfold logChoiceOrd
            exact ite_eq_right hv
          rw [heq]
          exact analyticAt_const
  have hp1 : AnalyticAt ℂ
      (fun z => ∏ t : Fin π.2.2.1,
        logChoiceOrd E (primaryLead (G.primary r0)) (complexOrdinaryPart z) (γ t)) x :=
    Finset.analyticAt_fun_prod _ fun t _ => hchoice _ (γ t)
  have hp2 : AnalyticAt ℂ
      (fun z => ∏ t : Fin π.2.2.2,
        logChoiceOrd E (additiveOuterLeadNode hmodel G) (complexOrdinaryPart z) (δ t)) x :=
    Finset.analyticAt_fun_prod _ fun t _ => hchoice _ (δ t)
  exact hshift.mul ((((h1.mul h2).mul h3).mul hp1).mul hp2)

/- Proof sketch. Unfold `additivePrefixValue` (`PrefixShifts.lean:2669`); `hlead` and `hw` exclude every
branch with bin series (`additiveWeightedBand` is exactly their band condition), leaving the
`j > s` branch of an ordinary inner clock and the `r < j ≤ l` and last branches of a primary one.
Each is a finite sum of products of: `flagShiftFrom E j νp` (exponentials of the chart scales,
holomorphic; `analyticAt` lemmas used by `contDiffOn_additivePrefixValue`), ordinary prefactor germs
`boundedPrefactorOrd`, `largePrefactorOrd` composed with `complexOrdinaryPart`, and `paramExtract P f g`
of finite sums of `X.boundedFormal`, `X.infinite`, `chargeSeries` of `X.formal` (analytic:
`X.boundedFormal_analytic`, `X.infinite_analytic`, `X.formal_bound` for the series), units
(`analyticAt_largePrefactorUnit`, …) and powers of `invClockQ`, `invClockInner`, with `g` either
`fun _ => 0` or `chartClock0Val G` (holomorphic). Follow the proof of
`contDiffOn_additivePrefixValue` (`PrefixShifts.lean`), which builds every factor from `AnalyticAt`
facts except the real bin weights `binBump (16 Re …)`, absent here. -/
/-- On a band after the outer leading node without bin weights, the prefix value is holomorphic on
its domain. Source: `06-additive.tex:1279–1434`. -/
theorem analyticOnNhd_additivePrefixValue_of_not_weighted (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hlead : (additiveOuterLeadNode hmodel G).val < j)
    (hw : ¬ additiveWeightedBand hmodel G j) :
    AnalyticOnNhd ℂ (additivePrefixValue hmodel X G word sign j hj α)
      (additivePrefixDomain hmodel X G sign j) := by
  classical
  let E := additiveChartExtension G
  let P := additiveGeomPresentation hmodel X G
  let i := additiveOuterLeadNode hmodel G
  let s := flagFirstIndex (F.coefficient i)
  let n' := additiveCharge hmodel G α
  let Ω := additivePrefixDomain hmodel X G sign j
  have hΩ_extract : Ω ⊆ P.extractDomain j :=
    additivePrefixDomain_subset_extractDomain hmodel X G sign j
  have hΩ_ord : Ω ⊆ {x | complexOrdinaryPart x ∈ additiveGeomOrdDomain X G} :=
    fun x hx => (hΩ_extract hx).1
  have hΩ_E : Ω ⊆ {x | complexOrdinaryPart x ∈ E.domain} :=
    fun x hx => P.ordinaryDomain_chart (hΩ_ord hx)
  unfold additivePrefixValue
  dsimp only
  cases hc : G.clockExpression 0 with
  | ordinary v =>
      dsimp only
      have hjs : ¬ j ≤ s := by
        intro h
        apply hw
        unfold additiveWeightedBand
        rw [hc]
        change j ≤ s
        exact h
      rw [if_neg hjs]
      intro x hx
      refine Finset.analyticAt_fun_sum _ fun π _ =>
        Finset.analyticAt_fun_sum _ fun δ _ => ?_
      refine (analyticOnNhd_boundedPrefactorOrd_shift hmodel X G n' π.1 δ j hΩ_ord x hx).mul ?_
      let α' := α - restrictSpacePrefix j hj (boundedPrefactorShift hmodel X G n' π.1 δ)
      let B := matchesBoundAux P j hj α' j + 1
      let Uparam : Set ((Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) :=
        {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G}
      let V : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
        fun y =>
          boundedPrefactorUnit hmodel X G π.1 (logChoiceUnitCount δ) (y.1, y.2.2) *
            ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
              X.boundedFormal word sign n' π ![κ0, κ1] (chartClock0Ord G y.2.2)
                (chartBoundedOrd G y.2.2) *
                (y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ))
                  (additiveThetaQ hmodel G (y.1, y.2.2))) ^ κ0 *
                (additiveSmallArgs hmodel X G (y.1, y.2.2) 2) ^ κ1
      have hV_an : AnalyticOnNhd ℂ V Uparam := by
        intro y hy
        have htarget := additiveGeomOrdDomain_subset_target X G hy.1
        have hE_y : y.2.2 ∈ E.domain := htarget.1.1.1.1.1
        have hc0_y : y.2.2 ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
        have hroom_y : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
        obtain ⟨hq_in, _⟩ := ordinary_clock0_mem_innerRoom_on_geomOrd X G hc sign hy.1
        have hqv : AnalyticAt ℂ
            (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
              chartClock0Ord G z.2.2) y :=
          analyticAt_comp_of (analyticAt_proj22_local y) (analyticAt_chartClock0Ord G hc0_y)
        have haθQ := analyticAt_comp_of (analyticAt_proj1_22_local y)
          (analyticAt_additiveThetaQ hmodel X G hy.1)
        have hlogQ : AnalyticAt ℂ
            (fun z => Complex.log (1 + additiveThetaQ hmodel G (z.1, z.2.2))) y :=
          (analyticAt_const.add haθQ).clog
            (slitPlane_one_add_of_norm_lt_half (lt_trans hy.2.1 (by norm_num)))
        have hbg_i : AnalyticAt ℂ
            (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
              E.background z.2.2 i) y :=
          analyticAt_comp_of (analyticAt_proj22_local y) (E.background_analytic i _ hE_y)
        have hpref : AnalyticAt ℂ
            (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
              boundedPrefactorUnit hmodel X G π.1 (logChoiceUnitCount δ) (z.1, z.2.2)) y :=
          ((analyticAt_const.mul hlogQ).cexp).mul
            (((analyticAt_const.add hbg_i).add hlogQ).pow _)
        have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
          (analyticAt_additiveSmallArgs hmodel X G hy.1
            (lt_trans hy.2.1 (by norm_num)) (lt_trans hy.2.2.1 (by norm_num)))
        have hbnd : AnalyticAt ℂ
            (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
              chartBoundedOrd G z.2.2) y :=
          analyticAt_comp_of (analyticAt_proj22_local y)
            (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
        have hslot0 : AnalyticAt ℂ
            (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => z.1 (slotHQ m)) y :=
          analyticAt_comp_of (analyticAt_fst (p := y))
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (5 + 6 * m) => ℂ)
              (slotHQ m)).analyticAt y.1)
        refine hpref.mul (Finset.analyticAt_fun_sum _ fun κ0 _ =>
          Finset.analyticAt_fun_sum _ fun κ1 _ => ?_)
        have hbf := X.boundedFormal_analytic word sign n' π ![κ0, κ1]
          (chartClock0Ord G y.2.2, chartBoundedOrd G y.2.2) ⟨hq_in, hroom_y⟩
        exact (((analyticAt_comp_of (hqv.prod hbnd) hbf).mul
          ((hslot0.mul ((analyticAt_const.mul hlogQ).cexp)).pow κ0)).mul
          (((analyticAt_pi_iff.mp hargs) 2).pow κ1))
      exact analyticAt_paramExtract P hV_an j hj α' (hΩ_extract hx).1
        analyticAt_const (geomRoom_subset_wideRoom hmodel X G (hΩ_extract hx).2)
  | primary r0 =>
      dsimp only
      let l := primaryLead (G.primary r0)
      let sl := flagFirstIndex (F.coefficient l)
      let r := flagFirstIndex (F.coefficient i - F.coefficient l)
      have hp0 : ¬ j ≤ min l.val r := by
        intro h
        apply hw
        unfold additiveWeightedBand
        rw [hc]
        exact Or.inl h
      have hls : ¬ (l.val < j ∧ j ≤ s) := by
        intro h
        apply hw
        unfold additiveWeightedBand
        rw [hc]
        exact Or.inr (Or.inl h)
      rw [if_neg hp0]
      rw [if_neg hls]
      by_cases hjl : j ≤ l.val
      · rw [if_pos hjl]
        intro x hx
        refine Finset.analyticAt_fun_sum _ fun π _ =>
          Finset.analyticAt_fun_sum _ fun γ _ =>
            Finset.analyticAt_fun_sum _ fun δ _ => ?_
        refine (analyticOnNhd_largePrefactorOrd_shift hmodel X G r0 n' π γ δ j
          hΩ_ord x hx).mul ?_
        let α' := α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)
        let B := matchesBoundAux P j hj α' j + 1
        let Uparam : Set ((Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) :=
          {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧
            y.2.1 ∈ additiveInnerRoom X.threshold X.angle sign}
        let V : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
          fun y =>
            largePrefactorUnit hmodel X G r0 π
              (logChoiceUnitCount γ) (logChoiceUnitCount δ) (y.1, y.2.2) *
              ∑ jQ ∈ Finset.range B, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
                X.infinite word sign n' π jQ ![κ0, κ1] y.2.1
                  (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)))
                  (chartBoundedOrd G y.2.2) *
                  (additiveSmallArgs hmodel X G (y.1, y.2.2) 0) ^ κ0 *
                  (additiveSmallArgs hmodel X G (y.1, y.2.2) 1) ^ κ1 *
                  invClockQ hmodel X G (y.1, y.2.2) ^ jQ
        have hV_an : AnalyticOnNhd ℂ V Uparam := by
          intro y hy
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
              chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)) ∈
                Metric.ball 0 X.radius := by
            have hb5 := hy.1.2.2.2
            rw [Metric.mem_ball, dist_zero_right] at hb5 ⊢
            refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_ |>.trans_lt hb5
            intro idx
            fin_cases idx
            · exact norm_le_pi_norm _ 2
            · exact norm_le_pi_norm _ 3
            · exact norm_le_pi_norm _ 4
          have hbnd : AnalyticAt ℂ
              (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
                chartBoundedOrd G z.2.2) y :=
            analyticAt_comp_of (analyticAt_proj22_local y)
              (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
          have hq_snd : AnalyticAt ℂ
              (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => z.2.1) y :=
            analyticAt_comp_of (analyticAt_snd (p := y)) (analyticAt_fst (p := y.2))
          refine (analyticAt_largePrefactorUnit hmodel X G r0 π _ _ hy.1).mul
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
        have hxdom := hx
        unfold Ω additivePrefixDomain at hxdom
        rw [hc] at hxdom
        dsimp only at hxdom
        rw [if_neg hp0, if_pos hjl] at hxdom
        exact analyticAt_paramExtract P hV_an j hj α' hxdom.1.1
          (analyticAt_chartClock0Val G
            (additiveGeomOrdDomain_subset_target X G (hΩ_ord hx)).1.1)
          ⟨geomRoom_subset_wideRoom hmodel X G hxdom.1.2, hxdom.2.1⟩
      · have hlj : l.val < j := Nat.lt_of_not_ge hjl
        have hsj : s < j := Nat.lt_of_not_ge (fun h => hls ⟨hlj, h⟩)
        have hsl : ¬ j ≤ sl := by
          intro h
          apply hw
          unfold additiveWeightedBand
          rw [hc]
          exact Or.inr (Or.inr ⟨hlj, hsj, h⟩)
        rw [if_neg hjl, if_neg hsl]
        intro x hx
        refine Finset.analyticAt_fun_sum _ fun π _ =>
          Finset.analyticAt_fun_sum _ fun γ _ =>
            Finset.analyticAt_fun_sum _ fun δ _ => ?_
        refine (analyticOnNhd_largePrefactorOrd_shift hmodel X G r0 n' π γ δ j
          hΩ_ord x hx).mul ?_
        let α' := α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)
        let B := matchesBoundAux P j hj α' j + 1
        let Uparam : Set ((Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) :=
          {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G}
        let V : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
          fun y =>
            largePrefactorUnit hmodel X G r0 π
              (logChoiceUnitCount γ) (logChoiceUnitCount δ) (y.1, y.2.2) *
              ∑ jQ ∈ Finset.range B, ∑ jq ∈ Finset.range B,
                chargeSeries
                  (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2.2))
                  (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
                  invClockQ hmodel X G (y.1, y.2.2) ^ jQ *
                  invClockInner X G (y.1, y.2.2) ^ jq
        have hV_an : AnalyticOnNhd ℂ V Uparam := by
          intro y hy
          refine (analyticAt_largePrefactorUnit hmodel X G r0 π _ _ hy).mul
            (Finset.analyticAt_fun_sum _ fun jQ _ =>
              Finset.analyticAt_fun_sum _ fun jq _ => ?_)
          exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π jQ jq y hy).mul
            ((analyticAt_invClockQ hmodel X G hy).pow jQ)).mul
            ((analyticAt_invClockInner hmodel X G hy).pow jq))
        exact analyticAt_paramExtract P hV_an j hj α' (hΩ_extract hx).1
          analyticAt_const (geomRoom_subset_wideRoom hmodel X G (hΩ_extract hx).2)

end Hilbert16.AdditiveA
