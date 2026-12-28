import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RetainedLogMotion
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BinFamilyRoomCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRatioPrim
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.InnerClockSlice
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Defs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Kernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1KernelBound
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.PrefixDomainCoverage
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.SideWeightLater
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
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
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.Retest.PrefixSupport
/-! # The later transition jets on the finite-anchor bands of a primary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

set_option maxHeartbeats 16000000 in
/-- Later transition jets on the finite-anchor bands of a primary inner clock (`j + 1 ≤ min l r`): the large
fringe kernels in the outer bins at both bands with the inner clock in the parameter slot, on their rooms of the
anchor ratio. Source: `06-additive.tex:1366–1384`; `07-regular.tex:478–509,535–557`. -/
theorem later_jets_P1P1_proof (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hlast : t.band.val + 1 < m) (hj : t.band.val + 1 ≤ min (primaryLead (G.primary r0)).val (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0))))) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  set P := additiveGeomPresentation hmodel X G with hPdef
  set n' := additiveCharge hmodel G t.prefixValues with hn'
  set tr := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht
    with htr
  have hρo := additiveOrdRadius_pos X G
  have hord := inner_retirement_order_local hmodel G hc
  have hjl : t.band.val + 1 ≤ (primaryLead (G.primary r0)).val := hj.trans (min_le_left _ _)
  have hjr : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) := hj.trans (min_le_right _ _)
  have hjs : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
    obtain ⟨_, _, _, hsr, hsl⟩ := hord
    by_cases h : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < (primaryLead (G.primary r0)).val
    · rw [← hsl h]; exact hjr
    · omega
  have hfiQ : flagFirstIndex (P.exponent (slotHQ m)) =
      flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
    have hexp : P.exponent (slotHQ m) =
        (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := by
      show additiveGeomExponent hmodel X G (slotHQ m) = _
      simp [additiveGeomExponent, slotHQ, additiveGeomScalarExp]
    rw [hexp]
    exact (smul_pos_of_pos_local (one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos))
      (outerLead_coeff_pos_local hmodel G).1).2
  have hfiR : flagFirstIndex (P.exponent (slotRho m)) =
      flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) := by
    have hexp : P.exponent (slotRho m) = (1 / (X.denominator : ℝ)) •
        (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0))) := by
      show additiveGeomExponent hmodel X G (slotRho m) = _
      simp [additiveGeomExponent, slotRho, additiveGeomScalarExp, hc]
    rw [hexp]
    exact (smul_pos_of_pos_local (one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)) hord.2.1).2
  have hHQ : ∀ j' : ℕ, j' ≤ t.band.val + 1 → ¬ P.Early j' (slotHQ m) := by
    intro j' hj' hE
    have : flagFirstIndex (P.exponent (slotHQ m)) < j' := hE
    omega
  have hRho : ∀ j' : ℕ, j' ≤ t.band.val + 1 → ¬ P.Early j' (slotRho m) := by
    intro j' hj' hE
    have : flagFirstIndex (P.exponent (slotRho m)) < j' := hE
    omega
  have hpt : ∀ j' : ℕ, j' ≤ t.band.val + 1 → ∀ (y : ComplexSpace (n + k)) (u : Fin P.count),
      ¬ P.Early j' u → (P.pointAt j' y).1 u = P.argument u y := by
    intro j' _ y u hu
    simp only [FlagPresentation.pointAt]
    exact if_neg hu
  obtain ⟨Ll, hLl0, hLl⟩ := nodeScaleLog_lipschitz_retained X G t.band.val (additiveOuterLeadNode hmodel G)
    (by omega)
  have hLlip : ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ ≤ Ll * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
        ∑ l : Fin m, if t.band.val ≤ l.val then
          ‖flagScales (additiveChartExtension G) x l - flagScales (additiveChartExtension G) x₀ l‖ else 0) := by
    intro x₀ x h₀ h₁
    have h := hLl x₀ x h₀ h₁
    have heq : outerLeadLog hmodel G x - outerLeadLog hmodel G x₀ =
        nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x -
          nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x₀ := by
      simp only [outerLeadLog]; ring
    rw [heq]; exact h
  have hqan : AnalyticOnNhd ℂ (chartClock0Val G) {x | complexOrdinaryPart x ∈ additiveGeomOrdDomain X G} :=
    fun x hx => analyticAt_chartClock0Val G ((additiveGeomOrdDomain_subset_target X G hx).1.1)
  have hQsub : additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) t.sign ⊆
      additiveInnerRoom X.threshold X.angle t.sign := additiveInnerRoom_threeQuarters_subset X t.sign
  refine later_jets_of_binned_family_room_fun hmodel X G word R' T hrooms t ht hlast.le
    (additiveTransitionFun hmodel X G word t tr.terms) (largeTermIndex X word t.sign n')
    (fun e => largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun e => largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun p e => additivePrefix_largeFringeKernel hmodel X G word t.sign n' e.1 r0
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p)
    (outerLeadLog hmodel G) (chartClock0Val G) hqan
    (fun p => additiveFringeRoomPrim hmodel X G t.sign p)
    (fun p => (additivePrefix_largeFringeKernel_room hmodel X G word t.sign n' (0, 0, 0, 0) r0 0 0 p).1)
    (fun _ y => chartClock0Val G y ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) t.sign ∧
      ‖chartClock0Val G y‖ < 3 / 5 * Real.exp (outerLeadLog hmodel G y).re)
    ?hgood ?han ⟨Ll, hLl0, hLlip⟩
    (fun e he => Set.mem_union_right _
      ⟨r0, t.sign, n', e.1, e.2.1, e.2.2, hc, (Finset.mem_sigma.mp he).1, rfl⟩)
    (fun e => analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun p e => (additivePrefix_largeFringeKernel_room hmodel X G word t.sign n' e.1 r0 _ _ p).2)
    ?hkbd
    (fun e he => laterTermLoss_le_sideWeight hmodel X G word R' t ht _
      (largeTerm_count_le hmodel X G word hc t e he))
    ?hroom (fun _ _ => 0) (fun _ _ _ _ _ _ _ _ _ => analyticAt_const)
    ⟨0, fun _ _ _ _ _ => ⟨0, le_rfl, by intros; simp⟩⟩ ?hid
  case han =>
    intro x hx
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hx).1.1.1.1.1
    exact analyticAt_const.add (analyticAt_nodeScaleLog _ _ hE)
  case hkbd =>
    intro Y e he
    obtain ⟨Mk, hMk0, hMk⟩ := additivePrefix_largeFringeKernel_late_bound hmodel X G word t.sign n' e.1
      (Finset.mem_sigma.mp he).1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) Y
    refine ⟨Mk, hMk0, fun y p y' _ hp hmid _ hY hlate _ hU => hMk y p y' (chartClock0Val G y) hp hmid hY ?_ hU⟩
    rw [hlate _ (hHQ _ le_rfl)]
    exact hpt _ le_rfl y _ (hHQ _ le_rfl)
  case hroom =>
    refine ⟨0, fun ρ hρ hρ1 r sw p y _ _ _ _ hy32 hpoly hcur _ _ _ hwin hg => ?_⟩
    obtain ⟨hgq, hglt⟩ := hg
    -- the inner clock is below the anchor
    have hanchor : ‖chartClock0Val G y‖ < binAnchor p := by
      have hw2 : (outerLeadLog hmodel G y).re - 1 / 4 ≤ (p : ℝ) / 16 := by
        rw [abs_le] at hwin; linarith [hwin.1]
      have he : 3 / 4 * Real.exp (outerLeadLog hmodel G y).re ≤ binAnchor p := by
        unfold binAnchor
        have h1 : Real.exp ((outerLeadLog hmodel G y).re - 1 / 4) ≤ Real.exp ((p : ℝ) / 16) :=
          Real.exp_le_exp.mpr hw2
        have h2 : 3 / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
        have h3 : Real.exp ((outerLeadLog hmodel G y).re - 1 / 4) =
            Real.exp (outerLeadLog hmodel G y).re * Real.exp (-(1 / 4 : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
        have hE0 := Real.exp_pos (outerLeadLog hmodel G y).re
        nlinarith
      have hE0 := Real.exp_pos (outerLeadLog hmodel G y).re
      linarith
    -- the inner perturbation at the geometric point is small
    have hmid1 := hpoly ((P.pointAt (t.band.val + 1) y).1, complexOrdinaryPart y) rfl
      (fun u => by rw [sub_self, norm_zero]; exact hρ.le)
    have hgeomθ := (invClockInner_eq_inv_of_late hmodel X G hc (t.band.val + 1) (by omega) y
      (P.pointAt (t.band.val + 1) y).1 (fun u hu => hpt _ le_rfl y u hu)).1
    have hθ : ‖additiveThetaInner G (additiveGeomPoint hmodel X G y)‖ < 1 / 8 := by
      rw [← hgeomθ]; exact lt_of_le_of_lt hmid1.2.2.1 (by norm_num)
    have hroomOf : ∀ y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n, y'.2 = complexOrdinaryPart y →
        y' ∈ additiveGeomMidRoom hmodel X G → y'.1 (slotRho m) = P.argument (slotRho m) y →
        (y'.1, (chartClock0Val G y, y'.2)) ∈ additiveFringeRoomPrim hmodel X G t.sign p := by
      intro y' _ hmid hslot
      have hwide := additiveGeomMidRoom_subset_wideRoom hmodel X G hmid
      exact ⟨hwide, hQsub hgq, hanchor, additiveFringeRatio_primary hmodel X G hc y p y' hwide hslot hθ hwin⟩
    refine ⟨hroomOf _ rfl ?_ (hpt _ (by omega) y _ (hRho _ (by omega))),
      hroomOf _ rfl ?_ (hpt _ le_rfl y _ (hRho _ le_rfl)),
      fun y' hy'2 hy'd hy'l => hroomOf y' hy'2 ?_ ?_⟩
    · refine hpoly _ rfl fun u => ?_
      rw [presentation_pointAt_succ_sub P t.band.val y u]
      split_ifs with hu
      · exact (hcur u hu).trans (by linarith)
      · rw [norm_zero]; exact hρ.le
    · exact hmid1
    · refine hpoly y' hy'2 fun u => ?_
      by_cases hu : P.Early (t.band.val + 1) u
      · exact hy'd u hu
      · rw [hy'l u hu, sub_self, norm_zero]; exact hρ.le
    · rw [hy'l _ (hRho _ le_rfl)]; exact hpt _ le_rfl y _ (hRho _ le_rfl)
  case hid =>
    intro x _ _ h0 h1
    rw [additiveTransitionFun_P1_family hmodel X G word hc t hband hpres hj hlast tr.terms
      (fun c hc' => ((tr.exact_terms c).mp hc').1) x h0 h1]
    simp only [add_zero]
    rfl
  case hgood =>
    obtain ⟨Hc, hHc, hcov⟩ :=
      additive_band_prefixDomain_coverage hmodel X G word R' T hrooms t.sign t.band hband
    obtain ⟨Lg, hLg0, hmotq⟩ := chartClock0Val_motion_primary X G r0 hc t.band.val (by omega)
    refine ⟨min (1 / (64 * (Ll + 1))) (1 / (8 * (Lg + 1))), Hc, by positivity, hHc, ?_⟩
    intro i' z hz hready y hy32 hmotion
    show chartClock0Val G y ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) t.sign ∧
      ‖chartClock0Val G y‖ < 3 / 5 * Real.exp (outerLeadLog hmodel G y).re
    obtain ⟨hdom, hball0⟩ := hcov i' z hz.1 hready
    set x₀ := (T.test i').input z with hx₀def
    have hjm : t.band.val ≤ min (primaryLead (G.primary r0)).val
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0)))) := by omega
    have hdom' : chartClock0Val G x₀ ∈ additiveInnerRoom X.threshold X.angle t.sign ∧
        chartClock0Val G x₀ ∈ additiveInnerRoom (additiveInnerMargin X) (X.angle / 2) t.sign ∧
        ‖chartClock0Val G x₀‖ < (1 / 2) * Real.exp (outerLeadLog hmodel G x₀).re := by
      unfold additivePrefixDomain at hdom
      simp only [hc] at hdom
      rw [if_pos hjm] at hdom
      exact ⟨hdom.2.1, hdom.2.2.1, hdom.2.2.2.1⟩
    obtain ⟨hin0, hmargin, hq0⟩ := hdom'
    have hx₀32 : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) :=
      Metric.ball_subset_ball (by linarith) hball0
    have hq1 : 1 < ‖chartClock0Val G x₀‖ := by
      have h1 := hin0.1
      have h2 := Complex.re_le_norm (chartClock0Val G x₀)
      linarith [X.threshold_large]
    have hLm : ‖outerLeadLog hmodel G y - outerLeadLog hmodel G x₀‖ ≤ 1 / 64 := by
      refine (hLlip x₀ y hx₀32 hy32).trans ?_
      have h1 := mul_le_mul_of_nonneg_left (hmotion.trans (min_le_left _ _)) hLl0
      have h2 : Ll * (1 / (64 * (Ll + 1))) ≤ 1 / 64 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hqm : ‖chartClock0Val G y - chartClock0Val G x₀‖ ≤ 1 / 8 := by
      refine (hmotq x₀ y hx₀32 hy32).trans ?_
      have h1 := mul_le_mul_of_nonneg_left (hmotion.trans (min_le_right _ _)) hLg0
      have h2 : Lg * (1 / (8 * (Lg + 1))) ≤ 1 / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    refine ⟨additiveInnerRoom_ball_half_subset X t.sign hmargin
      (by rw [Metric.mem_ball, dist_eq_norm]; linarith), ?_⟩
    have hqm' : ‖chartClock0Val G y‖ ≤ ‖chartClock0Val G x₀‖ + 1 / 8 := by
      have := norm_sub_norm_le (chartClock0Val G y) (chartClock0Val G x₀)
      linarith
    have hre : (outerLeadLog hmodel G x₀).re ≤ (outerLeadLog hmodel G y).re + 1 / 64 := by
      have h1 := (Complex.abs_re_le_norm (outerLeadLog hmodel G y - outerLeadLog hmodel G x₀)).trans hLm
      rw [Complex.sub_re] at h1
      linarith [(abs_le.mp h1).1]
    have he64 : Real.exp (1 / 64 : ℝ) ≤ 64 / 63 := by
      have hx : 63 / 64 ≤ Real.exp (-(1 / 64 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 64 : ℝ))]
      have hprod : Real.exp (1 / 64 : ℝ) * Real.exp (-(1 / 64 : ℝ)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 64 : ℝ)]
    have hE : Real.exp (outerLeadLog hmodel G x₀).re ≤ 64 / 63 * Real.exp (outerLeadLog hmodel G y).re := by
      calc Real.exp (outerLeadLog hmodel G x₀).re ≤ Real.exp ((outerLeadLog hmodel G y).re + 1 / 64) :=
            Real.exp_le_exp.mpr hre
        _ = Real.exp (outerLeadLog hmodel G y).re * Real.exp (1 / 64) := Real.exp_add _ _
        _ ≤ Real.exp (outerLeadLog hmodel G y).re * (64 / 63) :=
            mul_le_mul_of_nonneg_left he64 (Real.exp_pos _).le
        _ = 64 / 63 * Real.exp (outerLeadLog hmodel G y).re := by ring
    linarith

end Hilbert16.AdditiveA
