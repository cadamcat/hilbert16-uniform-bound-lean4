import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BoundedPrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RetainedLogMotion
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BinFamilyRoomCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRatioOrd
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Defs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Kernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1KernelBound
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.PrefixDomainCoverage
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.SideWeightLater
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
/-! # The later transition jets on the finite-anchor bands of an ordinary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The fringe prefactor terms of a transition are among the terms of its Cauchy count. -/
theorem fringeTerm_count_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (t : TransitionRequest m)
    (e : Σ π : ℤ × ℤ × ℕ × ℕ, Fin π.2.2.2 → Option (Fin m))
    (he : e ∈ fringeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues)) :
    additiveTermCount hmodel X G t
        (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.2.1 e.2) ≤
      additiveTransitionCount hmodel X G word t := by
  classical
  set n' := additiveCharge hmodel G t.prefixValues with hn'
  have hnn := additiveTermCount_nonneg hmodel X G t
  have hA : 0 ≤ additiveTermCount hmodel X G t 0 := hnn 0
  have hC : 0 ≤ ∑ π ∈ X.boundedPrefactors word t.sign n', ∑ δ : Fin π.2 → Option (Fin m),
      additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' π.1 δ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _
  have hD : 0 ≤ (match G.clockExpression 0 with
      | .primary r0 => ∑ π ∈ X.prefactors word t.sign n', ∑ γ : Fin π.2.2.1 → Option (Fin m),
          ∑ δ : Fin π.2.2.2 → Option (Fin m),
            additiveTermCount hmodel X G t (largePrefactorShift hmodel X G r0 n' π γ δ)
      | .ordinary _ => (0 : ℝ)) := by
    split
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _
    · exact le_rfl
  have hBsum : additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' e.1.2.1 e.2) ≤
      ∑ π ∈ X.prefactors word t.sign n', ∑ δ : Fin π.2.2.2 → Option (Fin m),
        additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' π.2.1 δ) := by
    have hmem := Finset.mem_sigma.mp he
    have h1 : additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' e.1.2.1 e.2) ≤
        ∑ δ : Fin e.1.2.2.2 → Option (Fin m),
          additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' e.1.2.1 δ) :=
      Finset.single_le_sum (f := fun δ => additiveTermCount hmodel X G t
        (boundedPrefactorShift hmodel X G n' e.1.2.1 δ)) (fun _ _ => hnn _) (Finset.mem_univ e.2)
    exact h1.trans (Finset.single_le_sum (f := fun π => ∑ δ : Fin π.2.2.2 → Option (Fin m),
      additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' π.2.1 δ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _) hmem.1)
  have hdef : additiveTransitionCount hmodel X G word t =
      additiveTermCount hmodel X G t 0 +
        (∑ π ∈ X.prefactors word t.sign n', ∑ δ : Fin π.2.2.2 → Option (Fin m),
          additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' π.2.1 δ)) +
        (∑ π ∈ X.boundedPrefactors word t.sign n', ∑ δ : Fin π.2 → Option (Fin m),
          additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' π.1 δ)) +
        (match G.clockExpression 0 with
          | .primary r0 => ∑ π ∈ X.prefactors word t.sign n', ∑ γ : Fin π.2.2.1 → Option (Fin m),
              ∑ δ : Fin π.2.2.2 → Option (Fin m),
                additiveTermCount hmodel X G t (largePrefactorShift hmodel X G r0 n' π γ δ)
          | .ordinary _ => 0) := rfl
  rw [hdef]
  linarith

/-- For an ordinary inner clock the chart clock is its ordinary part. -/
theorem chartClock0Val_ordinary_eq (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (x : ComplexSpace (n + k)) : chartClock0Val G x = chartClock0Ord G (complexOrdinaryPart x) := by
  rw [chartClock0Val_eq_sum G x, hc]
  simp [clockCoefficients_local]

set_option maxHeartbeats 16000000 in
/-- Later transition jets on the finite-anchor bands of an ordinary inner clock (`j + 1 ≤ s`): the bounded
fringe kernels in the outer bins at both bands, on their rooms of the anchor ratio.
Source: `06-additive.tex:1366–1384`; `07-regular.tex:478–509,535–557`. -/
theorem later_jets_O1O1_proof (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (hlast : t.band.val + 1 < m) (hj : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :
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
  have hjs : t.band.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by omega
  have hHQ : ∀ j' : ℕ, j' ≤ t.band.val + 1 → ¬ P.Early j' (slotHQ m) := by
    intro j' hj' hE
    have hfi : flagFirstIndex (P.exponent (slotHQ m)) =
        flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
      have hexp : P.exponent (slotHQ m) =
          (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := by
        show additiveGeomExponent hmodel X G (slotHQ m) = _
        simp [additiveGeomExponent, slotHQ, additiveGeomScalarExp]
      rw [hexp]
      exact (smul_pos_of_pos_local (one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos))
        (outerLead_coeff_pos_local hmodel G).1).2
    have : flagFirstIndex (P.exponent (slotHQ m)) < j' := hE
    omega
  obtain ⟨Ll, hLl0, hLl⟩ := nodeScaleLog_lipschitz_retained X G t.band.val (additiveOuterLeadNode hmodel G) hjs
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
  refine later_jets_of_binned_family_room_fun hmodel X G word R' T hrooms t ht hlast.le
    (additiveTransitionFun hmodel X G word t tr.terms) (fringeTermIndex X word t.sign n')
    (fun e => boundedPrefactorShift hmodel X G n' e.1.2.1 e.2)
    (fun e => boundedPrefactorOrd hmodel X G n' e.1.2.1 e.2)
    (fun p e => additivePrefix_boundedFringeKernel hmodel X G word t.sign n' e.1 (logChoiceUnitCount e.2) p)
    (outerLeadLog hmodel G) (fun _ => 0) (fun _ _ => analyticAt_const)
    (fun p => additiveFringeRoomOrd hmodel X G p)
    (fun p => (additivePrefix_boundedFringeKernel_room hmodel X G hc word t.sign n' (0, 0, 0, 0) 0 p).1)
    (fun _ y => ‖chartClock0Ord G (complexOrdinaryPart y)‖ < 3 / 5 * Real.exp (outerLeadLog hmodel G y).re)
    ?hgood ?han ⟨Ll, hLl0, hLlip⟩
    (fun e he => Set.mem_union_left _ (Set.mem_union_left _
      ⟨t.sign, n', e.1, e.2, (Finset.mem_sigma.mp he).1, rfl⟩))
    (fun e => analyticOnNhd_boundedPrefactorOrd hmodel X G n' e.1.2.1 e.2)
    (fun p e => (additivePrefix_boundedFringeKernel_room hmodel X G hc word t.sign n' e.1 _ p).2)
    ?hkbd
    (fun e he => laterTermLoss_le_sideWeight hmodel X G word R' t ht _
      (fringeTerm_count_le hmodel X G word t e he))
    ?hroom (fun _ _ => 0) (fun _ _ _ _ _ _ _ _ _ => analyticAt_const)
    ⟨0, fun _ _ _ _ _ => ⟨0, le_rfl, by intros; simp⟩⟩ ?hid
  case han =>
    intro x hx
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hx).1.1.1.1.1
    exact analyticAt_const.add (analyticAt_nodeScaleLog _ _ hE)
  case hkbd =>
    intro Y e he
    obtain ⟨Mk, hMk0, hMk⟩ := additivePrefix_boundedFringeKernel_late_bound hmodel X G hc word t.sign n' e.1
      (Finset.mem_sigma.mp he).1 (logChoiceUnitCount e.2) Y
    refine ⟨Mk, hMk0, fun y p y' _ hp hmid _ hY hlate _ hU => hMk y p y' 0 hp hmid hY ?_ hU⟩
    rw [hlate _ (hHQ _ le_rfl)]
    simp only [FlagPresentation.pointAt]
    exact if_neg (hHQ _ le_rfl)
  case hroom =>
    refine ⟨0, fun ρ hρ hρ1 r sw p y _ _ _ _ hy32 hpoly hcur _ _ _ hwin hg => ?_⟩
    have hgeom : complexOrdinaryPart y ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith) hy32
    -- the bounded inner clock is below the anchor
    have hanchor : ‖chartClock0Ord G (complexOrdinaryPart y)‖ < binAnchor p := by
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
    have hroomOf : ∀ y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n, y'.2 = complexOrdinaryPart y →
        y' ∈ additiveGeomMidRoom hmodel X G → y'.1 (slotHQ m) = P.argument (slotHQ m) y →
        (y'.1, ((fun _ : ComplexSpace (n + k) => (0 : ℂ)) y, y'.2)) ∈ additiveFringeRoomOrd hmodel X G p := by
      intro y' hy'2 hmid hslot
      have hwide := additiveGeomMidRoom_subset_wideRoom hmodel X G hmid
      refine ⟨hwide, ?_, ?_⟩
      · show ‖chartClock0Ord G y'.2‖ < binAnchor p
        rw [hy'2]; exact hanchor
      · exact additiveFringeRatio_ordinary hmodel X G hc y p y' hwide hslot hwin
    have hpt : ∀ j' : ℕ, j' ≤ t.band.val + 1 → (P.pointAt j' y).1 (slotHQ m) = P.argument (slotHQ m) y := by
      intro j' hj'
      simp only [FlagPresentation.pointAt]
      exact if_neg (hHQ j' hj')
    refine ⟨hroomOf _ rfl ?_ (hpt _ (by omega)), hroomOf _ rfl ?_ (hpt _ le_rfl),
      fun y' hy'2 hy'd hy'l => hroomOf y' hy'2 ?_ ?_⟩
    · refine hpoly _ rfl fun u => ?_
      rw [presentation_pointAt_succ_sub P t.band.val y u]
      split_ifs with hu
      · exact (hcur u hu).trans (by linarith)
      · rw [norm_zero]; exact hρ.le
    · refine hpoly _ rfl fun u => ?_
      rw [sub_self, norm_zero]; exact hρ.le
    · refine hpoly y' hy'2 fun u => ?_
      by_cases hu : P.Early (t.band.val + 1) u
      · exact hy'd u hu
      · rw [hy'l u hu, sub_self, norm_zero]; exact hρ.le
    · rw [hy'l _ (hHQ _ le_rfl)]; exact hpt _ le_rfl
  case hid =>
    intro x _ _ h0 h1
    rw [additiveTransitionFun_O1_family hmodel X G word hc t hband hpres hj hlast tr.terms
      (fun c hc' => ((tr.exact_terms c).mp hc').1) x h0 h1]
    simp only [add_zero]
    rfl
  case hgood =>
    obtain ⟨Hc, hHc, hcov⟩ :=
      additive_band_prefixDomain_coverage hmodel X G word R' T hrooms t.sign t.band hband
    have hana : AnalyticOnNhd ℂ (chartClock0Ord G)
        (Metric.ball (complexify b) (4 * additiveOrdRadius X G)) := fun w hw =>
      analyticAt_chartClock0Ord G (ball_four_additiveOrdRadius_subset X G hw).1.1.1.1.2
    obtain ⟨Lq, hLq0, hLq⟩ := exists_lipschitz_on_double_ball_local hρo hana
    refine ⟨min (1 / (64 * (Ll + 1))) (1 / (8 * (Lq + 1))), Hc, by positivity, hHc, ?_⟩
    intro i' z hz hready y hy32 hmotion
    show ‖chartClock0Ord G (complexOrdinaryPart y)‖ < 3 / 5 * Real.exp (outerLeadLog hmodel G y).re
    obtain ⟨hdom, hball0⟩ := hcov i' z hz.1 hready
    set x₀ := (T.test i').input z with hx₀def
    have hq0 : ‖chartClock0Val G x₀‖ < 1 / 2 * Real.exp (outerLeadLog hmodel G x₀).re := by
      unfold additivePrefixDomain at hdom
      simp only [hc] at hdom
      rw [if_pos hjs] at hdom
      exact hdom.2.1
    rw [chartClock0Val_ordinary_eq G hc] at hq0
    have hx₀32 : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) :=
      Metric.ball_subset_ball (by linarith) hball0
    have hx₀geom : complexOrdinaryPart x₀ ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith) hball0
    have hq1 : 1 < ‖chartClock0Ord G (complexOrdinaryPart x₀)‖ := by
      have hin := (ordinary_clock0_mem_innerRoom_on_geomOrd X G hc t.sign hx₀geom).1
      have h1 := hin.1
      have h2 := Complex.re_le_norm (chartClock0Ord G (complexOrdinaryPart x₀))
      linarith [X.threshold_large]
    set mot := ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ +
      ∑ l : Fin m, (if t.band.val ≤ l.val then ‖flagScales (additiveChartExtension G) y l -
        flagScales (additiveChartExtension G) x₀ l‖ else 0) with hmot
    have hmot0 : 0 ≤ mot := add_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun l _ => by split_ifs <;> positivity)
    have hLm : ‖outerLeadLog hmodel G y - outerLeadLog hmodel G x₀‖ ≤ 1 / 64 := by
      refine (hLlip x₀ y hx₀32 hy32).trans ?_
      have h1 := mul_le_mul_of_nonneg_left (hmotion.trans (min_le_left _ _)) hLl0
      have h2 : Ll * (1 / (64 * (Ll + 1))) ≤ 1 / 64 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hqm : ‖chartClock0Ord G (complexOrdinaryPart y)‖ ≤
        ‖chartClock0Ord G (complexOrdinaryPart x₀)‖ + 1 / 8 := by
      have hy2 : complexOrdinaryPart y ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
        Metric.ball_subset_ball (by linarith) hy32
      have hx2 : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
        Metric.ball_subset_ball (by linarith) hx₀32
      have h1 := hLq _ _ hx2 hy2
      have h2 : ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ ≤ mot := by
        rw [hmot]; linarith [Finset.sum_nonneg fun (l : Fin m) (_ : l ∈ Finset.univ) =>
          (by split_ifs <;> positivity : (0 : ℝ) ≤ (if t.band.val ≤ l.val then
            ‖flagScales (additiveChartExtension G) y l - flagScales (additiveChartExtension G) x₀ l‖ else 0))]
      have h3 : Lq * mot ≤ 1 / 8 := by
        have := mul_le_mul_of_nonneg_left (hmotion.trans (min_le_right _ _)) hLq0
        have h4 : Lq * (1 / (8 * (Lq + 1))) ≤ 1 / 8 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      have h5 := norm_sub_norm_le (chartClock0Ord G (complexOrdinaryPart y))
        (chartClock0Ord G (complexOrdinaryPart x₀))
      have h6 := mul_le_mul_of_nonneg_left h2 hLq0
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
