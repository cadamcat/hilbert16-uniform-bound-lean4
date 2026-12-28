import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.CohortChartTrials
import Hilbert16.ChartRoomContinuation.CohortRealBackgroundBounds
import Hilbert16.ChartRoomContinuation.CohortSamplePathAtCut
import Hilbert16.ChartRoomContinuation.CohortVerticalBackgrounds
import Hilbert16.ChartRoomContinuation.InitialAuxiliaryTargets
import Hilbert16.ChartRoomContinuation.InitialChartBandGeometry
import Hilbert16.ChartRoomContinuation.InitialChartVerticalCoordinates
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialExceptionalLargeSpeed
import Hilbert16.ChartRoomContinuation.InitialFamilyChartAuxiliaryEstimates
import Hilbert16.ChartRoomContinuation.InitialFamilyMixedGapModulus
import Hilbert16.ChartRoomContinuation.InitialFamilyRealColumn
import Hilbert16.ChartRoomContinuation.InitialFamilyRealDivergence
import Hilbert16.ChartRoomContinuation.InitialIndividualExceptionalFromColumns
import Hilbert16.ChartRoomContinuation.InitialPathEstimatesFromVertical
import Hilbert16.ChartRoomContinuation.InitialSamplePathAtCut
import Hilbert16.ChartRoomContinuation.InitialSelectedChartJetColumn
import Hilbert16.ChartRoomContinuation.InitialVerticalControls
import Hilbert16.ChartRoomContinuation.InitialVerticalJetColumns
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
/-! # Uniform path estimates on the selected forward chart ranges -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.TerminalAtlas Hilbert16.InversePackets.DatumEstimates
  Hilbert16.PackageProofs.RetainedContours

/-- The selected chart, actual free rules and original family controls
supply the auxiliary path estimates. The angular error is common before
the selected samples. The exceptional modulus belongs to the individual
auxiliary path.
Source: `02-flags.tex:338–424,429–501,793–835` and `04-calculus.tex:46–57,795–817`. -/
theorem selected_chart_auxiliary_estimates_of_compact_range
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest (m + 1) n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (rooms : FixedChartRooms E A.test)
    {compactRange : Set (ComplexSpace n)} (compact : IsCompact compactRange) (chart : compactRange ⊆ E.domain)
    (N : ℕ) (order : ∀ i, max 2 N ≤ (A.test i).geometry.jetOrder) :
    ∃ (B : ℝ) (p : ℕ), 1 ≤ B ∧
      ∃ (error : VanishingModulus), ∀ (logFloor : ℝ), ∃ cutFloor : ℝ,
        ∀ (i : ι) {J : ℕ} (ordinary : OrdinaryTest n b J) (z : ℂ) (cut : ℝ)
          (P : InitialChartSamplePath E (A.test i) z ordinary cut),
          cutFloor ≤ cut → (A.test i).workingAnchor - R.backstep ≤ cut →
          ordinary.domain = interpolationStrip 1 →
          MapsTo ordinary.value (interpolationStrip 1) compactRange →
          ∃ H : PathEstimates P.path (fun _ _ =>
            chartDetermination E P.path ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
              N 4 cut,
            (∀ (j : Fin (m + 1)) (l : Fin k) (r : ℕ) (w : ℂ),
              j ≤ F.freeNode l → r ≤ N → w ∈ angularRange P.path j 4 cut →
              ‖realJet r (fun u => Complex.exp (P.path.freeLog ((u : ℂ) + Complex.I * w.im) l)) w.re‖ ≤
                Real.exp (3 * P.path.referenceLog (F.freeNode l) w.re)) ∧
            H.constant ≤ B ∧ H.polylogPower ≤ p ∧
            (∀ u, cut < u → H.error.value u ≤ error.value u) ∧
            (∀ j l u, cut < u → j < l →
              gapRatio B p (P.path.referenceLog j u - P.path.referenceLog l u) ≤ error.value u) ∧
            (∀ j u, cut < u → logFloor ≤ P.path.referenceLog j u) ∧
            ∀ j l u, cut < u → j < l → logFloor ≤ P.path.referenceLog j u - P.path.referenceLog l u := by
  let realOrder := max 2 N
  have two : 2 ≤ realOrder := le_max_left _ _
  have NLe : N ≤ realOrder := le_max_right _ _
  have one : 1 ≤ realOrder := (by decide : 1 ≤ 2).trans two
  obtain ⟨θ, θPositive, angles⟩ := fixed_chart_angle_floor E A rooms
  obtain ⟨Mr, MrPositive, realBg⟩ := selectedChart_realBackgroundBound_of_compact_range E compact chart realOrder
  obtain ⟨Mv, MvPositive, verticalBg⟩ := selectedChart_verticalBackgroundBound_of_compact_range E compact chart 2
  let M := max Mr Mv
  have MNonnegative : 0 ≤ M := MrPositive.le.trans (le_max_left _ _)
  obtain ⟨Br, pr, fraction, realError, BrOne, fractionBounds, real⟩ :=
    initialFamily_chart_real_column_exists A C.flag_saturated θPositive angles MNonnegative realOrder two order
  obtain ⟨Bv, verticalFloor, verticalStart, pv, BvNonnegative, verticalOne, vertical⟩ :=
    initialVerticalControls_exists C.flag fraction fractionBounds
      (zero_le_one.trans BrOne) MNonnegative pr N
  let B := max Br (max Bv (max 3 A.commonBound))
  let p := max pr pv
  have prLe : pr ≤ p := le_max_left _ _
  have BrLe : Br ≤ B := le_max_left _ _
  have BvLe : Bv ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have BThree : 3 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have oldCap : A.commonBound ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨ω, assemble⟩ := initialPathEstimates_of_vertical_controls_exists BThree p realError
  obtain ⟨ratioError, ratioStart, ratio⟩ := initialFamily_mixed_gap_modulus_exists A
    C.flag_saturated θPositive angles MNonnegative (by linarith only [BThree] : 0 ≤ B) p
  refine ⟨B, p, by linarith only [BThree], ?_⟩
  let error : VanishingModulus := {
    value := fun u => ω.value u + ratioError.value u
    nonnegative := fun u => add_nonneg (ω.nonnegative u) (ratioError.nonnegative u)
    tends_zero := by simpa using ω.tends_zero.add ratioError.tends_zero }
  refine ⟨error, ?_⟩
  intro logFloor
  obtain ⟨exceptionalFloor, individual⟩ :=
    initialPath_individual_exceptional_from_columns_exists F BrOne MNonnegative pr
  let requested := max (max logFloor verticalFloor) exceptionalFloor
  have logLe : logFloor ≤ requested := (le_max_left _ _).trans (le_max_left _ _)
  have verticalLe : verticalFloor ≤ requested := (le_max_right _ _).trans (le_max_left _ _)
  have exceptionalLe : exceptionalFloor ≤ max 16 requested :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨realStart, atReal⟩ := real requested
  let cutFloor := max realStart (max verticalStart ratioStart)
  refine ⟨cutFloor, ?_⟩
  intro i J ordinary z cut P late oldCut strip range
  let D := chartDetermination E P.path ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic
  have range' : MapsTo ordinary.value ordinary.domain E.domain := fun w hw =>
    chart (range (strip ▸ hw))
  have pathStart : P.path.start ≤ cut := P.start.trans (sub_le_self _ (by norm_num))
  have past {u : ℝ} (hu : cut < u) : P.path.start < u := pathStart.trans_lt hu
  have bg (u : ℝ) (hu : cut < u) (j : Fin (m + 1)) (r : ℕ) (hr : r ≤ realOrder) :
      |iteratedDeriv r (fun v => P.path.referenceBackground v j) u| ≤ M :=
    (realBg ordinary P.path strip range (fun v _ => P.reference v) j r u (by omega) (past hu)).trans (le_max_left _ _)
  obtain ⟨diverges, rateDiverges, gapDiverges⟩ := initialFamily_real_divergence A C.flag_saturated θPositive
    angles MNonnegative realOrder one order i P.path P.freeLog P.free_rules cut pathStart oldCut bg
  have realData (u : ℝ) (hu : cut < u) :=
    atReal i P.path u ((le_max_left _ _).trans (late.trans hu.le)) (past hu)
      (oldCut.trans_lt hu) P.freeLog P.anchor P.free_rules (bg u hu)
  have bgValue (u : ℝ) (hu : cut < u) (j : Fin (m + 1)) :
      |P.path.referenceBackground u j| ≤ M := by
    simpa only [iteratedDeriv_zero] using bg u hu j 0 (Nat.zero_le _)
  have nodeFloor (u : ℝ) (hu : cut < u) (j : Fin (m + 1)) : 16 ≤ P.path.referenceLog j u :=
    (le_max_left _ _).trans ((realData u hu).node j).1
  have gapFloor (u : ℝ) (hu : cut < u) (j l : Fin (m + 1)) (jl : j < l) :
      16 ≤ P.path.referenceLog j u - P.path.referenceLog l u :=
    (le_max_left _ _).trans ((realData u hu).gap j l jl).1
  have rateFloor (j : Fin (m + 1)) (u : ℝ) (hu : cut < u) : 8 ≤ P.path.rate j u := by
    linarith only [nodeFloor u hu j, ((realData u hu).node j).2.1]
  have atColumn (u : ℝ) (hu : cut < u) : InitialVerticalJetColumn P.path D u Br M pr fraction := by
    let h := realData u hu
    refine initialSelectedChart_jet_column E P.path ordinary P.entire strip range' pr fraction hu
      (past hu) rateFloor (fun v _ => P.reference v) P.free_rules (fun j => (h.node j).2.1)
      ?_ ?_ ?_ h.mixed (bgValue u hu) ?_ ?_
    · intro j l jl
      rcases jl.eq_or_lt with same | strict
      · simp [same]
      · linarith only [gapFloor u hu j l strict, (h.gap j l strict).2.1]
    · intro j
      have bound := (h.second j).trans (mul_le_mul_of_nonneg_right h.secondAtMost (sq_nonneg _))
      linarith only [bound]
    · intro j l jl r hr h₂
      exact (h.gap j l jl).2.2 r hr (h₂.trans two)
    · intro j
      simpa only [iteratedDeriv_one] using bg u hu j 1 one
    · intro j
      exact (verticalBg ordinary P.path strip range (fun v _ => P.reference v) j u (past hu)).mono
        (le_max_right _ _)
  have fromVertical (u : ℝ) (hu : cut < u) :=
    vertical P.path D u ((le_max_left _ _).trans ((le_max_right _ _).trans (late.trans hu.le)))
      (atColumn u hu) (fun j => verticalLe.trans ((le_max_right _ _).trans ((realData u hu).node j).1))
      (fun j l jl => verticalLe.trans ((le_max_right _ _).trans ((realData u hu).gap j l jl).1))
      (fun j l jl => ((realData u hu).gap j l jl).2.1)
  have refOne (u : ℝ) (hu : cut < u) (j : Fin (m + 1)) : 1 ≤ P.path.referenceLog j u := by
    linarith only [nodeFloor u hu j]
  have sepOne (u : ℝ) (hu : cut < u) (j l : Fin (m + 1)) (jl : j < l) :
      1 ≤ P.path.referenceLog j u - P.path.referenceLog l u := by
    linarith only [gapFloor u hu j l jl]
  have nodeJets (j : Fin (m + 1)) (u : ℝ) (hu : cut < u) : JetsAt N B p (P.path.referenceLog j) u := by
    intro r hr hrN
    exact (((realData u hu).node j).2.2.mono BrLe prLe (refOne u hu j)) r hr (hrN.trans NLe)
  have gapJets (j l : Fin (m + 1)) (u : ℝ) (jl : j < l) (hu : cut < u) :
      JetsAt N B p (fun v => P.path.referenceLog j v - P.path.referenceLog l v) u := by
    intro r hr hrN
    exact (((realData u hu).gap j l jl).2.2.mono BrLe prLe
      (sepOne u hu j l jl)) r hr (hrN.trans NLe)
  have direct (j : Fin (m + 1)) (l : Fin k) (r : ℕ) (w : ℂ) (jl : j ≤ F.freeNode l)
      (hr : r ≤ N) (inside : w ∈ angularRange P.path j 4 cut) :
      ‖realJet r (fun v => Complex.exp (P.path.freeLog ((v : ℂ) + Complex.I * w.im) l)) w.re‖ ≤
        Real.exp (3 * P.path.referenceLog (F.freeNode l) w.re) :=
    (fromVertical w.re inside.1).2.2 j l r w.im jl hr (abs_lt.mp inside.2)
  have enlarge (f : ℝ) (oneF : 1 ≤ f) : Bv * f * plog pv f ≤ B * f * plog p f :=
    mul_le_mul (mul_le_mul_of_nonneg_right BvLe (zero_le_one.trans oneF))
      (plog_mono_pow oneF (le_max_right _ _)) (plog_nonneg oneF _) (by
        exact mul_nonneg (by linarith only [BThree]) (zero_le_one.trans oneF))
  have largeSpeed (j : Fin (m + 1)) (h : 0 < j.val) (u : ℝ) (hu : cut < u)
      (large : B < P.path.enteringExceptional j) :
      Real.exp (P.path.enteringExceptional j) * Real.exp (u - P.path.anchor) / B ≤
        P.path.rate ⟨j.val - 1, by omega⟩ u := by
    let old := (A.test i).geometry
    have oldLe : old.constant ≤ B := (A.geometry_bound i).trans oldCap
    have oldLate : old.commonStart < u := by
      change (A.test i).geometry.commonStart < u
      rw [(A.test i).geometry_backstep]
      exact oldCut.trans_lt hu
    have constant := geometryConstant_ge_four old oldLate
    have hSpeed := initialPath_exceptional_large_speed old constant P.freeLog.symm P.anchor
      P.uncapped P.dependent true j h oldLate (past hu) (oldLe.trans_lt large)
    exact (div_le_div_of_nonneg_left (by positivity) old.constant_positive oldLe).trans hSpeed
  obtain ⟨exceptionalError, exceptional⟩ :=
    individual P.path cut (max 16 requested) realOrder one fraction realError exceptionalLe pathStart
      P.free_rules P.dependent realData (fun j u hu => bgValue u hu j)
  have auxiliaryExceptional (j : Fin (m + 1)) (h : 0 < j.val) (r : ℕ) (u : ℝ) (hu : cut < u) :=
    (exceptional j h r u hu).trans (add_le_add
      (mul_le_mul_of_nonneg_right BrLe (Setup.enteringExceptional_nonneg P.path j)) le_rfl)
  obtain ⟨H, Hconstant, Hpower, Herror, Hexc⟩ :=
    assemble (N := N) P.path D cut Br M pr fraction atColumn
      (initialChartDetermination_log_analytic E P.path ordinary.domain_open ordinary.holomorphic)
      (fun j u hu => by linarith only [nodeFloor u hu j]) diverges rateDiverges gapDiverges
      (fun j u hu => by
        have h := (((realData u hu).node j).2.2.mono BrLe prLe (refOne u hu j))
          1 (by decide) one
        rw [iteratedDeriv_one] at h
        exact (le_abs_self _).trans h)
      (fun j l u jl hu => by
        have h := (((realData u hu).gap j l jl).2.2.mono BrLe prLe (sepOne u hu j l jl))
          1 (by decide) one
        rw [iteratedDeriv_one] at h
        change |deriv (P.path.referenceLog j - P.path.referenceLog l) u| ≤ _ at h
        rw [deriv_sub ((P.path.referenceLog_smooth j).differentiable (by simp) u)
          ((P.path.referenceLog_smooth l).differentiable (by simp) u)] at h
        exact ⟨sepOne u hu j l jl, ((realData u hu).gap j l jl).2.1, (le_abs_self _).trans h⟩)
      (fun j h u hu => (realData u hu).relative j h |>.trans
        (mul_le_mul_of_nonneg_right (by linarith only [BThree])
          (by linarith only [rateFloor ⟨j.val + 1, h⟩ u hu])))
      nodeJets gapJets (fun j u hu => (realData u hu).second j)
      (fun j u hu => ((fromVertical u hu).1 j).mono (enlarge _ (refOne u hu j)))
      (fun j l u jl hu => ((fromVertical u hu).2.1 j l jl).mono (enlarge _ (sepOne u hu j l jl)))
      direct exceptionalError auxiliaryExceptional largeSpeed
  refine ⟨H, direct, Hconstant.le, Hpower.le, ?_, ?_, ?_, ?_⟩
  · intro u _
    rw [Herror]
    exact le_add_of_nonneg_right (ratioError.nonnegative u)
  · intro j l u hu jl
    refine (ratio i P.path u ((le_max_right _ _).trans ((le_max_right _ _).trans (late.trans hu.le)))
      (past hu) (oldCut.trans_lt hu) P.freeLog P.free_rules (bgValue u hu) j l jl).trans ?_
    dsimp only [error]
    linarith only [ω.nonnegative u]
  · exact fun j u hu => logLe.trans ((le_max_right _ _).trans ((realData u hu).node j).1)
  · exact fun j l u hu jl => logLe.trans ((le_max_right _ _).trans ((realData u hu).gap j l jl).1)

#print axioms selected_chart_auxiliary_estimates_of_compact_range

end Hilbert16.FramePolynomial.ChartRoomAssembly
