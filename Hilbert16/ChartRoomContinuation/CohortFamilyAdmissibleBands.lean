import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SmallJetWindows
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.CohortChartTrials
import Hilbert16.ChartRoomContinuation.CohortFamilyRoomExceptional
import Hilbert16.ChartRoomContinuation.CohortVerticalBackgrounds
import Hilbert16.ChartRoomContinuation.InitialAdmissibleChartBandAtCut
import Hilbert16.ChartRoomContinuation.InitialAdmissibleChartGeometry
import Hilbert16.ChartRoomContinuation.InitialAuxiliaryTargets
import Hilbert16.ChartRoomContinuation.InitialChartBandGeometry
import Hilbert16.ChartRoomContinuation.InitialChartCutDomain
import Hilbert16.ChartRoomContinuation.InitialCommonAdmissibleContourSetup
import Hilbert16.ChartRoomContinuation.InitialFamilyAdmissibleBands
import Hilbert16.ChartRoomContinuation.InitialFamilySharpRealControls
import Hilbert16.ChartRoomContinuation.InitialLeastRoomBuffer
import Hilbert16.ChartRoomContinuation.InitialPastHalfOriginalSide
import Hilbert16.ChartRoomContinuation.InitialSamplePathAtCut
import Hilbert16.ChartRoomContinuation.InitialSideCorrectionEnvelope
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The common band construction at the original side parameters -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.PackageProofs.RetainedContours Hilbert16.InversePackets.DatumEstimates Hilbert16.TerminalAtlas
open scoped Topology

/-- All floors and the error modulus of the final bands are common
before the selection. The wider auxiliary rooms can also use the
individual exceptional moduli of the path estimates.
Source: `02-flags.tex:338–424,581–634,793–829` and `04-calculus.tex:46–57,795–817`. -/
theorem chartFamily_admissible_chart_bands_exists
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest (m + 1) n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (rooms : FixedChartRooms E A.test)
    {compactRange : Set (ComplexSpace n)} (compact : IsCompact compactRange) (chart : compactRange ⊆ E.domain)
    (order : ∀ i, 2 ≤ (A.test i).geometry.jetOrder)
    (half : ∀ i j, (A.test i).geometry.epsilon j ≤ 1 / 2)
    (M B : ℝ) (backgroundCap : 0 ≤ M) (rateCap : 1 ≤ B) (p N : ℕ)
    {cap : ℝ} (geometryCap : A.commonBound ≤ cap) (baseError : VanishingModulus) :
    ∃ (floor U : ℝ) (ω : VanishingModulus),
      ∀ (points : ι → ℂ) {J : ℕ} (ordinary : ι → OrdinaryTest n b J) (cut : ι → ℝ)
        (Q : ∀ i, InitialChartSamplePath E (A.test i) (points i) (ordinary i) (cut i))
        (H : ∀ i, PathEstimates (Q i).path (fun _ _ => chartDetermination E (Q i).path
          (ordinary i).value (ordinary i).domain (ordinary i).domain_open (ordinary i).holomorphic) N 4 (cut i)),
        (∀ i, U ≤ cut i) → (∀ i, cut i < (points i).re) →
        (∀ i, (A.test i).workingAnchor - R.backstep ≤ cut i) →
        (∀ i, (ordinary i).domain = interpolationStrip 1) →
        (∀ i, MapsTo (ordinary i).value (interpolationStrip 1) compactRange) →
        (∀ i (j : Fin (m + 1)) (l : Fin k) (r : ℕ) (z : ℂ), j ≤ F.freeNode l → r ≤ N →
          z ∈ angularRange (Q i).path j 4 (cut i) →
          ‖realJet r (fun u => Complex.exp ((Q i).path.freeLog ((u : ℂ) + Complex.I * z.im) l)) z.re‖ ≤
            Real.exp (3 * (Q i).path.referenceLog (F.freeNode l) z.re)) →
        (∀ i, (H i).constant ≤ B) → (∀ i, (H i).polylogPower ≤ p) →
        (∀ i u, cut i < u → (H i).error.value u ≤ baseError.value u) →
        (∀ i j l u, cut i < u → j < l →
          gapRatio B p ((Q i).path.referenceLog j u - (Q i).path.referenceLog l u) ≤ baseError.value u) →
        (∀ i j u, cut i < u → floor ≤ (Q i).path.referenceLog j u) →
        (∀ i j l u, cut i < u → j < l →
          floor ≤ (Q i).path.referenceLog j u - (Q i).path.referenceLog l u) →
        (∀ i j u, cut i < u → |(Q i).path.referenceBackground u j| ≤ M ∧
          |deriv (fun v => (Q i).path.referenceBackground v j) u| ≤ M) →
        ∀ i, ∃ G : InitialAdmissibleChartGeometry E (A.test i) (points i) (ordinary i) cap,
          G.path = (Q i).path ∧ G.geometry.commonStart = cut i ∧ G.geometry.error = ω ∧
            G.geometry.constant = (A.test i).geometry.constant ∧ G.geometry.polylogPower = p + 1 ∧
            G.geometry.jetOrder = N := by
  obtain ⟨w₀, _, fixed⟩ := rooms.2
  let w := max 2 w₀
  have wEq (i : ι) : w = (A.test i).geometry.sideWeight := by
    have lower := (A.test i).geometry.sideWeight_large
    rw [(fixed i).1] at lower
    exact (max_eq_right lower).trans (fixed i).1.symm
  obtain ⟨θ₀, θPositive, angle⟩ := fixed_chart_angle_floor E A rooms
  let θ := min θ₀ (1 / 2)
  have θPos : 0 < θ := lt_min θPositive (by norm_num)
  have θHalf : θ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨setupFloor, setup⟩ := initialCommon_admissibleContourSetup_exists (m + 1)
    (zero_le_one.trans rateCap) (show 2 ≤ w from le_max_left _ _) θPos θHalf p
  obtain ⟨sharpFloor, sharpU, extra, sharp⟩ :=
    initialFamily_sharp_real_controls_exists A C.flag_saturated M B backgroundCap (zero_le_one.trans rateCap) p
  obtain ⟨exceptionalFloor, exceptionalU, roomError, inherited⟩ :=
    chartFamily_room_exceptional_exists E A rooms compact chart order C.flag_saturated backgroundCap
  let window := A.geometry_error.windowSup 1 (1 / 100) (by norm_num)
  let ω : VanishingModulus := {
    value := fun u => baseError.value u + roomError.value u + window.value u
    nonnegative := fun u => add_nonneg (add_nonneg (baseError.nonnegative u) (roomError.nonnegative u))
      (window.nonnegative u)
    tends_zero := by simpa using (baseError.tends_zero.add roomError.tends_zero).add window.tends_zero }
  have baseLe (u : ℝ) : baseError.value u ≤ ω.value u := by
    change _ ≤ baseError.value u + roomError.value u + window.value u
    linarith only [roomError.nonnegative u, window.nonnegative u]
  obtain ⟨smallU, small⟩ := eventually_atTop.mp
    (ω.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
  obtain ⟨oldU, oldSmall⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
  let floor := max (max 11 (Real.exp B)) (max setupFloor (max sharpFloor exceptionalFloor))
  let U := max sharpU (max exceptionalU (max smallU oldU))
  refine ⟨floor, U, ω, ?_⟩
  intro points J ordinary cut Q H late column oldCut strip range direct capBound powerBound errors ratio
    references gaps backgrounds
  have pastOld (i : ι) : (A.test i).workingAnchor - R.backstep < (points i).re :=
    (oldCut i).trans_lt (column i)
  have oldError (i : ι) := A.geometry_error_bound i (points i).re (pastOld i).le
  have oldColumn (i : ι) : oldU ≤ (points i).re := by
    have h : oldU ≤ U := by dsimp only [U]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (h.trans (late i)).trans (column i).le
  obtain ⟨shift, shiftContinuous, shiftAtColumn, shiftBound⟩ := initialSideCorrection_exists A.geometry_error
    (fun i => (points i).re) (fun i => (A.test i).geometry.error.value (points i).re)
    (fun i => (A.test i).geometry.error.nonnegative _)
    (fun i => (oldError i).trans (oldSmall _ (oldColumn i)).le) oldError
  intro i
  let T := A.test i
  let P := (Q i).path
  let z := points i
  have setupSmall (u : ℝ) (hu : cut i ≤ u) : ω.value u ≤ 1 / 100 := by
    have bound : smallU ≤ U := by dsimp only [U]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (small u ((bound.trans (late i)).trans hu)).le
  have setupLe : setupFloor ≤ floor := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨S, setupConstant, setupPower, setupWeight, sidePower, epsilon, _, setupStart⟩ :=
    setup (H i) le_rfl (capBound i) (powerBound i) T.geometry.epsilon
      (fun j => ⟨(min_le_left _ _).trans (angle i j), half i j⟩) (cut i) T.geometry.sidePower le_rfl
      T.geometry.sidePower_lower T.geometry.sidePower_upper
      (fun u hu => (errors i u hu).trans ((baseLe u).trans (setupSmall u hu.le)))
      (fun j u hu => setupLe.trans (references i j u hu))
      (fun j l u hu jl => setupLe.trans (gaps i j l u hu jl))
  let auxiliary : VanishingModulus := {
    value := fun u => ω.value u + extra.value u + ((H i).exceptional_error 6).value u +
      ((H i).exceptional_error 8).value u
    nonnegative := fun u => add_nonneg (add_nonneg (add_nonneg (ω.nonnegative u) (extra.nonnegative u))
      (((H i).exceptional_error 6).nonnegative u)) (((H i).exceptional_error 8).nonnegative u)
    tends_zero := by
      simpa using (((ω.tends_zero.add extra.tends_zero).add ((H i).exceptional_error 6).tends_zero).add
        ((H i).exceptional_error 8).tends_zero) }
  have auxLe (u : ℝ) : ω.value u ≤ auxiliary.value u := by
    dsimp only [auxiliary]
    linarith only [extra.nonnegative u, ((H i).exceptional_error 6).nonnegative u,
      ((H i).exceptional_error 8).nonnegative u]
  have err : ErrorControl S auxiliary := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rw [setupStart] at hu
      exact (errors i u hu).trans ((baseLe u).trans (auxLe u))
    · intro u hu
      dsimp only [auxiliary]
      linarith only [extra.nonnegative u, ω.nonnegative u, ((H i).exceptional_error 6).nonnegative u]
    · intro u hu j l jl
      rw [setupStart] at hu
      rw [setupConstant, setupPower]
      exact (ratio i j l u hu jl).trans ((baseLe u).trans (auxLe u))
  have sharpLe : sharpFloor ≤ floor := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have pathCut : P.start ≤ cut i := by
    change (Q i).path.start ≤ cut i
    linarith only [(Q i).start]
  have oldLate : T.geometry.commonStart < z.re := by
    rw [T.geometry_backstep]
    exact pastOld i
  have constant : 4 ≤ T.geometry.constant := geometryConstant_ge_four T.geometry oldLate
  have sharpBounds (u : ℝ) (hu : cut i < u) :=
    have afterPath := pathCut.trans_lt hu
    have afterSharp := (le_max_left _ _).trans ((late i).trans hu.le)
    have excLe : ((H i).exceptional_error 6).value u + extra.value u ≤ auxiliary.value u := by
      dsimp only [auxiliary]
      linarith only [ω.nonnegative u, ((H i).exceptional_error 8).nonnegative u]
    sharp i (H i) auxiliary u (capBound i) (powerBound i) afterSharp hu afterPath ((oldCut i).trans_lt hu)
      constant (Q i).free_rules (Q i).freeLog (Q i).anchor (Q i).uncapped (Q i).dependent excLe
      (fun j => sharpLe.trans (references i j u hu)) (fun j l jl => sharpLe.trans (gaps i j l u hu jl))
      (fun j => (backgrounds i j u hu).1) (fun j => (backgrounds i j u hu).2)
  have pathInChart : MapsTo (ordinary i).value (ordinary i).domain E.domain := fun v hv =>
    chart (range i (strip i ▸ hv))
  have cutDomain := initialSelectedChart_cut_domain E P (ordinary i) (Q i).entire (strip i) pathInChart
    (cut := S.S0) (fun j u late => (by norm_num : (8 : ℝ) ≤ 50).trans (S.rate_ge_50 late j))
    (fun j u late => (by norm_num : (1 : ℝ) ≤ 100).trans ((S.reg late).f_ge j))
  obtain ⟨bufferOrder, bufferSix, bufferOld⟩ :=
    initialRoom_least_buffer_bounds T.geometry.sidePower_upper (rooms.1 i).2.2.1
  let buffer := ⌈T.geometry.sidePower + 2⌉₊
  have bufferS : S.K + 2 ≤ (buffer : ℝ) := by rwa [sidePower]
  have referenceExp : Real.exp B ≤ floor := (le_max_right _ _).trans (le_max_left _ _)
  have excFloorLe : exceptionalFloor ≤ floor :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have excLate : exceptionalU ≤ cut i := (le_max_left _ _).trans ((le_max_right _ _).trans (late i))
  have roomBound := inherited i (ordinary i) z (cut i) (Q i) excLate (oldCut i) (strip i) (range i) constant
    (fun l u hu => (backgrounds i l u hu).1) (fun l u hu => excFloorLe.trans (references i l u hu))
    S setupStart.le (setupWeight.trans (wEq i)) sidePower bufferS bufferSix
  let D := fun (_ : Bool) (_ : Fin (m + 1)) => chartDetermination E P (ordinary i).value
    (ordinary i).domain (ordinary i).domain_open (ordinary i).holomorphic
  have exceptional (sign : Bool) (j : Fin (m + 1)) (h : 0 < j.val) (v : ℂ) (side : ℝ)
      (hu : S.S0 < v.re) (positive : 0 ≤ signedHeight sign v)
      (upper : signedHeight sign v < side + 2 * (2 /
        (T.geometry.constant * P.rate j v.re * (1 + P.referenceLog j v.re) ^ buffer)))
      (height : |signedHeight sign v| ≤ 2 / P.rate j v.re)
      (phase : |th (D sign j) sign j v.re (signedHeight sign v)| ≤ Real.pi / 2)
      (bracket : side ∈ Icc (S.lroot sign j 1 v.re) (S.lroot sign j 2 v.re))
      (equation : ((D sign j).barrier j S.w S.K (atHeight sign v.re side)).re + shift i v.re = 0)
      (retained : P.scale j v.re / (1 + P.referenceLog j v.re) ^ buffer ≤ ((D sign j).scale j v).re) :
      Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ v.re) ≤
        T.geometry.constant * P.enteringExceptional j + ω.value v.re * ((D sign j).scale j v).re := by
    have bound := roomBound sign j h v side (shift i v.re) (setupStart ▸ hu) positive upper
      height phase bracket (by
        rw [abs_of_nonneg (shiftBound i v.re).1]
        exact (shiftBound i v.re).2.1) equation retained
    have errorLe : roomError.value v.re ≤ ω.value v.re := by
      dsimp only [ω]
      linarith only [baseError.nonnegative v.re, window.nonnegative v.re]
    have positiveScale := (div_nonneg (Real.exp_pos _).le
      (pow_nonneg (by linarith only [(S.reg hu).f_ge j]) _)).trans retained
    exact bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right errorLe positiveScale))
  have setupLate : S.S0 < z.re := by
    rw [setupStart]
    exact column i
  obtain ⟨G, startEq, errorEq, constantEq, polylogEq, sideEq, bufferEq, orderEq, weightEq, angleEq,
      determination, root, rootLower, upper, side, collar, aligned, height⟩ :=
    initialAdmissibleChartBand_of_setup_at_cut E T (rooms.1 i) z (ordinary i) S ω auxiliary
      (capBound i) (powerBound i) ((A.geometry_bound i).trans geometryCap)
      (setupWeight.trans (wEq i)) sidePower epsilon bufferS (by rwa [setupStart]) setupLate oldLate err
      (fun u hu => (errors i u (setupStart ▸ hu)).trans (baseLe u))
      (fun u hu j l jl => by rw [setupConstant, setupPower]; exact (ratio i j l u (setupStart ▸ hu) jl).trans (baseLe u))
      (fun j u hu => referenceExp.trans (references i j u (setupStart ▸ hu)))
      (fun j l u hu jl => referenceExp.trans (gaps i j l u (setupStart ▸ hu) jl))
      (fun sign j => (cutDomain sign j).2.2) (direct i)
      (fun j h u hu => (sharpBounds u (setupStart ▸ hu)).1 j h)
      (fun j h u hu => (sharpBounds u (setupStart ▸ hu)).2.1 j h)
      (fun j h u hu => (sharpBounds u (setupStart ▸ hu)).2.2 j h)
      (shift i) (shiftContinuous i) (fun u _ => ⟨(shiftBound i u).1, (shiftBound i u).2.1⟩)
      (fun u _ => (shiftBound i u).2.2.trans (by
        dsimp only [ω]; linarith only [baseError.nonnegative u, roomError.nonnegative u]))
      exceptional (shiftAtColumn i).ge (Q i).freeLog (fun j => ((Q i).matched j).2.symm)
  refine ⟨{
    path := P
    geometry := G
    order := N
    start := cut i
    estimates := H i
    setup := S
    determination := determination
    weight := setupWeight.trans (wEq i)
    power := sidePower
    setupLate := setupLate
    geometryLate := by rw [startEq, setupStart]; exact column i
    angle := fun j => (congrFun angleEq j).symm
    freeLog := (Q i).freeLog
    matched := (Q i).matched
    error := by rw [errorEq]; exact (setupSmall z.re (column i).le).trans (by norm_num)
    collar := collar
    root := root
    capBound := constantEq.trans_le ((A.geometry_bound i).trans geometryCap)
    compatible := constantEq.le
    side := side
    aligned := fun sign j _ => aligned sign j
    geometryWeight := weightEq
    buffer_admissible := by rwa [sideEq, bufferEq]
    buffer_old := by rwa [bufferEq]
    buffer_six := by rwa [bufferEq]
    rootLower := fun sign u hu => by
      have past : S.S0 < u := by rwa [← startEq, ← G.common_start sign 0]
      exact rootLower sign u past
    roomHeight := height
    upperShape := fun sign j u hu => by
      rw [bufferEq]
      have past : S.S0 < u := by rwa [← startEq, ← G.common_start sign j]
      exact upper sign j u past
    }, rfl, startEq.trans setupStart, errorEq, constantEq, polylogEq, orderEq⟩

#print axioms chartFamily_admissible_chart_bands_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
