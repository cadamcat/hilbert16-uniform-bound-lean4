import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BandCompatibilityWitness
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialFamilyIncidentSixthPower
import Hilbert16.ChartRoomContinuation.InitialMatchedShiftedSideAlignment
import Hilbert16.ChartRoomContinuation.InitialRootGeometry
import Hilbert16.ChartRoomContinuation.InitialShiftedGeometryControlSupply
import Hilbert16.ChartRoomContinuation.InitialShiftedSixthPowerGeometry
import Hilbert16.ChartRoomContinuation.InitialSideTargetUnique
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.Geometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
/-! # Corrected chart-band geometry at a selected column -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.PackageProofs.RetainedContours

theorem geometryConstant_ge_four
    {m k : ℕ} {F : FlagSignature (m + 1) k} {P : FreePath F}
    (G : AngularGeometry P) {u : ℝ} (late : G.commonStart < u) : 4 ≤ G.constant := by
  let j : Fin (m + 1) := 0
  have roomLate := (G.common_start true j).trans_lt late
  have rate := G.rates_positive true j u roomLate
  have collar := (G.collar_width_lower true j u roomLate).trans
    (G.collar_width_quarter true j u roomLate)
  by_contra! less
  have denominator := mul_lt_mul_of_pos_right less (pow_pos rate 2)
  exact (not_lt_of_ge collar)
    (div_lt_div_of_pos_left (G.epsilon_positive j)
      (mul_pos G.constant_positive (pow_pos rate 2)) denominator)

/-- Choose the original geometry constant and align the corrected side at
each matched original side target. The room starts at the same cut as the
broad geometry and keeps its determination and good collar.
Source `02-flags.tex:581–630,659–697` and `04-calculus.tex:695–745,795–812`. -/
theorem initialChartBandGeometry_exists
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest (m + 1) n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T) (z : ℂ)
    {M : ℕ} (ordinary : OrdinaryTest n b M) {P : FreePath F}
    {N : ℕ} {width start : ℝ} {H : PathEstimates P (fun _ _ =>
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
      N width start} (S : Setup H)
    (compatible : BandCompatible H S.S0) (weight : S.w = T.geometry.sideWeight) (power : S.K = 4)
    (base : AngularGeometry P) {cut : ℝ} (cutLate : S.S0 < cut) (column : cut < z.re)
    (baseStart : base.commonStart = cut) (baseDet : ∀ sign j, base.determination sign j =
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
    (baseWeight : base.sideWeight = S.w) (basePower : base.sidePower = S.K)
    {cap : ℝ} (capBound : T.geometry.constant ≤ cap)
    {p : ℕ} (controls : InitialShiftedGeometryControls base T.geometry.constant p)
    (baseRoot : ∀ sign j u, cut < u → j.val = 0 →
      (base.room sign j).lower u = -(1 / P.rate j u))
    (baseGood : ∀ sign j u, cut < u → (base.room sign j).good u = S.good sign j u)
    (baseCollar : ∀ sign j, (base.room sign j).collarWidth = S.cw j)
    (baseUpper : ∀ sign j u, cut < u → (base.room sign j).upper u = S.upr sign j u)
    (ratioError : ∀ u, cut < u → ∀ i l, i < l →
      gapRatio S.C S.Pw (P.referenceLog i u - P.referenceLog l u) ≤ base.error.value u)
    (shift : ℝ → ℝ) (continuousShift : Continuous shift)
    (shiftBounds : ∀ u, S.S0 < u → 0 ≤ shift u ∧ shift u ≤ 1 / 100)
    (shiftError : ∀ u, cut < u → shift u ≤ base.error.value u)
    (shiftPays : T.geometry.error.value z.re ≤ shift z.re)
    (oldLate : T.geometry.commonStart < z.re) (small : base.error.value z.re ≤ 1 / 2)
    (angle : ∀ j, T.geometry.epsilon j = base.epsilon j) (freeLog : P.freeLog = T.path.freeLog)
    (matched : ∀ j, T.path.referenceLog j z.re = P.referenceLog j z.re ∧
      T.path.rate j z.re = P.rate j z.re)
    (referenceLarge : ∀ j, 11 ≤ T.path.referenceLog j z.re) :
    ∃ G : InitialChartBandGeometry E T z ordinary cap, G.path = P ∧
      G.geometry.commonStart = cut ∧ G.geometry.error = base.error ∧
      G.geometry.constant = T.geometry.constant ∧ G.geometry.polylogPower = p ∧
      G.geometry.sidePower = 4 ∧ G.geometry.bufferPower = 6 ∧ G.geometry.jetOrder = base.jetOrder := by
  have roomLate (sign : Bool) (j : Fin (m + 1)) : (T.geometry.room sign j).start < z.re :=
    (T.geometry.common_start sign j).trans_lt oldLate
  have constant := geometryConstant_ge_four T.geometry oldLate
  have setupLate := cutLate.trans column
  obtain ⟨G, startEq, constantEq, polylogEq, jetEq, errorEq, epsilonEq, bufferEq, sideEq, weightEq,
      determination, root, shape⟩ :=
    initialShiftedSixthPowerGeometry_exists_at_constant S compatible (fun _ _ _ => rfl) base
      cutLate baseStart baseDet baseWeight basePower power constant controls baseRoot baseGood
      baseCollar baseUpper ratioError shift continuousShift shiftBounds shiftError
  have epsilon (j : Fin (m + 1)) : S.ε j = G.epsilon j := by
    have late : (base.room true j).start < z.re :=
      ((base.common_start true j).trans baseStart).trans_lt column
    have good := base.good_equation true j z.re late
    rw [baseGood true j _ column, baseDet] at good
    rw [epsilonEq]
    exact (div_left_inj' ((S.reg setupLate).rate_pos' j).ne').mp
      ((S.good_eq true j setupLate).1.symm.trans good)
  refine ⟨{
    path := P
    geometry := G
    order := N
    width := width
    start := start
    estimates := H
    setup := S
    determination := determination
    weight := weight
    power := power
    setupLate := setupLate
    geometryLate := startEq.trans_lt column
    angle := fun j => (angle j).trans (congrFun epsilonEq j).symm
    freeLog := freeLog
    matched := matched
    error := by rwa [errorEq]
    collar := fun sign j => by
      rw [(shape sign j z.re column).1, Setup.cw, epsilon]
    root := fun sign => root sign 0 z.re column rfl
    capBound := constantEq.trans_le capBound
    compatible := constantEq.le
    side := fun sign j => (shape sign j z.re column).2.1
    upper := fun sign j => by
      obtain ⟨_, _, _, _, widthEq, upperEq⟩ := shape sign j z.re column
      rw [upperEq, widthEq]
    aligned := fun sign j _ value =>
      initialMatchedChart_oldSide_le_shifted_side E T rooms ordinary S sign j (roomLate sign j)
        setupLate rfl weight power (matched j).2.symm freeLog
        (shiftPays.trans (shiftBounds z.re setupLate).2) (referenceLarge j) value shiftPays
        (shape sign j z.re column).2.2.1 (shape sign j z.re column).2.2.2.1
    geometryWeight := weightEq.trans weight
    rootLower := fun sign u late => root sign 0 u (by simpa only [G.common_start, startEq] using late) rfl
    upperShape := fun sign j u late =>
      (shape sign j u (by simpa only [G.common_start, startEq] using late)).2.2.2.2
    }, rfl, startEq, errorEq, constantEq, polylogEq, sideEq, bufferEq, jetEq⟩

/-- A single reference floor serves the corrected chart-band construction at
every selected column. The earlier broad room supplies the free-jet Cauchy
disks, and the final one supplies the contours at the prescribed cut.
Source `02-flags.tex:338–424,581–630` and `04-calculus.tex:46–57,795–812`. -/
theorem initialChartBandGeometry_of_setup_exists
    {m k : ℕ} {F : FlagSignature (m + 1) k} (pathCap : ℝ) (pathCapOne : 1 ≤ pathCap)
    (p N : ℕ) :
    ∃ floor : ℝ, ∀ {n : ℕ} {b : Space n} {C : RealFlagCoordinates F n b}
      (E : FlagChartExtension C) {R : PacketRequest (m + 1) n k b}
      (T : PacketTest F n b R) (rooms : ChartTestRooms E T) (z : ℂ)
      {M : ℕ} (ordinary : OrdinaryTest n b M) {P : FreePath F} {width start : ℝ}
      {H : PathEstimates P (fun _ _ =>
        chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
        N width start} (S : Setup H) {cut cap : ℝ} (ω : VanishingModulus),
      H.constant ≤ pathCap → H.polylogPower ≤ p → T.geometry.constant ≤ cap →
      S.w = T.geometry.sideWeight → S.K = 4 → S.ε = T.geometry.epsilon →
      S.S0 < cut - 1 → P.start ≤ cut - 1 → cut < z.re → T.geometry.commonStart < z.re →
      ErrorControl S ω → (∀ u, cut - 1 ≤ u → ω.value u ≤ 1 / 2) →
      (∀ j u, cut < u → floor ≤ P.referenceLog j u) →
      (∀ i l u, cut < u → i < l → Real.exp pathCap ≤ P.referenceLog i u - P.referenceLog l u) →
      (∀ (i : Fin (m + 1)) (h : i.val + 1 < m + 1) u, cut < u →
        (P.rate i u - P.rate ⟨i.val + 1, h⟩ u) /
        (P.referenceLog i u - P.referenceLog ⟨i.val + 1, h⟩ u) ≤ T.geometry.constant * P.rate ⟨i.val + 1, h⟩ u) →
      (∀ (j : Fin (m + 1)) (h : 0 < j.val) u, cut < u →
        Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ u) ≤ T.geometry.constant * P.enteringExceptional j +
          ω.value u * (P.scale j u / (1 + P.referenceLog j u) ^ 6)) →
      (∀ (j : Fin (m + 1)) (h : 0 < j.val) u, cut < u → T.geometry.constant < P.enteringExceptional j →
        Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / T.geometry.constant ≤
          P.rate ⟨j.val - 1, by omega⟩ u) →
      ∀ shift : ℝ → ℝ, Continuous shift →
        (∀ u, S.S0 < u → 0 ≤ shift u ∧ shift u ≤ 1 / 100) →
        (∀ u, cut < u → shift u ≤ ω.value u) → T.geometry.error.value z.re ≤ shift z.re →
        P.freeLog = T.path.freeLog →
        (∀ j, T.path.referenceLog j z.re = P.referenceLog j z.re ∧ T.path.rate j z.re = P.rate j z.re) →
        (∀ j, 11 ≤ T.path.referenceLog j z.re) →
        ∃ G : InitialChartBandGeometry E T z ordinary cap, G.path = P ∧
          G.geometry.commonStart = cut ∧ G.geometry.error = ω ∧ G.geometry.constant = T.geometry.constant ∧
          G.geometry.polylogPower = p + 1 ∧ G.geometry.sidePower = 4 ∧ G.geometry.bufferPower = 6 ∧
          G.geometry.jetOrder = N := by
  obtain ⟨floor, build⟩ := initialShiftedGeometryControls_exists (F := F) pathCap pathCapOne p N
  refine ⟨floor, ?_⟩
  intro n b C E R T rooms z M ordinary P width start H S cut cap ω capBound powerBound geometryCap
    weight power angle earlierLate earlierPath column oldLate errors errorSmall referenceFloor gapFloor
    relative exceptional largeExceptional shift continuousShift shiftBounds shiftError shiftPays freeLog
    matched referenceLarge
  have cutLate : S.S0 < cut := by linarith only [earlierLate]
  have cutPath : P.start ≤ cut := by linarith only [earlierPath]
  have compatible : BandCompatible H S.S0 := by
    intro sign j h u late t nonnegative height
    exact H.bandCompatible_of_agreement (fun _ _ _ => rfl) sign j h u (S.hS0.trans_lt late)
      t nonnegative height
  have dominance (r j : Fin (m + 1)) (positive : 0 < F.coefficient r j)
      (leading : ∀ l, l < j → F.coefficient r l = 0) :
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ S.w := by
    rw [weight]
    exact T.geometry.dependency_dominance r j positive leading
  let earlier := S.geometry compatible earlierLate earlierPath dominance ω errors
  obtain ⟨base, baseStart, baseDet, baseAngle, baseRoot, _, _, _, basePower, baseWeight,
      baseError, baseOrder, contours⟩ :=
    initialRootExtendedGeometry_with_controls S compatible cutLate cutPath dominance ω errors
  have margin : max earlier.commonStart start + 1 ≤ base.commonStart := by
    rw [baseStart]
    change max (cut - 1) start + 1 ≤ cut
    rw [max_eq_left (S.hS0.trans earlierLate.le)]
    linarith
  have windowError (u : ℝ) (hu : base.commonStart - 1 ≤ u) :
      earlier.error.value u ≤ 1 ∧ H.error.value u ≤ 1 := by
    rw [baseStart] at hu
    have small := (errorSmall u hu).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact ⟨small, (errors.angular u (earlierLate.trans_le hu)).trans small⟩
  have control : InitialShiftedGeometryControls base T.geometry.constant (p + 1) := by
    refine build H S.hw earlier base (geometryConstant_ge_four T.geometry oldLate) capBound powerBound
      baseOrder.le margin windowError ?_ ?_ ?_ ?_ ?_
    · simpa only [baseStart] using referenceFloor
    · simpa only [baseStart] using gapFloor
    · simpa only [baseStart] using relative
    · intro sign j h w inside retained
      have late : cut < w.re := by
        have hStart := inside.1
        rwa [base.common_start sign j, baseStart] at hStart
      rw [baseError]
      exact (exceptional j h w.re late).trans
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left retained (ω.nonnegative _)))
    · intro sign j h u late
      rw [base.common_start sign j, baseStart] at late
      exact largeExceptional j h u late
  have good (sign : Bool) (j : Fin (m + 1)) (u : ℝ) (late : cut < u) :
      (base.room sign j).good u = S.good sign j u := by
    rw [congrFun (contours sign j).1 u, frz_of_le late.le]
  have upper (sign : Bool) (j : Fin (m + 1)) (u : ℝ) (late : cut < u) :
      (base.room sign j).upper u = S.upr sign j u := by
    rw [congrFun (contours sign j).2.2.1 u, frz_of_le late.le]
  have small : base.error.value z.re ≤ 1 / 2 := by
    rw [baseError]
    exact errorSmall z.re (by linarith only [column])
  obtain ⟨G, pathEq, startEq, errorEq, constantEq, polylogEq, sideEq, bufferEq, jetEq⟩ :=
    initialChartBandGeometry_exists E T rooms z ordinary S compatible weight power base cutLate column
      baseStart baseDet baseWeight basePower geometryCap control baseRoot good
      (fun sign j => (contours sign j).2.2.2.1) upper
      (fun u late i l il => by rw [baseError]; exact errors.ratio u (cutLate.trans late) i l il)
      shift continuousShift shiftBounds (fun u late => by rw [baseError]; exact shiftError u late)
      shiftPays oldLate small (congrFun (baseAngle.trans angle).symm) freeLog matched referenceLarge
  exact ⟨G, pathEq, startEq, errorEq.trans baseError, constantEq, polylogEq, sideEq, bufferEq, jetEq.trans baseOrder⟩

#print axioms initialChartBandGeometry_exists
#print axioms initialChartBandGeometry_of_setup_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
