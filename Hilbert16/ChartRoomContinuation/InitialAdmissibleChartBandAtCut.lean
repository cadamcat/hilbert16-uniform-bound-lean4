import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BandCompatibilityWitness
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialChartBandGeometry
import Hilbert16.ChartRoomContinuation.InitialContinuousSetupContours
import Hilbert16.ChartRoomContinuation.InitialMatchedSideBarrier
import Hilbert16.ChartRoomContinuation.InitialNormalizedContourRoot
import Hilbert16.ChartRoomContinuation.InitialRoomAtCut
import Hilbert16.ChartRoomContinuation.InitialRootGeometryAtCut
import Hilbert16.ChartRoomContinuation.InitialShiftedAdmissiblePowerGeometry
import Hilbert16.ChartRoomContinuation.InitialShiftedControlsAtCut
import Hilbert16.ChartRoomContinuation.InitialShiftedSixthPowerGeometry
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The initial chart bands on the prescribed forward range -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.PackageProofs.RetainedContours

/-- Uniform real floors and direct free-input jets suffice to place the
corrected initial chart bands at exactly the start of the contour setup.
The closed height bracket supplies the endpoint of the continuous contours.
Source: `02-flags.tex:288–295,338–424,581–634` and `04-calculus.tex:46–57,795–812`. -/
theorem initialAdmissibleChartBand_of_setup_at_cut
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest (m + 1) n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T) (z : ℂ)
    {M : ℕ} (ordinary : OrdinaryTest n b M) {P : FreePath F}
    {N p : ℕ} {start pathCap cap : ℝ} {H : PathEstimates P (fun _ _ =>
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
      N 4 start} (S : Setup H) (ω auxiliaryError : VanishingModulus)
    (capBound : H.constant ≤ pathCap) (powerBound : H.polylogPower ≤ p)
    (geometryCap : T.geometry.constant ≤ cap) (weight : S.w = T.geometry.sideWeight)
    (power : S.K = T.geometry.sidePower) (angle : S.ε = T.geometry.epsilon)
    {buffer : ℕ} (bufferOrder : S.K + 2 ≤ (buffer : ℝ))
    (pathStart : P.start ≤ S.S0) (column : S.S0 < z.re) (oldLate : T.geometry.commonStart < z.re)
    (errors : ErrorControl S auxiliaryError)
    (angularError : ∀ u, S.S0 < u → H.error.value u ≤ ω.value u)
    (ratioError : ∀ u, S.S0 < u → ∀ i l, i < l →
      gapRatio S.C S.Pw (P.referenceLog i u - P.referenceLog l u) ≤ ω.value u)
    (referenceFloor : ∀ j u, S.S0 < u → Real.exp pathCap ≤ P.referenceLog j u)
    (gapFloor : ∀ i l u, S.S0 < u → i < l → Real.exp pathCap ≤ P.referenceLog i u - P.referenceLog l u)
    (cutDomain : ∀ sign j, ∀ t ∈ Icc (0 : ℝ) (2 / P.rate j S.S0), atHeight sign S.S0 t ∈
      (chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic).domain)
    (direct : ∀ (j : Fin (m + 1)) (l : Fin k) (r : ℕ) (w : ℂ), j ≤ F.freeNode l → r ≤ N →
      w ∈ angularRange P j 4 start →
      ‖realJet r (fun u => Complex.exp (P.freeLog ((u : ℂ) + Complex.I * w.im) l)) w.re‖ ≤
        Real.exp (3 * P.referenceLog (F.freeNode l) w.re))
    (relative : ∀ (i : Fin (m + 1)) (h : i.val + 1 < m + 1) u, S.S0 < u →
      (P.rate i u - P.rate ⟨i.val + 1, h⟩ u) /
      (P.referenceLog i u - P.referenceLog ⟨i.val + 1, h⟩ u) ≤ T.geometry.constant * P.rate ⟨i.val + 1, h⟩ u)
    (auxiliaryExceptional : ∀ (j : Fin (m + 1)) (h : 0 < j.val) u, S.S0 < u →
      Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ u) ≤ T.geometry.constant * P.enteringExceptional j +
        auxiliaryError.value u * (P.scale j u / (1 + P.referenceLog j u) ^ 6))
    (largeExceptional : ∀ (j : Fin (m + 1)) (h : 0 < j.val) u, S.S0 < u →
      T.geometry.constant < P.enteringExceptional j →
      Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / T.geometry.constant ≤
        P.rate ⟨j.val - 1, by omega⟩ u)
    (shift : ℝ → ℝ) (continuousShift : Continuous shift)
    (shiftBounds : ∀ u, S.S0 < u → 0 ≤ shift u ∧ shift u ≤ 1 / 100)
    (shiftError : ∀ u, S.S0 < u → shift u ≤ ω.value u)
    (exceptional : ∀ sign (j : Fin (m + 1)) (h : 0 < j.val) (v : ℂ) (side : ℝ),
      S.S0 < v.re → 0 ≤ signedHeight sign v →
      signedHeight sign v < side + 2 * (2 /
        (T.geometry.constant * P.rate j v.re * (1 + P.referenceLog j v.re) ^ buffer)) →
      |signedHeight sign v| ≤ 2 / P.rate j v.re →
      |th (chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic) sign j v.re (signedHeight sign v)| ≤ Real.pi / 2 →
      side ∈ Icc (S.lroot sign j 1 v.re) (S.lroot sign j 2 v.re) →
      ((chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic).barrier
        j S.w S.K (atHeight sign v.re side)).re + shift v.re = 0 →
      P.scale j v.re / (1 + P.referenceLog j v.re) ^ buffer ≤
        ((chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic).scale j v).re →
      Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ v.re) ≤ T.geometry.constant * P.enteringExceptional j +
        ω.value v.re *
          ((chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic).scale j v).re)
    (shiftPays : T.geometry.error.value z.re ≤ shift z.re)
    (freeLog : P.freeLog = T.path.freeLog) (matched : ∀ j, P.rate j z.re = T.path.rate j z.re) :
    ∃ G : AngularGeometry P, G.commonStart = S.S0 ∧ G.error = ω ∧ G.constant = T.geometry.constant ∧
      G.polylogPower = p + 1 ∧ G.sidePower = S.K ∧ G.bufferPower = buffer ∧ G.jetOrder = N ∧
      G.sideWeight = T.geometry.sideWeight ∧ G.epsilon = T.geometry.epsilon ∧
      (∀ sign j, G.determination sign j =
        chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic) ∧
      (∀ sign, (G.room sign 0).lower z.re = -(1 / P.rate 0 z.re)) ∧
      (∀ sign u, S.S0 < u → (G.room sign 0).lower u = -(1 / P.rate 0 u)) ∧
      (∀ sign j u, S.S0 < u →
        (G.room sign j).sideWidth u = 2 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ buffer) ∧
        (G.room sign j).upper u = (G.room sign j).side u + 2 * (G.room sign j).sideWidth u) ∧
      (∀ sign j, S.side sign j z.re ≤ (G.room sign j).side z.re) ∧
      (∀ sign j, (G.room sign j).collarWidth z.re = G.epsilon j / (4 * (P.rate j z.re) ^ 2)) ∧
      (∀ sign j,
        (let v := atHeight sign z.re ((T.geometry.room sign j).side z.re)
         ordinary.value v = T.ordinary.value v) →
        (T.geometry.room sign j).side z.re ≤ (G.room sign j).side z.re) ∧
      ∀ sign j w, w ∈ (G.room sign j).domain → |w.im| ≤ 2 / P.rate j w.re := by
  classical
  have compatible : BandCompatible H S.S0 := by
    intro sign j h u late t nonnegative height
    exact H.bandCompatible_of_agreement (fun _ _ _ => rfl) sign j h u (S.hS0.trans_lt late)
      t nonnegative height
  have dominance (r j : Fin (m + 1)) (positive : 0 < F.coefficient r j)
      (leading : ∀ l, l < j → F.coefficient r l = 0) :
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ S.w := by
    rw [weight]
    exact T.geometry.dependency_dominance r j positive leading
  have rateCut (j : Fin (m + 1)) : 0 < P.rate j S.S0 := by
    have bound := initialContinuousAt_le_at_right_endpoint continuousAt_const
      (rate_continuous P j).continuousAt (fun _ late => S.rate_ge_50 late j)
    linarith
  have logCut (j : Fin (m + 1)) : 0 < P.referenceLog j S.S0 := by
    have bound := initialContinuousAt_le_at_right_endpoint continuousAt_const
      (refLog_continuous P j).continuousAt (fun _ late => (S.reg late).f_ge j)
    linarith
  have rateClosed (j : Fin (m + 1)) (u : ℝ) (late : S.S0 ≤ u) : 0 < P.rate j u := by
    rcases late.eq_or_lt with same | after
    · exact same ▸ rateCut j
    · exact (S.reg after).rate_pos' j
  choose good side upper shifted cGood cSide cUpper cShifted shape using fun sign j =>
    initialSetup_contours_at_cut S sign j shift continuousShift shiftBounds
      (rateCut j) (logCut j) (cutDomain sign j)
  choose B starts collars agrees using fun sign j =>
    initialSetup_room_at_start S compatible sign (good sign) (side sign) (upper sign)
      (cGood sign) (cSide sign) (cUpper sign) (fun l u late => (shape sign l u late).1)
      (fun l u late => (shape sign l u late).2.1) (fun l u late => (shape sign l u late).2.2.1)
      rateClosed j
  obtain ⟨base, baseStart, baseDet, baseAngle, _, _, basePower, baseWeight, baseError, baseOrder,
      baseRoot, _, baseContours, baseCollar⟩ :=
    initialRootExtendedGeometry_at_cut S compatible pathStart dominance auxiliaryError errors B starts agrees collars rateCut
  have control : InitialShiftedGeometryControls base T.geometry.constant (p + 1) := by
    refine initialShiftedGeometryControls_at_cut H base (geometryConstant_ge_four T.geometry oldLate)
      capBound powerBound baseOrder.le (baseStart.symm ▸ S.hS0) ?_ ?_ ?_ direct ?_ ?_
    · simpa only [baseStart] using referenceFloor
    · simpa only [baseStart] using gapFloor
    · simpa only [baseStart] using relative
    · intro sign j h w inside retained
      have late : S.S0 < w.re := by
        have hStart := inside.1
        rwa [base.common_start sign j, baseStart] at hStart
      rw [baseError]
      exact (auxiliaryExceptional j h w.re late).trans
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left retained (auxiliaryError.nonnegative _)))
    · intro sign j h u late
      rw [base.common_start sign j, baseStart] at late
      exact largeExceptional j h u late
  have constant := geometryConstant_ge_four T.geometry oldLate
  obtain ⟨G, startEq, constantEq, polylogEq, jetEq, errorEq, epsilonEq, bufferEq, sideEq, weightEq,
      determination, root, finalShape, roomHeight⟩ :=
    initialShiftedAdmissiblePowerGeometry_exists_from_cut S compatible (fun _ _ _ => rfl) base
      le_rfl (fun j => ⟨rateCut j, by linarith only [logCut j]⟩) baseStart baseDet baseWeight basePower
      bufferOrder constant control baseRoot (fun sign j u late => (baseContours sign j u late).1)
      baseCollar (fun sign j u late => (baseContours sign j u late).2) ω angularError ratioError
      shift shiftBounds shiftError shifted (fun sign j => (cShifted sign j).continuousOn)
      (fun sign j h v late positive upper height phase retained => by
        have facts := (shape sign j v.re late).2.2.2
        exact exceptional sign j h v _ late positive upper height phase ⟨facts.1.le, facts.2.1.le⟩
          facts.2.2.2 retained)
      (fun sign j u late => (shape sign j u late).2.2.2)
  have oldRoomLate (sign : Bool) (j : Fin (m + 1)) : (T.geometry.room sign j).start < z.re :=
    (T.geometry.common_start sign j).trans_lt oldLate
  refine ⟨G, startEq, errorEq, constantEq, polylogEq, sideEq, bufferEq, jetEq.trans baseOrder,
    weightEq.trans weight, epsilonEq.trans (baseAngle.trans angle), determination,
    fun sign => root sign 0 z.re column rfl, fun sign u late => root sign 0 u late rfl, ?_, ?_, ?_, ?_, roomHeight⟩
  · intro sign j u late
    exact (finalShape sign j u late).2.2.2.2
  · exact fun sign j => (finalShape sign j z.re column).2.1
  · intro sign j
    rw [(finalShape sign j z.re column).1, Setup.cw, epsilonEq, baseAngle]
  · intro sign j value
    have facts := finalShape sign j z.re column
    exact initialMatchedChart_oldSide_le_shifted_side_same_power E T rooms ordinary S sign j
      (oldRoomLate sign j) column rfl weight power (matched j) freeLog
      (shiftPays.trans (shiftBounds _ column).2) value shiftPays facts.2.2.1 facts.2.2.2.1

#print axioms initialAdmissibleChartBand_of_setup_at_cut

end Hilbert16.FramePolynomial.ChartRoomAssembly
