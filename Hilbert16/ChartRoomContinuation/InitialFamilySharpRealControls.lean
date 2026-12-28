import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialExceptionalLargeSpeed
import Hilbert16.ChartRoomContinuation.InitialExceptionalRealControl
import Hilbert16.ChartRoomContinuation.InitialExceptionalUncappedGapSupply
import Hilbert16.ChartRoomContinuation.InitialRelativeGapSupply
import Hilbert16.ChartRoomContinuation.InitialSaturatedCapTransfer
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.PackageProofs.RetainedContours.Construction.Exponential
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
/-! # Sharp real bounds for retained chart bands in a saturated family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.PackageProofs.RetainedContours

/-- Choose the real floors and extra modulus for the relative and exceptional
rate bounds before selecting any interpolated path. The original geometry
constant serves all three bounds. Source `02-flags.tex:409–501,793–829` and
`04-calculus.tex:46–57,785–786`. -/
theorem initialFamily_sharp_real_controls_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {V : FlagSequence F} (saturated : Saturated V)
    (M B : ℝ) (backgroundCap : 0 ≤ M) (rateCap : 0 ≤ B) (p : ℕ) :
    ∃ (floor U : ℝ) (extra : VanishingModulus), ∀ (i : ι) {P : FreePath F}
      {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
      (H : PathEstimates P D N width start) (ω : VanishingModulus) (u : ℝ),
      H.constant ≤ B → H.polylogPower ≤ p → U ≤ u → start < u → P.start < u →
      let T := A.test i
      T.workingAnchor - R.backstep < u → 4 ≤ T.geometry.constant →
      FollowsFreeRules P → P.freeLog = T.path.freeLog → P.anchor = T.path.anchor →
      (∀ l, P.uncappedAnchor (F.freeNode l) = T.path.uncappedAnchor (F.freeNode l)) →
      (∀ j, j ∉ Set.range F.freeNode → P.uncappedAnchor j = none) →
      (H.exceptional_error 6).value u + extra.value u ≤ ω.value u →
      (∀ j, floor ≤ P.referenceLog j u) →
      (∀ j l, j < l → floor ≤ P.referenceLog j u - P.referenceLog l u) →
      (∀ j, |P.referenceBackground u j| ≤ M) →
      (∀ j, |deriv (fun v => P.referenceBackground v j) u| ≤ M) →
      (∀ (j : Fin m) (h : j.val + 1 < m), let l : Fin m := ⟨j.val + 1, h⟩
        (P.rate j u - P.rate l u) / (P.referenceLog j u - P.referenceLog l u) ≤
          T.geometry.constant * P.rate l u) ∧
      (∀ (j : Fin m) (h : 0 < j.val),
        Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ u) ≤ T.geometry.constant * P.enteringExceptional j +
          ω.value u * (P.scale j u / (1 + P.referenceLog j u) ^ 6)) ∧
      ∀ (j : Fin m) (h : 0 < j.val), T.geometry.constant < P.enteringExceptional j →
        Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / T.geometry.constant ≤
          P.rate ⟨j.val - 1, by omega⟩ u := by
  obtain ⟨relativeFloor, tolerance, tolerancePositive, relative⟩ :=
    initialPath_relative_gaps_exists V M B backgroundCap rateCap p
  obtain ⟨gapFloor, logGap⟩ := initialPath_uncapped_log_gap_exists F M B backgroundCap rateCap p
  obtain ⟨extra, exceptional⟩ := initialExceptional_real_control_exists B (1 + Real.log 2) rateCap
    (by linarith only [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]) p
  obtain ⟨capFloor, caps⟩ := initialFamily_cap_transfer_exists A saturated tolerance tolerancePositive
  let clockCap := max 1 A.anchorFloor
  obtain ⟨clockFloor, clockBound⟩ := eventually_atTop.mp
    (Hilbert16.PackageProofs.RetainedContours.eventually_poly_le_exp clockCap 1)
  let floor := max 2 (max relativeFloor gapFloor)
  let U := max 0 (max capFloor clockFloor)
  refine ⟨floor, U, extra, ?_⟩
  intro i P D N width start H ω u cap power late estimateLate pathLate T oldCut constant rules freeLog
    anchor uncapped dependent error references gaps backgrounds velocities
  have two : 2 ≤ floor := le_max_left _ _
  have relativeFloorLe : relativeFloor ≤ floor := (le_max_left _ _).trans (le_max_right _ _)
  have gapFloorLe : gapFloor ≤ floor := (le_max_right _ _).trans (le_max_right _ _)
  have capLate : capFloor ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans late)
  have clockLate : clockFloor ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans late)
  have uNonnegative : 0 ≤ u := (le_max_left _ _).trans late
  have rateOne (j : Fin m) : 1 ≤ P.rate j u := by
    have lower := (H.first_bounds j u estimateLate).1
    have ref := two.trans (references j)
    linarith only [ref, lower]
  have rates (j : Fin m) : 1 ≤ P.rate j u ∧ P.referenceLog j u / 2 ≤ P.rate j u ∧
      |P.rate j u| ≤ B * P.referenceLog j u * plog p (P.referenceLog j u) := by
    obtain ⟨lower, upper⟩ := H.first_bounds j u estimateLate
    rw [abs_of_nonneg (zero_le_one.trans (rateOne j))]
    exact ⟨rateOne j, lower,
      upper.trans (poly_mono H.constant_positive.le cap power (H.positive j u estimateLate).1.le)⟩
  have ordered (j l : Fin m) (h : j ≤ l) : P.rate l u ≤ P.rate j u := by
    rcases h.eq_or_lt with same | strict
    · subst l
      exact le_rfl
    · exact (H.rate_order j l u strict estimateLate).le
  have expFloor (j : Fin m) : Real.exp u ≤ P.referenceLog j u := by
    rw [← P.smallest_log u pathLate]
    have last : j ≤ P.smallestNode := by
      rw [Fin.le_def]
      have size := j.isLt
      have isLast := P.smallest_last
      omega
    rcases last.eq_or_lt with same | strict
    · rw [same]
    · linarith only [two.trans (gaps j P.smallestNode strict)]
  have clock (j : Fin m) : u - P.anchor ≤ P.referenceLog j u := by
    have anchorBound : -P.anchor ≤ clockCap := by
      rw [anchor]
      have lower := A.anchor_floor i
      have upper : A.anchorFloor ≤ clockCap := le_max_right _ _
      change -A.anchorFloor ≤ T.path.anchor at lower
      linarith only [lower, upper]
    have uBound : u ≤ clockCap * u := le_mul_of_one_le_left uNonnegative (le_max_left _ _)
    calc
      _ ≤ clockCap * u + clockCap := by linarith only [anchorBound, uBound]
      _ = clockCap * (1 + u) ^ 1 := by rw [pow_one]; ring
      _ ≤ Real.exp u := clockBound u clockLate
      _ ≤ _ := expFloor j
  refine ⟨?_, ?_, ?_⟩
  · intro j h l
    have raw := relative P rules u pathLate
      (fun s => ⟨relativeFloorLe.trans (references s), (by norm_num : (1 : ℝ) ≤ 2).trans (two.trans (references s))⟩)
      (fun s t order => relativeFloorLe.trans (gaps s t order)) backgrounds velocities rates ordered clock
      (caps i P u capLate pathLate oldCut freeLog) j h
    exact raw.trans (mul_le_mul_of_nonneg_right (by linarith only [constant]) (zero_le_one.trans (rateOne l)))
  · intro j h
    let prev : Fin m := ⟨j.val - 1, by omega⟩
    have prevLt : prev < j := by rw [Fin.lt_def]; dsimp only [prev]; omega
    have positiveGap := (by norm_num : (0 : ℝ) < 2).trans_le (two.trans (gaps prev j prevLt))
    have logarithmic := logGap P rules u pathLate
      (fun s => ⟨gapFloorLe.trans (references s), (H.positive s u estimateLate).1.le⟩)
      (fun s t order => gapFloorLe.trans (gaps s t order)) backgrounds rates ordered clock dependent j h
    exact exceptional H cap power j h estimateLate (by linarith only [constant]) ω (expFloor j)
      error positiveGap logarithmic
  · intro j h large
    have oldLate : T.geometry.commonStart < u := by rwa [T.geometry_backstep]
    exact initialPath_exceptional_large_speed T.geometry constant freeLog.symm anchor uncapped dependent
      true j h oldLate pathLate large

#print axioms initialFamily_sharp_real_controls_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
