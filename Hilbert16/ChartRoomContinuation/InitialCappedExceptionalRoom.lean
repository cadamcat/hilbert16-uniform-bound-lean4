import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialCommonSideErrorBudget
import Hilbert16.ChartRoomContinuation.InitialExceptionalRoomTransfer
import Hilbert16.ChartRoomContinuation.InitialFreeOldSideResidual
import Hilbert16.ChartRoomContinuation.InitialFreeRoomScaleComparison
import Hilbert16.ChartRoomContinuation.InitialFreeSideDisplacement
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The common exceptional estimate at a capped free transition -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.PackageProofs.RetainedContours

/-- The selected room at a free node inherits the original exceptional
upper estimate at a free predecessor. The comparison uses one
reference floor independent of the member and the selected point.
Source: `02-flags.tex:602–634,793–818`, `04-calculus.tex:795–812`. -/
theorem initialFreeRoom_exceptional_upper_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (w cMax : ℝ) (constantMax : 0 < cMax) :
    ∃ floor : ℝ, ∀ {R : PacketRequest m n k b} (T : PacketTest F n b R)
      (rooms : ChartTestRooms E T) {P : FreePath F} {D : Bool → Fin m → BandDetermination P}
      {N : ℕ} {width start : ℝ} {H : PathEstimates P D N width start} (S : Setup H)
      (weight : S.w = w) (oldWeight : T.geometry.sideWeight = w) (power : S.K = T.geometry.sidePower)
      (constant : 4 ≤ T.geometry.constant) (within : T.geometry.constant ≤ cMax)
      (freeLog : P.freeLog = T.path.freeLog)
      (uncapped : ∀ l, P.uncappedAnchor (F.freeNode l) = T.path.uncappedAnchor (F.freeNode l))
      (sign : Bool) (j : Fin m) (positive : 0 < j.val)
      (prevFree : (⟨j.val - 1, by omega⟩ : Fin m) ∈ Set.range F.freeNode)
      (free : j ∈ Set.range F.freeNode) (z : ℂ) {side shift : ℝ} {bufferPower : ℕ},
      S.S0 < z.re → (T.geometry.room sign j).start < z.re →
      P.start < z.re → floor ≤ P.referenceLog j z.re →
      P.referenceLog j z.re = T.path.referenceLog j z.re →
      P.rate j z.re = T.path.rate j z.re →
      T.geometry.error.value z.re ≤ 1 / 100 →
      (∀ l, j < l → l ∉ Set.range F.freeNode →
        T.path.referenceLog l z.re ≤ P.referenceLog j z.re / 2 ∧
          P.referenceLog l z.re ≤ P.referenceLog j z.re / 2) →
      S.K + 2 ≤ (bufferPower : ℝ) → bufferPower ≤ 6 →
      side ∈ Icc (S.lroot sign j 1 z.re) (S.lroot sign j 2 z.re) →
      |shift| ≤ 1 / 100 →
      ((D sign j).barrier j S.w S.K (atHeight sign z.re side)).re + shift = 0 →
      0 ≤ signedHeight sign z →
      signedHeight sign z ≤ side + 2 * (2 /
        (T.geometry.constant * P.rate j z.re * (1 + P.referenceLog j z.re) ^ bufferPower)) →
      |signedHeight sign z| ≤ 2 / P.rate j z.re →
      th (D sign j) sign j z.re (signedHeight sign z) ≤ Real.pi / 2 →
      Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ z.re) ≤
        T.geometry.constant * P.enteringExceptional j +
          ((2 * Real.exp 2) * T.geometry.error.value z.re) * ((D sign j).scale j z).re := by
  obtain ⟨floor, budget⟩ := initialCommonSide_error_budget_exists
    (W := w) (M := (m : ℝ)) constantMax
  refine ⟨floor, ?_⟩
  intro R T rooms P D N width start H S weight oldWeight power constant within freeLog uncapped sign j
    positive prevFree free z side shift bufferPower late oldLate pathLate large reference rate error dependent
    bufferOrder powerBound bracket shiftBound equation nonnegative upper height phase
  let G := T.geometry
  let u := z.re
  let t := (G.room sign j).side u
  let v := atHeight sign u t
  have vReal : v.re = u := atHeight_re _ _ _
  obtain ⟨oldInside, sideNonnegative, sideHeight, sidePhase, sameLog, residual⟩ :=
    initialFree_oldSide_residual E T rooms S (weight.trans oldWeight.symm) power freeLog sign j free late
      oldLate rate error dependent
  change v ∈ (G.room sign j).domain at oldInside
  change (G.determination sign j).logarithm j v = (D sign j).logarithm j v at sameLog
  have nTwo : 2 ≤ bufferPower := by
    exact_mod_cast (show (2 : ℝ) ≤ (bufferPower : ℝ) by linarith only [S.hK2, bufferOrder])
  obtain ⟨firstLevel, displacementBudget⟩ := budget large (by linarith only [constant]) within constant
    ((S.reg late).rate_pos' j) (S.ε_pos j) (S.rate_le_sq late j) nTwo powerBound error shiftBound
  rw [← weight] at firstLevel displacementBudget
  have displacement := (initialSetup_shifted_side_displacement_le S sign j late sideNonnegative
    sideHeight sidePhase residual firstLevel bracket equation).trans displacementBudget
  have onSide : signedHeight sign v ≤ (G.room sign j).side v.re := by
    rw [vReal]
    exact (signedHeight_atHeight sign u t).le
  have oldMargin := G.inward_buffer sign j v oldInside onSide
  have laterNonnegative : 0 ≤ G.sideWeight *
      (∑ l ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale l v).re) := by
    apply mul_nonneg G.sideWeight_positive.le
    apply Finset.sum_nonneg
    intro l hl
    have row := G.retained_buffer sign j l v (Finset.mem_filter.mp hl).2.le oldInside
    have lateRoom := G.reference_positive sign j l v.re oldInside.1
    exact (div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith only [lateRoom]) _)).trans row
  have oldBufferAtV : T.path.scale j v.re / (G.constant * (T.path.referenceLog j v.re) ^ (G.sidePower + 1)) ≤
      ((D sign j).scale j v).re := by
    rw [BandDetermination.scale, ← sameLog]
    exact (le_add_of_nonneg_left laterNonnegative).trans oldMargin
  have oldBuffer : Real.exp (P.referenceLog j u) / (G.constant * (P.referenceLog j u) ^ (S.K + 1)) ≤
      ((D sign j).scale j v).re := by
    rw [vReal, FreePath.scale, ← reference, ← power] at oldBufferAtV
    exact oldBufferAtV
  have comparable := initialSetup_scale_comparison_of_side_displacement S sign j late constant bufferOrder
    sideNonnegative sideHeight sidePhase nonnegative height phase displacement upper oldBuffer
  rw [atHeight_signedHeight] at comparable
  exact initialExceptional_transfer_at_free_predecessor G (D sign j) freeLog.symm uncapped
    positive prevFree oldInside vReal pathLate le_rfl (Setup.enteringExceptional_nonneg P j)
    (by simpa only [BandDetermination.scale, sameLog] using comparable)

#print axioms initialFreeRoom_exceptional_upper_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
