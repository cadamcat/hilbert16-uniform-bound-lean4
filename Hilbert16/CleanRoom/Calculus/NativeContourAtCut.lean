import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialContinuousSetupContours
import Hilbert16.ChartRoomContinuation.InitialGeometryAtCut
import Hilbert16.ChartRoomContinuation.InitialNormalizedContourRoot
import Hilbert16.ChartRoomContinuation.InitialRoomAtCut
import Hilbert16.CleanRoom.Calculus.PreparedContourNativeCompatibility
import Hilbert16.CleanRoom.Calculus.PreparedContourRegime
import Hilbert16.CleanRoom.Calculus.PreparedNativeContour
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
/-! # Contours from the very start of the estimates

The good contour and the side contour of regular path estimates extend continuously to the start of the ray, when
the determination is given on the starting column. The angular rooms can therefore begin at the start itself.
Source: `02-flags.tex:581–697,793–835`; `03-separation.tex:114–147`; `04-calculus.tex:46–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.FramePolynomial.ChartRoomAssembly
open scoped Topology

/-- Regular path estimates with a determination on the starting column have angular rooms from the start on, at
prescribed side weight, side power and join angles.
Source: `02-flags.tex:581–697`; `03-separation.tex:114–147`; `04-calculus.tex:46–77`. -/
theorem nativeContour_at_cut (m : ℕ) {C weight minimum sidePower : ℝ}
    (Cnonnegative : 0 ≤ C) (weightLarge : 2 ≤ weight) (minimumPositive : 0 < minimum) (minimumSmall : minimum ≤ 1 / 2)
    (sideLower : 2 ≤ sidePower) (sideUpper : sidePower ≤ 4) (polylog : ℕ)
    (join : Fin m → ℝ) (joins : ∀ j, minimum ≤ join j ∧ 4 * join j * minimum ≤ 1) :
    ∃ floor : ℝ, ∀ {k : ℕ} {F : FlagSignature m k} {P : FreePath F} {D : BandDetermination P}
      {N : ℕ} {start : ℝ} (H : PathEstimates P (fun _ _ => D) N 4 start),
      H.constant ≤ C → H.polylogPower ≤ polylog → P.start ≤ start →
      (∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
        2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ weight) →
      (∀ u, start < u → H.error.value u ≤ 1 / 100) →
      (∀ u, start < u → ∀ i, floor ≤ P.referenceLog i u) →
      (∀ u, start < u → ∀ i j, i < j → floor ≤ P.referenceLog i u - P.referenceLog j u) →
      (∀ sign t, atHeight sign start t ∈ D.domain) →
      ∀ gap : VanishingModulus,
      (∀ u, start < u → ∀ i j, i < j →
        2 * Real.exp (-(P.referenceLog i u - P.referenceLog j u)) *
          (1 + 4 * C * (P.referenceLog i u - P.referenceLog j u) *
            (1 + Real.log (P.referenceLog i u - P.referenceLog j u)) ^ polylog) ≤ gap.value u) →
      ∃ G : AngularGeometry P, G.commonStart = start ∧ G.determination = (fun _ _ => D) ∧ G.sideWeight = weight ∧
        G.sidePower = sidePower ∧ G.epsilon = join ∧ G.constant = C + 104 ∧
        G.error = nativeContourError H.error (H.exceptional_error 8) gap ∧ G.jetOrder = N ∧
        G.polylogPower = polylog ∧ G.bufferPower = 8 ∧
        (∀ sign j u, start < u →
          (G.room sign j).upper u ≤ (G.room sign j).side u + 2 * (G.room sign j).sideWidth u ∧
          (G.room sign j).sideWidth u ≤ 2 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower)) ∧
        ∀ sign (j : Fin m), j.val = 0 → ∀ u, start < u → -(1 / P.rate j u) ≤ (G.room sign j).lower u := by
  classical
  obtain ⟨floor, serve⟩ := preparedContour_regime_of_logGapFloor m Cnonnegative
    (zero_lt_two.trans_le weightLarge) minimumPositive polylog
  refine ⟨floor, ?_⟩
  intro k F P D N start H const poly pStart dominating angular nodes gaps column gap gapBound
  let T : Setup H := {
    C := C
    Pw := polylog
    w := weight
    K := sidePower
    ε := join
    εmin := minimum
    S0 := start
    hC := const
    hP := poly
    hw := le_rfl
    hwt := weightLarge
    hK2 := sideLower
    hK4 := sideUpper
    hεmin := minimumPositive
    hεh := minimumSmall
    hε := joins
    hS0 := le_rfl
    regime := fun u past => serve H u past (angular u past) (nodes u past) (gaps u past) }
  let E := nativeContourError H.error (H.exceptional_error 8) gap
  have control : ErrorControl T E := {
    angular := fun u _ => by
      change H.error.value u ≤ H.error.value u + (H.exceptional_error 8).value u + gap.value u
      linarith only [(H.exceptional_error 8).nonnegative u, gap.nonnegative u]
    exceptional := fun u _ => by
      change (H.exceptional_error 8).value u ≤ H.error.value u + (H.exceptional_error 8).value u + gap.value u
      linarith only [H.error.nonnegative u, gap.nonnegative u]
    ratio := fun u later i j ord => (gapBound u later i j ord).trans
      (le_add_of_nonneg_left (add_nonneg (H.error.nonnegative u) ((H.exceptional_error 8).nonnegative u))) }
  have compatible : BandCompatible H T.S0 := preparedNative_bandCompatible H T.hS0
  have rateCut (j : Fin m) : 0 < P.rate j T.S0 := by
    have bound := initialContinuousAt_le_at_right_endpoint continuousAt_const
      (rate_continuous P j).continuousAt (fun _ late => T.rate_ge_50 late j)
    linarith
  have logCut (j : Fin m) : 0 < P.referenceLog j T.S0 := by
    have bound := initialContinuousAt_le_at_right_endpoint continuousAt_const
      (refLog_continuous P j).continuousAt (fun _ late => (T.reg late).f_ge j)
    linarith
  have rateClosed (j : Fin m) (u : ℝ) (late : T.S0 ≤ u) : 0 < P.rate j u := by
    rcases late.eq_or_lt with same | after
    · exact same ▸ rateCut j
    · exact (T.reg after).rate_pos' j
  choose good side upper shifted cGood cSide cUpper cShifted shape using fun sign j =>
    initialSetup_contours_at_cut T sign j (fun _ => 0) continuous_const (fun _ _ => by norm_num)
      (rateCut j) (logCut j) (fun t _ => column sign t)
  choose B starts collars agrees using fun sign j =>
    initialSetup_room_at_start T compatible sign (good sign) (side sign) (upper sign)
      (cGood sign) (cSide sign) (cUpper sign) (fun l u late => (shape sign l u late).1)
      (fun l u late => (shape sign l u late).2.1) (fun l u late => (shape sign l u late).2.2.1)
      rateClosed j
  let base := initialSetup_geometry_at_cut T compatible pStart dominating E control B starts agrees
  obtain ⟨G, startG, det, weightG, powerG, epsG, constantG, errorG, jetG, polyG, bufferG, _, sideWidth, lowest⟩ :=
    AngularGeometry.exists_chartCut base
  have startEq : G.commonStart = start := startG
  refine ⟨G, startEq, det, weightG, powerG, epsG, constantG.trans ?_, errorG, jetG, polyG, bufferG.trans ?_,
    fun sign j u late => sideWidth sign j u (startEq ▸ late), fun sign j zero u late => lowest sign j zero u (startEq ▸ late)⟩
  · change C + 4 + 100 = C + 104
    ring
  · change max 8 6 = 8
    rfl

#print axioms nativeContour_at_cut

end Hilbert16.CleanRoom
