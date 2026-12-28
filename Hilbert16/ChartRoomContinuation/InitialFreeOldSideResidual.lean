import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialCommonSideDisplacement
import Hilbert16.ChartRoomContinuation.InitialLaterDependentScale
import Hilbert16.ChartRoomContinuation.InitialOldRoomHeight
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerSourceCosines
/-! # Comparison at the original side of a free node -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation
  Hilbert16.PackageProofs.RetainedContours

/-- At the original side of a free node, the replacement has the same
own logarithm and the same later free logarithms. The residual of the
replacement barrier comes from the original side error and the later
dependent scales. Source: `02-flags.tex:409–424,602–634`. -/
theorem initialFree_oldSide_residual
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {P : FreePath F} {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (S : Setup H)
    (weight : S.w = T.geometry.sideWeight) (power : S.K = T.geometry.sidePower)
    (freeLog : P.freeLog = T.path.freeLog)
    (sign : Bool) (j : Fin m) (free : j ∈ Set.range F.freeNode) {u : ℝ}
    (late : S.S0 < u) (oldLate : (T.geometry.room sign j).start < u)
    (rate : P.rate j u = T.path.rate j u) (error : T.geometry.error.value u ≤ 1 / 100)
    (later : ∀ l, j < l → l ∉ Set.range F.freeNode →
      T.path.referenceLog l u ≤ P.referenceLog j u / 2 ∧
        P.referenceLog l u ≤ P.referenceLog j u / 2) :
    let height := (T.geometry.room sign j).side u
    let v := atHeight sign u height
    v ∈ (T.geometry.room sign j).domain ∧
      0 ≤ height ∧ |height| ≤ 2 / P.rate j u ∧ th (D sign j) sign j u height ≤ Real.pi / 2 ∧
      (T.geometry.determination sign j).logarithm j v = (D sign j).logarithm j v ∧
      |((D sign j).barrier j S.w S.K v).re| ≤
        T.geometry.error.value u + 2 * S.w * (m : ℝ) * Real.exp (P.referenceLog j u / 2 + 1) := by
  let G := T.geometry
  let B := G.room sign j
  let t := B.side u
  let v := atHeight sign u t
  have vReal : v.re = u := Separation.atHeight_re _ _ _
  have sideWidth := B.side_positive u oldLate
  have collarWidth := B.collar_positive u oldLate
  obtain ⟨low, middle, high⟩ := B.ordered u oldLate
  have good := (B.collar_small u oldLate).1
  have positive : 0 ≤ t := by dsimp only [t]; linarith only [middle, good, collarWidth, sideWidth]
  have inside : v ∈ B.domain := (atHeight_mem_band_iff B u t).mpr
    ⟨oldLate, by dsimp only [t]; linarith only [low, middle, sideWidth, collarWidth],
      by dsimp only [t]; linarith only [high, sideWidth]⟩
  have smallError : G.error.value v.re ≤ 1 / 100 := by rwa [vReal]
  have height : |t| ≤ 2 / P.rate j u := by
    have oldHeight := initialOldRoom_height_le_two_div_rate E T rooms inside smallError
    have vHeight : |v.im| = |t| := Hilbert16.PackageProofs.RetainedContours.abs_atHeight_im _ _ _
    simpa only [vHeight, vReal, rate] using oldHeight
  have range := in_range (S.reg late) S.hw height
  have angularDomain : v ∈ angularRange P j width start :=
    (mem_angularRange_atHeight sign).2 ⟨S.start_lt late, range⟩
  have oldDomain := G.domain_inside sign j inside
  have newDomain := H.determination_domain sign j angularDomain
  have sameLog : (G.determination sign j).logarithm j v = (D sign j).logarithm j v := by
    obtain ⟨l, rfl⟩ := free
    rw [(G.determination sign (F.freeNode l)).free_identity v oldDomain,
      (D sign (F.freeNode l)).free_identity v newDomain, freeLog]
  have phase : th (D sign j) sign j u t ≤ Real.pi / 2 := by
    change lateralSign sign * ((D sign j).logarithm j v).im ≤ _
    rw [← sameLog]
    exact (Separation.signedPhase_lt_pi_div_two G (u := u) (v := t)
      inside le_rfl (error.trans_lt (by norm_num))).le
  have depScale (l : Fin m) (order : j < l) (dependent : l ∉ Set.range F.freeNode) :
      ‖(G.determination sign j).scale l v‖ ≤ Real.exp (P.referenceLog j u / 2 + 1) ∧
        ‖(D sign j).scale l v‖ ≤ Real.exp (P.referenceLog j u / 2 + 1) := by
    have old := G.angular_real sign j l v order.le inside
    have new := H.angular_real sign j l v order.le angularDomain
    rw [vReal] at old new
    obtain ⟨hOld, hNew⟩ := later l order dependent
    have oldRe : ((G.determination sign j).logarithm l v).re ≤ P.referenceLog j u / 2 + 1 :=
      by linarith only [(abs_le.mp old).2, hOld, error]
    have newRe : ((D sign j).logarithm l v).re ≤ P.referenceLog j u / 2 + 1 :=
      by linarith only [(abs_le.mp new).2, hNew, S.err_le late]
    simp only [BandDetermination.scale, Complex.norm_exp]
    exact ⟨Real.exp_le_exp.mpr oldRe, Real.exp_le_exp.mpr newRe⟩
  have barrierDiff := initialFree_barrier_difference_le (G.determination sign j) (D sign j)
    oldDomain newDomain (congrFun freeLog v).symm free (w := G.sideWeight) (K := G.sidePower)
    (by rw [← weight]; linarith only [S.hwt])
    (Real.exp_pos _).le depScale
  rw [← weight, ← power] at barrierDiff
  have oldEquation := G.side_equation sign j u oldLate
  change (G.sideDefining sign j v).re = 0 at oldEquation
  have oldResidual := (Complex.abs_re_le_norm _).trans (G.side_approximation sign j v inside)
  change |((G.sideDefining sign j v) -
    (G.determination sign j).barrier j G.sideWeight G.sidePower v).re| ≤ _ at oldResidual
  rw [Complex.sub_re, oldEquation, zero_sub, abs_neg, vReal] at oldResidual
  rw [← weight, ← power] at oldResidual
  refine ⟨inside, positive, height, phase, sameLog, ?_⟩
  let x := ((D sign j).barrier j S.w S.K v).re
  let y := ((G.determination sign j).barrier j S.w S.K v).re
  change |x| ≤ _
  change |y - x| ≤ _ at barrierDiff
  have absEq : |x - y| = |y - x| := abs_sub_comm _ _
  calc
    _ = |y + (x - y)| := by congr 1; ring
    _ ≤ |y| + |x - y| := abs_add_le _ _
    _ ≤ _ := add_le_add oldResidual (by rwa [absEq])

#print axioms initialFree_oldSide_residual

end Hilbert16.FramePolynomial.ChartRoomAssembly
