import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialMatchedShiftedSideAlignment
import Hilbert16.ChartRoomContinuation.InitialOldRoomHeight
import Hilbert16.ChartRoomContinuation.InitialShiftedSideComparison
import Hilbert16.ChartRoomContinuation.SampleLogarithms
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerSourceCosines
/-! # The matched original side for retained barrier parameters -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.PackageProofs.RetainedContours
open Hilbert16.Separation (atHeight_mem_band_iff signedPhase_lt_pi_div_two)

/-- At a matched chart point, the barrier with the same side parameters
agrees exactly. Source: `02-flags.tex:602–619`, `04-calculus.tex:795–812`. -/
theorem initialMatchedChart_barrier_eq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {sign : Bool} {j : Fin m} {z : ℂ} (inside : z ∈ (T.geometry.room sign j).domain)
    {P : FreePath F} {M : ℕ} (ordinary : OrdinaryTest n b M)
    (value : ordinary.value z = T.ordinary.value z) (freeLog : P.freeLog z = T.path.freeLog z) :
    let G := T.geometry
    let D := chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic
    D.barrier j G.sideWeight G.sidePower z =
      (G.determination sign j).barrier j G.sideWeight G.sidePower z := by
  let G := T.geometry
  let D := chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic
  have same (i : Fin m) : D.logarithm i z = (G.determination sign j).logarithm i z :=
    chartDetermination_logarithm_eq_at_sample E T rooms inside P ordinary.value ordinary.domain
      ordinary.domain_open ordinary.holomorphic value freeLog i
  change D.barrier j G.sideWeight G.sidePower z =
    (G.determination sign j).barrier j G.sideWeight G.sidePower z
  simp only [BandDetermination.barrier, BandDetermination.scale, same]

/-- Matching at the original side point makes the corrected side no
lower, when both barriers use the same parameters.
Source: `02-flags.tex:602–630`, `04-calculus.tex:795–812`. -/
theorem initialMatchedChart_oldSide_le_shifted_side_same_power
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {P : FreePath F} {M : ℕ} (ordinary : OrdinaryTest n b M)
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (S : Setup H)
    (sign : Bool) (j : Fin m) {u r shift : ℝ}
    (oldLate : (T.geometry.room sign j).start < u) (late : S.S0 < u)
    (det : D sign j =
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
    (weight : S.w = T.geometry.sideWeight) (power : S.K = T.geometry.sidePower)
    (rate : P.rate j u = T.path.rate j u) (freeLog : P.freeLog = T.path.freeLog)
    (error : T.geometry.error.value u ≤ 1 / 100)
    (value : let v := atHeight sign u ((T.geometry.room sign j).side u)
      ordinary.value v = T.ordinary.value v)
    (shiftPays : T.geometry.error.value u ≤ shift) (lower : S.lroot sign j 1 u ≤ r)
    (root : ((D sign j).barrier j S.w S.K (atHeight sign u r)).re + shift = 0) :
    (T.geometry.room sign j).side u ≤ r := by
  let G := T.geometry
  let B := G.room sign j
  let s := B.side u
  let v := atHeight sign u s
  have vReal : v.re = u := atHeight_re _ _ _
  obtain ⟨oldLower, oldMiddle, oldUpper⟩ := B.ordered u oldLate
  have collar := B.collar_positive u oldLate
  have sideWidth := B.side_positive u oldLate
  have inside : v ∈ B.domain := (atHeight_mem_band_iff B u s).mpr
    ⟨oldLate, by dsimp only [s]; linarith only [oldLower, oldMiddle, collar, sideWidth],
      by dsimp only [s]; linarith only [oldUpper, sideWidth]⟩
  have smallError : G.error.value v.re ≤ 1 / 100 := by rwa [vReal]
  have barrier : (D sign j).barrier j S.w S.K v =
      (G.determination sign j).barrier j G.sideWeight G.sidePower v := by
    rw [det, weight, power]
    exact initialMatchedChart_barrier_eq E T rooms inside ordinary value (congrFun freeLog v)
  have oldEquation := G.side_equation sign j u oldLate
  have approximate := (Complex.abs_re_le_norm _).trans (G.side_approximation sign j v inside)
  rw [Complex.sub_re, oldEquation, zero_sub, abs_neg, vReal, ← barrier] at approximate
  have nonnegative : 0 ≤ ((D sign j).barrier j S.w S.K v).re + shift := by
    linarith only [(abs_le.mp approximate).1, shiftPays]
  have height : |s| ≤ 2 / P.rate j u := by
    have oldHeight := initialOldRoom_height_le_two_div_rate E T rooms inside smallError
    simpa only [vReal, v, abs_atHeight_im, rate] using oldHeight
  have sameLog := chartDetermination_logarithm_eq_at_sample E T rooms inside P ordinary.value
    ordinary.domain ordinary.domain_open ordinary.holomorphic value (congrFun freeLog v) j
  have phase : th (D sign j) sign j u s ≤ Real.pi / 2 := by
    change lateralSign sign * ((D sign j).logarithm j v).im ≤ Real.pi / 2
    rw [det, sameLog]
    exact (signedPhase_lt_pi_div_two G (u := u) (v := s) inside (le_refl j)
      (error.trans_lt (by norm_num : (1 / 100 : ℝ) < 1))).le
  change s ≤ r
  by_contra! order
  have anti := initialSetup_barrier_strictAntiOn_above_level_one S sign j late height phase
  have h := anti ⟨lower, order.le⟩ ⟨lower.trans order.le, le_rfl⟩ order
  change ((D sign j).barrier j S.w S.K v).re <
    ((D sign j).barrier j S.w S.K (atHeight sign u r)).re at h
  linarith only [h, nonnegative, root]

#print axioms initialMatchedChart_barrier_eq
#print axioms initialMatchedChart_oldSide_le_shifted_side_same_power

end Hilbert16.FramePolynomial.ChartRoomAssembly
