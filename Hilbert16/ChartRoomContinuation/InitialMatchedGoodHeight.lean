import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.SampleLogarithms
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodUnique
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.GoodPhase
/-! # Exact good-contour matching at the auxiliary chart point -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.PackageProofs.RetainedContours

/-- Matching the ordinary value at the old auxiliary point keeps its good
height. Exact chart logarithms identify the phase there, and at matching
rates and angles the broad new angular interval has a unique such height.
Source: `02-flags.tex:338–364,581–619`, `04-calculus.tex:695–712,795–812`. -/
theorem initialBand_good_height_eq_of_matched_chart_point
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {P : FreePath F} (G : AngularGeometry P) {M : ℕ} (ordinary : OrdinaryTest n b M)
    {N : ℕ} {width start : ℝ}
    (estimates : PathEstimates P (fun _ _ =>
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic) N width start)
    (determination : ∀ sign j, G.determination sign j =
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
    (widthLarge : 4 ≤ width) (sign : Bool) (j : Fin m) {u : ℝ}
    (pathLate : start < u) (oldLate : T.geometry.commonStart < u) (newLate : G.commonStart < u)
    (angle : T.geometry.epsilon j = G.epsilon j) (rate : T.path.rate j u = P.rate j u)
    (oldError : T.geometry.error.value u ≤ 1 / 2) (newError : G.error.value u ≤ 1 / 2)
    (pathError : estimates.error.value u < 1) (freeLog : P.freeLog = T.path.freeLog)
    (value : ordinary.value (atHeight sign u ((T.geometry.room sign j).good u)) =
      T.ordinary.value (atHeight sign u ((T.geometry.room sign j).good u))) :
    (G.room sign j).good u = (T.geometry.room sign j).good u := by
  let D := chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic
  let a := (T.geometry.room sign j).good u
  let c := (G.room sign j).good u
  let z := atHeight sign u a
  have roomLate : (T.geometry.room sign j).start < u := by rwa [T.geometry.common_start]
  have inside : z ∈ (T.geometry.room sign j).domain :=
    Hilbert16.Separation.good_height_mem_band (T.geometry.room sign j) roomLate
  have logEq : D.logarithm j z = (T.geometry.determination sign j).logarithm j z :=
    chartDetermination_logarithm_eq_at_sample E T rooms inside P ordinary.value ordinary.domain
      ordinary.domain_open ordinary.holomorphic value (congrFun freeLog z) j
  have phaseAtOld : th D sign j u a = th (T.geometry.determination sign j) sign j u a := by
    change lateralSign sign * (D.logarithm j z).im =
      lateralSign sign * ((T.geometry.determination sign j).logarithm j z).im
    rw [logEq]
  obtain ⟨aPositive, aBound, oldPositive, oldUpper, oldCos⟩ :=
    good_contour_facts T.geometry (D := T.geometry.determination) (fun _ _ => rfl) sign j oldLate oldError
  obtain ⟨cPositive, cBound, newPositive, newUpper, newCos⟩ :=
    good_contour_facts G determination sign j newLate newError
  have matched : th (T.geometry.determination sign j) sign j u a = th D sign j u c := by
    apply Real.injOn_cos
    · exact ⟨oldPositive.le, oldUpper.le.trans (by linarith [Real.pi_pos])⟩
    · exact ⟨newPositive.le, newUpper.le.trans (by linarith [Real.pi_pos])⟩
    · change Real.cos (th (T.geometry.determination sign j) sign j u a) = Real.cos (th D sign j u c)
      rw [oldCos, newCos, angle, rate]
  have ratePositive := rate_pos estimates j pathLate
  have broad : Real.pi / P.rate j u < width / P.rate j u :=
    div_lt_div_of_pos_right (by linarith [Real.pi_lt_four]) ratePositive
  have radiusPositive : 0 < width / P.rate j u := div_pos (by linarith) ratePositive
  have oldInside : a ∈ Ioo (-(width / P.rate j u)) (width / P.rate j u) :=
    ⟨(neg_lt_zero.mpr radiusPositive).trans aPositive, (rate ▸ aBound).trans broad⟩
  have newInside : c ∈ Ioo (-(width / P.rate j u)) (width / P.rate j u) :=
    ⟨(neg_lt_zero.mpr radiusPositive).trans cPositive, cBound.trans broad⟩
  exact (th_strictMonoOn estimates sign (le_refl j) pathLate pathError).injOn newInside oldInside
    (phaseAtOld.trans matched).symm

#print axioms initialBand_good_height_eq_of_matched_chart_point

end Hilbert16.FramePolynomial.ChartRoomAssembly
