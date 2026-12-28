import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialGoodCollarPhase
import Hilbert16.ChartRoomContinuation.SampleLogarithms
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerBarrierAngle
import Hilbert16.Separation.InnerSourceCosines
/-! # Separation of a good collar from the earlier rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation

/-- At a column where the speed gap is large, a point in a later room at
or above the lower edge of its good collar cannot belong to an earlier room.
The phase gap would exceed the later phase's distance from vertical.
Source `02-flags.tex:581–619,735–760` and `04-calculus.tex:795–812`. -/
theorem initialGoodCollar_excludes_earlier_band
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {sign : Bool} {i j : Fin m} (order : i < j) {z : ℂ}
    (late : T.geometry.commonStart < z.re)
    (error : T.geometry.error.value z.re ≤ 1 / 100)
    (rate : 4 ≤ T.path.rate j z.re) (half : T.geometry.epsilon j ≤ 1 / 2)
    (gap : 10 ≤ T.path.rate i z.re - T.path.rate j z.re)
    (insideJ : z ∈ (T.geometry.room sign j).domain)
    (lower : (T.geometry.room sign j).good z.re - (T.geometry.room sign j).collarWidth z.re ≤
      signedHeight sign z) :
    z ∉ (T.geometry.room sign i).domain := by
  intro earlier
  let G := T.geometry
  let u := z.re
  let v := signedHeight sign z
  let L := T.path.rate j u
  let Δ := T.path.rate i u - L
  have rate' : 4 ≤ L := rate
  have gap' : 10 ≤ Δ := gap
  have error' : G.error.value u ≤ 1 / 100 := error
  have jLate : (G.room sign j).start < u := by rwa [G.common_start]
  let B := G.room sign j
  let w := min v (B.good u)
  have lowerW : B.good u - B.collarWidth u ≤ w :=
    le_min lower (sub_le_self _ (B.collar_positive u jLate).le)
  have wBelow : w ≤ v := min_le_left _ _
  obtain ⟨heightW, deficitW⟩ :=
    initialGoodCollar_height_phase G sign j jLate error rate half lowerW (min_le_right _ _)
  have height := heightW.trans_le wBelow
  have monotone := (signedPhase_strictMonoOn G jLate (l := j) le_rfl
    (error.trans_lt (by norm_num))).monotoneOn
  have tooHigh : v < B.upper u := insideJ.2.2
  have wIn : w ∈ Set.Ioo (B.lower u) (B.upper u) :=
    ⟨((B.ordered u jLate).1.trans_le lowerW), wBelow.trans_lt tooHigh⟩
  have vIn : v ∈ Set.Ioo (B.lower u) (B.upper u) := insideJ.2
  have deficit : Real.pi / 2 - signedPhase G sign j j u v ≤ 2 / L :=
    (sub_le_sub_left (monotone wIn vIn wBelow) _).trans deficitW
  have pos : 0 < L := by linarith only [rate']
  have vpos : 0 < v := (div_pos (by norm_num) (mul_pos (by norm_num) pos)).trans height
  have iSlice : atHeight sign u v ∈ (G.room sign i).domain := by
    simpa only [u, v, atHeight_signedHeight] using earlier
  have phaseI := signedPhase_lt_pi_div_two G iSlice le_rfl (error.trans_lt (by norm_num))
  have ijLog := chartDetermination_logarithm_eq_at_sample E T rooms earlier T.path
    T.ordinary.value T.ordinary.domain T.ordinary.domain_open T.ordinary.holomorphic rfl rfl j
  have jjLog := chartDetermination_logarithm_eq_at_sample E T rooms insideJ T.path
    T.ordinary.value T.ordinary.domain T.ordinary.domain_open T.ordinary.holomorphic rfl rfl j
  have samePhase : signedPhase G sign i j u v = signedPhase G sign j j u v := by
    simp only [signedPhase, u, v, atHeight_signedHeight]
    rw [← ijLog, ← jjLog]
  have Δpos : 0 ≤ Δ := le_trans (by norm_num) gap'
  have sourceGap : (1 - G.error.value u) * v * Δ ≤
      signedPhase G sign i i u v - signedPhase G sign i j u v :=
    signedPhase_gap_ge G iSlice order vpos.le
  have errorPay := mul_le_mul_of_nonneg_right error' (mul_nonneg vpos.le Δpos)
  have phaseGap : (99 / 100) * v * Δ ≤
      signedPhase G sign i i u v - signedPhase G sign i j u v := by
    nlinarith only [sourceGap, errorPay]
  rw [samePhase] at phaseGap
  have gapTimes := mul_le_mul_of_nonneg_left gap' vpos.le
  have phaseLower : (99 / 10) * v ≤
      signedPhase G sign i i u v - signedPhase G sign j j u v := by
    nlinarith only [phaseGap, gapTimes]
  have h : 3 < v * (4 * L) := (div_lt_iff₀ (mul_pos (by norm_num) pos)).mp height
  have short : (Real.pi / 2 - signedPhase G sign j j u v) * L ≤ 2 :=
    (le_div_iff₀ pos).mp deficit
  have long := mul_le_mul_of_nonneg_right phaseLower pos.le
  have iTop := mul_lt_mul_of_pos_right phaseI pos
  nlinarith only [h, short, long, iTop]

#print axioms initialGoodCollar_excludes_earlier_band

end Hilbert16.FramePolynomial.ChartRoomAssembly
