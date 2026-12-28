import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialChartBandComparison
import Hilbert16.ChartRoomContinuation.InitialMatchedUpperAllCases
import Hilbert16.ChartRoomContinuation.InitialOrdinarySelection
import Hilbert16.ChartRoomContinuation.InitialSideTargetUnique
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
/-! # Incident bands for the initial sixth-power chart geometry -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.PackageProofs.RetainedContours

/-- At a column with matched chart data, the entering-collar comparison and
the sixth-power upper-edge comparison retain all incident original bands.
Source `02-flags.tex:581–630,659–697,735–760`, `03-separation.tex:91–112`
and `04-calculus.tex:795–812`. -/
theorem initialMatchedChart_incident_sixth_power
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest (m + 1) n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {P : FreePath F} {M : ℕ} (ordinary : OrdinaryTest n b M) (G : AngularGeometry P)
    {N : ℕ} {width start : ℝ} {H : PathEstimates P (fun _ _ =>
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
      N width start} (S : Setup H)
    (determination : ∀ sign j, G.determination sign j =
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
    (weight : S.w = T.geometry.sideWeight) (power : S.K = 4) (z : ℂ) (late : S.S0 < z.re)
    (oldLate : T.geometry.commonStart < z.re) (newLate : G.commonStart < z.re)
    (angle : ∀ j, T.geometry.epsilon j = G.epsilon j)
    (value : ordinary.value z = T.ordinary.value z) (freeLog : P.freeLog = T.path.freeLog)
    (matched : ∀ j, T.path.referenceLog j z.re = P.referenceLog j z.re ∧ T.path.rate j z.re = P.rate j z.re)
    (oldError : T.geometry.error.value z.re ≤ 1 / 100) (newError : G.error.value z.re ≤ 1 / 2)
    (rateOne : ∀ j, 1 ≤ T.path.rate j z.re)
    {K L B θ η : ℝ} (Knonneg : 0 ≤ K) (Lnonneg : 0 ≤ L)
    (constantBound : T.geometry.constant ≤ B) (anglePositive : 0 < θ) (angleBound : ∀ j, θ ≤ T.geometry.epsilon j)
    {q : ℕ} (order : 3 ≤ q)
    (ready : ∀ j, (2 * B * (2 * (1 + Real.exp 1 * K) ^ (m + 1) * L) * 6 ^ q) / θ ≤ T.path.rate j z.re ∧
      6 / T.path.rate j z.re ≤ η)
    (weighted : ∀ i, i ∉ range F.freeNode →
      ∑ l, |F.coefficient i l| * (Real.exp (T.path.referenceLog l z.re) * T.path.rate l z.re) ≤ K * T.path.rate i z.re)
    (background : ∀ sign j (w : ℂ) (ρ : ℝ), w.re = z.re → w ∈ (T.geometry.room sign j).domain →
      (4 / 3 : ℝ) * |z.im| ≤ ρ → |w.im| ≤ ρ → ρ ≤ η →
      ∀ i, ‖E.background (ordinary.value w) i - (T.geometry.determination sign j).background w i‖ ≤ L * ρ ^ q)
    (auxiliary : ∀ sign j, InLowerGoodHalf T z sign j →
      let w := atHeight sign z.re ((T.geometry.room sign j).good z.re)
      ordinary.value w = T.ordinary.value w)
    (collarFormula : ∀ sign j, (G.room sign j).collarWidth z.re = G.epsilon j / (4 * (P.rate j z.re) ^ 2))
    (rootFormula : ∀ sign, (G.room sign 0).lower z.re = -(1 / P.rate 0 z.re))
    {cap : ℝ} (largeCap : 32 ≤ cap) (capBound : G.constant ≤ cap) (compatible : G.constant ≤ T.geometry.constant)
    (refLarge : ∀ j, 11 ≤ T.path.referenceLog j z.re)
    (referenceOrder : ∀ j i, j ≤ i → T.path.referenceLog i z.re ≤ T.path.referenceLog j z.re)
    (separation : ∀ j, cap * (4 * (3 + T.geometry.sideWeight * ((m + 1 : ℕ) : ℝ))) ≤ 1 + P.referenceLog j z.re)
    (expBound : ∀ j, cap * (1 + P.referenceLog j z.re) ^ 6 ≤ Real.exp (P.referenceLog j z.re))
    (scaleRatio : ∀ j i, j < i → Real.exp (T.path.referenceLog i z.re) ≤
      (1 / (16 * T.geometry.sideWeight * ((m + 1 : ℕ) : ℝ))) * Real.exp (T.path.referenceLog j z.re))
    (sideCompare : ∀ sign j, S.side sign j z.re ≤ (G.room sign j).side z.re)
    (upperFormula : ∀ sign j, (G.room sign j).upper z.re =
      (G.room sign j).side z.re + 2 * (2 / (G.constant * P.rate j z.re * (1 + P.referenceLog j z.re) ^ 6)))
    (aligned : ∀ sign j, NearOriginalSide T z sign j →
      (T.geometry.room sign j).side z.re ≤ (G.room sign j).side z.re) :
    ∀ sign j, z ∈ (T.geometry.room sign j).domain → z ∈ (G.room sign j).domain := by
  have collar (sign : Bool) (j : Fin m) :
      (T.geometry.room sign j.castSucc).collarWidth z.re ≤ (G.room sign j.castSucc).collarWidth z.re := by
    have oldBandLate : (T.geometry.room sign j.castSucc).start < z.re := by
      rwa [T.geometry.common_start]
    rw [collarFormula, ← angle, ← (matched j.castSucc).2]
    exact T.geometry.collar_width_quarter sign j.castSucc z.re oldBandLate
  have rootLower (sign : Bool) : (G.room sign 0).lower z.re ≤ (T.geometry.room sign 0).lower z.re := by
    rw [rootFormula, ← (matched 0).2]
    exact rooms.2.2.2 sign 0 (by simp) z.re (by rwa [T.geometry.common_start])
  have upper := initialMatchedChart_below_sixth_power_upper E T rooms ordinary G S
    (fun _ _ => rfl) weight power z late value (congrFun freeLog z) matched oldError
    largeCap capBound compatible refLarge referenceOrder separation expBound scaleRatio
    sideCompare upperFormula aligned
  exact initialBand_incident_of_chart_comparison E T rooms G ordinary H determination S.hw z
    (S.start_lt late) newLate angle matched (oldError.trans (by norm_num)) newError
    ((S.err_le late).trans (by norm_num)) freeLog rateOne Knonneg Lnonneg constantBound anglePositive angleBound
    order ready weighted background auxiliary collar rootLower upper

#print axioms initialMatchedChart_incident_sixth_power

end Hilbert16.FramePolynomial.ChartRoomAssembly
