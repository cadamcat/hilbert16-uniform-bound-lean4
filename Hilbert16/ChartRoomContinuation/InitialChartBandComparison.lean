import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialMatchedGoodHeight
import Hilbert16.ChartRoomContinuation.InitialOrdinarySelection
import Hilbert16.ChartRoomContinuation.InitialUpperHalfEntry
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
/-! # Incident bands at a matched chart sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

/-- In a later band, the matched good point protects the lower half of the
old entering collar and the background comparison protects the upper half.
The upper-edge hypothesis compares the sample height to the new upper
edge. The root lower edges supply the remaining comparison.
Source: `02-flags.tex:581–619,735–760`, `03-separation.tex:91–112`, `04-calculus.tex:795–812`. -/
theorem initialBand_incident_of_chart_comparison
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest (m + 1) n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {P : FreePath F} (G : AngularGeometry P) {M : ℕ} (ordinary : OrdinaryTest n b M)
    {N : ℕ} {width start : ℝ}
    (estimates : PathEstimates P (fun _ _ =>
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic) N width start)
    (determination : ∀ sign j, G.determination sign j =
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
    (widthLarge : 4 ≤ width) (z : ℂ) (pathLate : start < z.re) (newLate : G.commonStart < z.re)
    (angle : ∀ j, T.geometry.epsilon j = G.epsilon j)
    (matched : ∀ j, T.path.referenceLog j z.re = P.referenceLog j z.re ∧ T.path.rate j z.re = P.rate j z.re)
    (oldError : T.geometry.error.value z.re ≤ 1 / 2) (newError : G.error.value z.re ≤ 1 / 2)
    (pathError : estimates.error.value z.re ≤ 1 / 2) (freeLog : P.freeLog = T.path.freeLog)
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
    (collar : ∀ sign (j : Fin m), (T.geometry.room sign j.castSucc).collarWidth z.re ≤
      (G.room sign j.castSucc).collarWidth z.re)
    (rootLower : ∀ sign, (G.room sign 0).lower z.re ≤ (T.geometry.room sign 0).lower z.re)
    (upper : ∀ sign j, z ∈ (T.geometry.room sign j).domain →
      signedHeight sign z < (G.room sign j).upper z.re) :
    ∀ sign j, z ∈ (T.geometry.room sign j).domain → z ∈ (G.room sign j).domain := by
  intro sign j
  refine Fin.cases ?_ (fun j => ?_) j
  · intro old
    exact ⟨by rwa [G.common_start], (rootLower sign).trans_lt old.2.1, upper sign 0 old⟩
  · intro old
    have oldLate : T.geometry.commonStart < z.re := by simpa only [T.geometry.common_start] using old.1
    have prev : (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = j.castSucc := by
      apply Fin.ext
      simp
    have oldBoundary := T.geometry.entering_boundary sign j.succ (by simp) z.re oldLate
    have newBoundary := G.entering_boundary sign j.succ (by simp) z.re newLate
    rw [prev] at oldBoundary newBoundary
    refine ⟨by rwa [G.common_start], ?_, upper sign j.succ old⟩
    have aboveOld : (T.geometry.room sign j.castSucc).good z.re -
        (T.geometry.room sign j.castSucc).collarWidth z.re < signedHeight sign z := by
      have lower := old.2.1
      change (T.geometry.room sign j.succ).lower z.re < signedHeight sign z at lower
      simpa only [oldBoundary] using lower
    change (G.room sign j.succ).lower z.re < signedHeight sign z
    rw [newBoundary]
    by_cases close : signedHeight sign z ≤
        (T.geometry.room sign j.castSucc).good z.re - (T.geometry.room sign j.castSucc).collarWidth z.re / 2
    · have valueAtGood := auxiliary sign j.castSucc ⟨aboveOld.le, close⟩
      have exactHeight := initialBand_good_height_eq_of_matched_chart_point E T rooms G ordinary
        estimates determination widthLarge sign j.castSucc pathLate oldLate newLate (angle _) (matched _).2
        oldError newError (pathError.trans_lt (by norm_num)) freeLog valueAtGood
      linarith only [exactHeight, collar sign j, aboveOld]
    · exact initialBand_upper_half_above_new_entry T.geometry G estimates determination widthLarge sign
        j.castSucc z pathLate oldLate newLate (angle _) (matched _).2
        (fun l _ => (matched l).1.symm) oldError newError pathError freeLog
        (fun l _ => rateOne l) Knonneg Lnonneg constantBound anglePositive (angleBound _) order
        (ready _).1 (ready _).2 (fun i _ hi => weighted i hi) (background sign j.castSucc)
        (collar sign j) (lt_of_not_ge close)

#print axioms initialBand_incident_of_chart_comparison

end Hilbert16.FramePolynomial.ChartRoomAssembly
