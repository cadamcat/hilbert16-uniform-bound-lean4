import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.InnerBox
import Hilbert16.MixedLayers.Weighted.Pending.Sources.AllRoomScales
import Hilbert16.MixedLayers.Weighted.Pending.Sources.CurrentCost
import Hilbert16.MixedLayers.Weighted.Pending.Sources.NormalizationJet
import Hilbert16.MixedLayers.Weighted.Pending.Sources.Supported
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.NormalizationDomainJet
import Hilbert16.OneRateLayers.PlanRoom
/-! # Normalization losses paid by a fixed cutoff cost -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart.SourceFactory

theorem normalization_loss_at_cost (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R).working ι)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (E : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (r : Fin m) (hr : r ∉ Set.range F.freeNode) (ε : ℝ) (hε : 0 < ε) :
    EventuallyInThreshold T fun K H => ∀ i sign (j : Fin m) z,
      r < j → (∀ l, l < j → F.coefficient r l = 0) →
      z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
      ∀ cos : Option (Fin m), (∀ l, cos = some l → j ≤ l) →
      ∀ q (hq : q ∈ (X.plan array R).working.normalizations), q.band = j →
      ∀ wd ∈ (X.plan array R).working.derivatives,
        logPlusNorm ((chartNormalization (E i) sign q).jet wd z) ≤
          ε * mechanismCost X.extension r cos ((T.test i).input z) + K := by
  classical
  let W := (X.plan array R).working
  let Q := {q : NormalizationRequest m // q ∈ W.normalizations}
  let N := W.derivatives.sup List.length
  choose Kn hKn hbound using fun q : Q => normalization_logJetBound X q.val N
  let A : ℝ := ∑ q : Q, Kn q
  have hA : 0 ≤ A := Finset.sum_nonneg fun q _ => hKn q
  have hKnA : ∀ q : Q, Kn q ≤ A := fun q =>
    Finset.single_le_sum (fun q' _ => hKn q') (Finset.mem_univ q)
  let η : ℝ := ε / (A + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hcoef : A * η ≤ ε := by
    have h : (A + 1) * η = ε := by dsimp [η]; field_simp
    nlinarith [hη.le]
  obtain ⟨Ks, Hs, hHs, hscale⟩ := all_room_scale_loss X.extension T hrooms r hr η hη
  let L : ℝ := max 0 Ks
  have hL0 : 0 ≤ L := le_max_left _ _
  have hL : Ks ≤ L := le_max_right _ _
  refine ⟨A * L + A, Hs, hHs, ?_⟩
  intro K H hK hH i sign j z hrj hbefore hz hready cos hc q hq hqj wd hwd
  let cost := mechanismCost X.extension r cos ((T.test i).input z)
  have hcost : 0 ≤ cost :=
    (mechanismCost_positive X.extension (T.test i) (hrooms i) hz r cos hc).le
  let s : ℝ := η * cost + L
  have hs : 0 ≤ s := add_nonneg (mul_nonneg hη.le hcost) hL0
  have hinput := flagScales_input_eq_scale X.extension (T.test i) hz ((hrooms i).1 sign j z hz)
  have hsc : ∀ l, q.band ≤ l →
      |(flagScales X.extension ((T.test i).input z) l).re| +
        logPlusNorm (flagScales X.extension ((T.test i).input z) l) ≤ s := by
    intro l hl
    rw [hinput l]
    exact hscale L H hL hH i sign j z hrj hbefore hz hready cos hc sign j l
      (by rwa [hqj] at hl) hz
  have hball : complexOrdinaryPart ((T.test i).input z) ∈
      Metric.ball (fun l => (b l : ℂ)) X.radius := by
    let P := raisePlanJetOrder
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R).toPlannedPacketRequest 2
    have hrange := (T.test i).room_ordinary_range hz
    have hfit : (T.test i).ordinary.value z ∈ X.planRoom array P.working :=
      fitPlanRoom_inside P _ (X.isOpen_planRoom array P.working)
        (X.germ_mem_planRoom array P.working) hrange.2
    have heq : complexOrdinaryPart ((T.test i).input z) = (T.test i).ordinary.value z := by
      funext l
      simp [complexOrdinaryPart, PacketTest.input]
    rw [heq]
    exact (X.boxRoom_sub hfit.1).2
  let qq : Q := ⟨q, hq⟩
  have hzq : z ∈ ((T.test i).geometry.room sign q.band).domain := by rwa [hqj]
  rw [chartNormalization_formula_jet_eq (X.jet array) X.nodes_pos (E i) sign q
    (chartNormalization (E i) sign q) wd hzq]
  have hb := hbound qq s hs ((T.test i).input z) hball hsc wd (Finset.le_sup hwd)
  have hb' := hb.trans (add_le_add (mul_le_mul_of_nonneg_right (hKnA qq) hs) (hKnA qq))
  have hpay : (A * η) * cost ≤ ε * cost := mul_le_mul_of_nonneg_right hcoef hcost
  calc _ ≤ A * s + A := hb'
    _ = (A * η) * cost + (A * L + A) := by dsimp [s]; ring
    _ ≤ ε * cost + K := add_le_add hpay hK

end MixedWeightedChart.SourceFactory

end Hilbert16.MixedLayers
