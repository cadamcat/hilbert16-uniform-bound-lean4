import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.NormalizationDomainJet
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.NormalizationLogBound
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus
import Hilbert16.OneRateLayers.Pending.SourceLoss.Common
/-! # Eventual logarithmic losses of regular cutoff sources -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- Requested normalizing jets have logarithmic size negligible relative to the leading cost.
Use the fixed finite exponents and derivative orders, the later-scale bounds, and the
leading comparison at a smaller positive fraction of δ.
Source: `07-regular.tex:519–524`; `04-calculus.tex:455–489`. -/
theorem layer_normalization_loss_eventually (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun K H =>
      ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        layerLabelPrefix X C A word sign j α → j.val ≤ layerInverseIndex A →
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ∀ (r : NormalizationRequest m),
            r ∈ (layerRequestPlan X C hC A word R').working.normalizations → r.band = j →
            ∀ word'' ∈ (layerRequestPlan X C hC A word R').working.derivatives,
              logPlusNorm ((chartNormalization (E' i) sign r).jet word'' z) ≤
                δ * ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖ + K := by
  classical
  let W := (layerRequestPlan X C hC A word R').working
  let L := {r : NormalizationRequest m // r ∈ W.normalizations}
  let Nw := W.derivatives.sup List.length
  choose Kn hKn hbound using fun r : L => layerNormalization_logJetBound A r.val Nw
  let Kall : ℝ := ∑ r : L, Kn r
  have hKall : 0 ≤ Kall := Finset.sum_nonneg fun r _ => hKn r
  have hKle : ∀ r : L, Kn r ≤ Kall := fun r =>
    Finset.single_le_sum (fun q _ => hKn q) (Finset.mem_univ r)
  have hδ' : 0 < δ / (Kall + 1) := div_pos hδ (by linarith)
  obtain ⟨K₁, H₀, hH₀, hscale⟩ := layer_retained_scale_loss_eventually X C hC A word R' T hrooms
    (δ / (Kall + 1)) hδ'
  refine ⟨max K₁ (2 * Kall), H₀, hH₀, ?_⟩
  intro K' H hK' hH i sign j α _ hprefix hσ z hz hready r hr hrj word'' hword''
  have hK₁ : K₁ ≤ K' := (le_max_left _ _).trans hK'
  have h2Kall : 2 * Kall ≤ K' := (le_max_right _ _).trans hK'
  let Zlead := ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖
  have hZlead : 0 ≤ Zlead := norm_nonneg _
  let s : ℝ := (δ / (Kall + 1)) * Zlead + 1
  have hs : 0 ≤ s := by positivity
  have hzr : z ∈ ((T.test i).geometry.room sign r.band).domain := by
    rwa [hrj]
  have hball : complexOrdinaryPart ((T.test i).input z) ∈
      Metric.ball (complexify b) (layerChartRadius A) :=
    input_ordinary_mem_chartBall X C hC A word R' (T.test i) sign r.band hzr
  have hinput := flagScales_input_eq_scale (layerChartExtension A) (T.test i) hz
    ((hrooms i).1 sign j z hz)
  have hsc : ∀ l, r.band ≤ l →
      |(flagScales (layerChartExtension A) ((T.test i).input z) l).re| +
        logPlusNorm (flagScales (layerChartExtension A) ((T.test i).input z) l) ≤ s := by
    intro l hl
    rw [hinput l]
    have hjl : j ≤ l := by rwa [← hrj]
    exact hscale K' H hK₁ hH i sign j z hprefix.2.2 hσ hz hready l hjl
  let rr : L := ⟨r, hr⟩
  rw [chartNormalization_formula_jet_eq (layerJet X C hC A word) (layerMap_nodes_pos A)
    (E' i) sign r (chartNormalization (E' i) sign r) word'' hzr]
  have hjet := (hbound rr s hs ((T.test i).input z) hball hsc word'' (Finset.le_sup hword'')).trans
    (add_le_add (mul_le_mul_of_nonneg_right (hKle rr) hs) (hKle rr))
  have hKall_le : Kall * (δ / (Kall + 1)) ≤ δ := by
    rw [mul_div_left_comm]
    exact mul_le_of_le_one_right hδ.le ((div_le_one (by linarith)).mpr (by linarith))
  have hmul : Kall * (δ / (Kall + 1)) * Zlead ≤ δ * Zlead :=
    mul_le_mul_of_nonneg_right hKall_le hZlead
  calc logPlusNorm (complexIndependentJet word''
        (fun x => Complex.exp (∑ l, (r.exponent l : ℂ) *
          flagScales (layerChartExtension A) x l)) ((T.test i).input z))
      ≤ Kall * s + Kall := hjet
    _ = Kall * (δ / (Kall + 1)) * Zlead + 2 * Kall := by dsimp only [s]; ring
    _ ≤ δ * Zlead + K' := add_le_add hmul h2Kall

end Hilbert16.OneRateLayers
