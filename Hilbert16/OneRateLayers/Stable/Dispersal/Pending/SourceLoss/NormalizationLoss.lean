import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.NormalizationDomainJet
import Hilbert16.OneRateLayers.Pending.SourceLoss.NormalizationLoss
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixLeadModulus
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.SourceLoss.Common
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate.NormalizationLogBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # Eventual logarithmic losses of stable cutoff sources -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- Requested normalizing jets have logarithmic size negligible relative to the leading cost.
Use the fixed finite exponents and derivative orders, the later-scale bounds, and the
leading comparison at a smaller positive fraction of δ.
Source: `07-regular.tex:519–524`; `04-calculus.tex:455–489`. -/
theorem stable_normalization_loss_eventually (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun K H =>
      ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
        (stableRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        stableLabelPrefix X C A word sign j α → j.val ≤ stableInverseIndex A →
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ∀ (r : NormalizationRequest m),
            r ∈ (stableRequestPlan X C hC A word R').working.normalizations → r.band = j →
            ∀ word'' ∈ (stableRequestPlan X C hC A word R').working.derivatives,
              logPlusNorm ((chartNormalization (E' i) sign r).jet word'' z) ≤
                δ * ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖ + K := by
  classical
  let W := (stableRequestPlan X C hC A word R').working
  let L := {r : NormalizationRequest m // r ∈ W.normalizations}
  let Nw := W.derivatives.sup List.length
  choose Kn hKn hbound using fun r : L => stableNormalization_logJetBound A r.val Nw
  let Kall : ℝ := ∑ r : L, Kn r
  have hKall : 0 ≤ Kall := Finset.sum_nonneg fun r _ => hKn r
  have hKle : ∀ r : L, Kn r ≤ Kall := fun r =>
    Finset.single_le_sum (fun q _ => hKn q) (Finset.mem_univ r)
  have hδ' : 0 < δ / (Kall + 1) := div_pos hδ (by linarith)
  obtain ⟨K₁, H₀, hH₀, hscale⟩ := stable_retained_scale_loss_eventually X C hC A word R' T hrooms
    (δ / (Kall + 1)) hδ'
  refine ⟨max K₁ (2 * Kall), H₀, hH₀, ?_⟩
  intro K' H hK' hH i sign j α _ hprefix hσ z hz hready r hr hrj word'' hword''
  have hK₁ : K₁ ≤ K' := (le_max_left _ _).trans hK'
  have h2Kall : 2 * Kall ≤ K' := (le_max_right _ _).trans hK'
  let Zlead := ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖
  have hZlead : 0 ≤ Zlead := norm_nonneg _
  let s : ℝ := (δ / (Kall + 1)) * Zlead + 1
  have hs : 0 ≤ s := by positivity
  have hzr : z ∈ ((T.test i).geometry.room sign r.band).domain := by
    rwa [hrj]
  have hball : complexOrdinaryPart ((T.test i).input z) ∈
      Metric.ball (complexify b) (stableChartRadius A) :=
    input_ordinary_mem_chartBall_stable X C hC A word R' (T.test i) sign r.band hzr
  have hinput := flagScales_input_eq_scale (stableChartExtension A) (T.test i) hz
    ((hrooms i).1 sign j z hz)
  have hsc : ∀ l, r.band ≤ l →
      |(flagScales (stableChartExtension A) ((T.test i).input z) l).re| +
        logPlusNorm (flagScales (stableChartExtension A) ((T.test i).input z) l) ≤ s := by
    intro l hl
    rw [hinput l]
    have hjl : j ≤ l := by rwa [← hrj]
    exact hscale K' H hK₁ hH i sign j z hprefix.2.2 hσ hz hready l hjl
  let rr : L := ⟨r, hr⟩
  rw [chartNormalization_formula_jet_eq (stableJet X C hC A word) (stableMap_nodes_pos A)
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
          flagScales (stableChartExtension A) x l)) ((T.test i).input z))
      ≤ Kall * s + Kall := hjet
    _ = Kall * (δ / (Kall + 1)) * Zlead + 2 * Kall := by dsimp only [s]; ring
    _ ≤ δ * Zlead + K' := add_le_add hmul h2Kall

end Hilbert16.OneRateLayers
