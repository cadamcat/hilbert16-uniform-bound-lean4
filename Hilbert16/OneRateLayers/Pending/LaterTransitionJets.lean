import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerTransitionDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.GevreyWeightedSum
import Hilbert16.OneRateLayers.Pending.LatePrefixFinite
import Hilbert16.OneRateLayers.Pending.LaterTransitionInverse
import Hilbert16.OneRateLayers.Pending.LaterTransitionLate
import Hilbert16.OneRateLayers.Pending.LaterTransitionWeighted
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.LayerTerminalCoefficient
import Hilbert16.OneRateLayers.Pending.LeafBridgeAssembly
import Hilbert16.OneRateLayers.Pending.PolarizedJetBound
import Hilbert16.OneRateLayers.Pending.WeightedBidisk
/-!
# Transitions of a layer jet after the leading band

The three positions of the band relative to the first index `σ(i)` of the inverse leading clock:
before it the weighted series and their polarizations, at it the truncation of the `h₀` series at a
fixed degree, after it finite sums of holomorphic first-index extractions.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- Jet bounds of the transition remainder of a re-evaluated layer jet at a
present label of a band `j` after the leading node: the first-index Taylor
extraction of the layer presentation at `j`. Its remainder consists of
current-first monomials, each of modulus `exp (-c Re Z_j)` on the owning fringe,
and children beyond the cutoff; the truncation weights `ψ (p_κ |q₀| - d)` are the
same on both sides before `σ(i)`, and at `σ(i)` the weighted series is replaced by
finitely many degrees at cost `C_J |h₀|^J`. Independent derivatives by Cauchy
estimates on complex balls (bidisks before `σ(i)`) of radius `exp (-C f_j)`.
Source: `07-regular.tex:459–509,535–557`. -/
theorem layer_laterTransition_jets (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (layerRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (layerTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : layerLeadNode A < t.band) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (layerRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (layerTransitionFun X C A word t ((layerRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  rcases lt_trichotomy t.band.val (layerInverseIndex A) with hlt | heq | hgt
  · exact layer_laterTransition_jets_weighted X C hC A word R' T seed t ht hpres hj hlt
  · exact layer_laterTransition_jets_inverse X C hC A word R' T seed t ht hpres hj heq
  · exact layer_laterTransition_jets_late X C hC A word R' T seed t ht hpres hj hgt

end Hilbert16.OneRateLayers
