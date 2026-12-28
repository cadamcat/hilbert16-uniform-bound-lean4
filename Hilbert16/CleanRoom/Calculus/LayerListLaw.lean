import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DispersalListLaw
import Hilbert16.CleanRoom.Calculus.ListLaw
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Pending.LiftCoherence
import Hilbert16.OneRateLayers.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
/-! # The one-rate primitives have the law of a list

The raws of a layer jet and of a stable jet are bounded on every column past a common threshold.
Source: `07-regular.tex:433–641`; `03-separation.tex:91–205`; `04-calculus.tex:34–77,90–134`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b}

/-- The chart dispersal of a layer jet. -/
abbrev layerDispersal {Φ : LayerComplexPassage B} (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :=
  layerChartDispersal X C hC A word (layer_chartColumnStructure X C hC A word)

/-- Every ready column of a layer jet is safe. Source: `07-regular.tex:528–557`. -/
theorem layer_everyColumnSafe {Φ : LayerComplexPassage B} (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    EveryColumnSafe (layerDispersal X C hC A word) where
  cutoff_domain _ _ := subset_rfl
  retag := layerJet_raw_domain_retag X C hC A word
  bounds R ι T rooms seed E' again window :=
    layer_chartBounds X C hC A word R T seed E' (fun _ h => (List.not_mem_nil h).elim) rooms again window

/-- The served law of a layer jet. -/
theorem layer_servedLaw {Φ : LayerComplexPassage B} (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (V : ServedChart (layerCore X C hC A word)) (s : ℕ) :
    ServedLaw V (fun _ : Fin s => FrameAtom.context (layerCore X C hC A word)) :=
  (layer_everyColumnSafe X C hC A word).servedLaw V s

/-- The law of a list for a layer jet, from its uniform datum. -/
theorem layer_listLaw {Φ : LayerComplexPassage B} (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (wide : WideFrame (layerCore X C hC A word)) (uniform : UniformDatumLaw (layerCore X C hC A word)) :
    ListLaw (layerCore X C hC A word) (fun _ : Fin 1 => FrameAtom.context (layerCore X C hC A word)) :=
  (layer_everyColumnSafe X C hC A word).listLaw wide
    ⟨0, fun plan => packetCoherence_of_injective_lift _ (fun _ _ h => h) plan⟩ uniform

#print axioms layer_everyColumnSafe
#print axioms layer_servedLaw
#print axioms layer_listLaw

end Hilbert16.CleanRoom.JointGrowth
