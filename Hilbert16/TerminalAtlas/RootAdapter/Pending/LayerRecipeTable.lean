import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.ExtractedDescent
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Pending.RetestApply
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The table of the layer extraction

Every entry is the signed extraction of the same layer description,
and is realized on each smaller chart of its dispersal. Taylor
transport reads those entries before any recipe polynomial is formed.
Source: `04-calculus.tex:90–158,1107–1117`, `07-regular.tex:433–679`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.RawPackets

variable {a : ℕ} {kernel : ScalarKernel a} {spec : LayerSpec} {rect : LayerRectification spec}
  {norm : LayerFormalNormalization rect} {size : LayerLibrarySize norm}
  {Φ : LayerComplexPassage size} {cert : LayerCertificate kernel spec}

/-- The layer array at any flag substitution and any ambient derivative word. -/
def layerRecipeTable (X : LayerChargeDescription Φ) : PrimitiveTable (.layer spec cert) :=
  fun _ _ _ _ _ _ input word => layerExtractedArray X cert input word

/-- The layer extraction has its own primitive chart packets and its
actual Taylor descent at all the retests of the primitive substitution. -/
theorem layerRecipeTable_valid (X : LayerChargeDescription Φ) (fit : size.Compatible cert) :
    (layerRecipeTable (cert := cert) X).Valid := by
  refine ⟨?_, ?_⟩
  · intro m n k F b C input word
    let Y := layerChartDispersal X cert fit input word (layer_chartColumnStructure X cert fit input word)
    refine ⟨layerChartExtension input, Y.freeDomain, Y.freeDomain_open, Y.reference_free, ?_⟩
    intro E inside W openW free tail
    obtain ⟨U, array, transitions, labels, uses, _⟩ :=
      layer_chartFramed_with_cohortPlanTrace X cert fit input word E inside W openW free tail
    exact ⟨U, array, transitions, labels, uses⟩
  · intro m n k m' n' k' F F' b b' C D input replay R word
    refine ⟨Unit, (), (), retestTaylor R.toRetestCoordinates (layerExtractedArray X cert input word),
      rfl, rfl, (fun _ _ _ => rfl), fun sign ν => ?_⟩
    change ((retestTaylor R.toRetestCoordinates (layerExtractedArray X cert input word)).apply sign ν).germ =
      (layerExtractedArray X cert replay word sign).coeff ν
    rw [retestTaylor_apply_germ, layerExtracted_retest X cert fit R word sign]

#print axioms layerRecipeTable_valid

end Hilbert16.CleanRoom.Refinement
