import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedLibrarySize
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.FastCoefficientRegularity
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.FastFormalFamily
import Hilbert16.MixedLayers.Pending.FastRecipeCoefficientAnalytic
import Hilbert16.MixedLayers.Pending.FastRecipeDetuningUnit
import Hilbert16.MixedLayers.Pending.FastRecipeIndexSupport
import Hilbert16.MixedLayers.Pending.FastRecipeJetEnvelope
import Hilbert16.MixedLayers.Pending.FastRecipeJetSummable
import Hilbert16.MixedLayers.Pending.FastRecipeRoomMem
import Hilbert16.MixedLayers.Pending.FastRecipeRoomOpen
import Hilbert16.MixedLayers.Pending.RecipeJetCoefficientAnalytic
import Hilbert16.MixedLayers.Pending.RecipeOrdinaryComposition
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
/-!
# Admissibility of full-chart terminal recipes

Formal summability uses endpoint charges and a finite derivative envelope. Ordinary analyticity uses
fixed inverse-slope coefficients on a smaller coefficient box, followed by ambient differentiation
and restriction to the flag. Every detuning inverse introduced by the derivative encoding is an
inverse of the primary second clock, including branches with zero coefficient.

Source: `08-mixed.tex:1073–1135,1145–1183,1368–1400`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- The canonical full-chart recipe and every ambient derivative are admissible.
Source: `08-mixed.tex:1009–1137,1166–1183,1368–1400`. -/
theorem mixedFastRecipe_admissible {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Phi : MixedFastChartLibrary S)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedDampedSize G Phi).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .gt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    MixedRecipeAdmissible (mixedRecipeJet C.layout word (mixedFastRecipe C)) A := by
  obtain ⟨delta, hd, hs⟩ := fastRecipe_index_supported h C
  refine ⟨fastRecipeJet_summable_of_envelopes C delta A word
    (fun lcut _ wcut _ => fastFormalFamily_summable h delta hd reg hreg A hA lcut wcut)
    (fastRecipeJet_envelope C delta hs A word), ?_, mixedFastRecipe_jet_detuning_unit C A word⟩
  let B := mixedDampedSize G Phi
  have hc := fastRecipe_coefficient_analytic C B.amplitude B.inputRadius B.parameterRadius
    (fun degree tau ell q => fastTerminalCoefficient_regular h G Phi degree tau ell q)
  have hj := mixedRecipeJet_coefficient_analytic C.layout (mixedFastRecipe C)
    (fastRecipeRoom C B.amplitude B.inputRadius B.parameterRadius)
    (isOpen_fastRecipeRoom C B.amplitude B.inputRadius B.parameterRadius) hc word
  exact recipeCoefficient_analytic_comp _ A _ hj
    (fastRecipeRoom_mem C A B.amplitude B.inputRadius B.parameterRadius hC.1 hC.2.1 hC.2.2)

end Hilbert16.MixedLayers
