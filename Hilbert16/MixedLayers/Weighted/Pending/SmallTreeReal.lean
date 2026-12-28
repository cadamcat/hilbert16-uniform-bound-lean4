import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- At real admitted points the tree output is the actual transfer. Source: `08-mixed.tex:305–325`. -/
theorem mixedSmall_tree_real (G : MixedTreeCoefficients S) (C : MixedCertificate K S) (h₁ : C.amplitude ≤ G.amplitude)
    (h₂ : C.inputRadius ≤ G.inputRadius) (h₃ : C.parameterSlack ≤ G.parameterRadius) (x : Space a) (hx : x ∈ K.domain) :
    (K.transfer x : ℂ) =
      mixedSmallTreeOutput G (((C.layout x).1 : ℂ), ((C.layout x).2.1 : ℂ)) (mixedKernelPoint C x) := by
  have hsum := G.real_expansion a K C h₁ h₂ h₃ x hx
  have htsum : (∑' T : OrderedMixedTree S,
      T.term ((C.layout x).1 : ℂ) ((C.layout x).2.1 : ℂ) (mixedKernelPoint C x)) =
      (K.transfer x : ℂ) - mixedFreeOutput S ((C.layout x).2.1 : ℂ) (mixedKernelPoint C x) :=
    hsum.tsum_eq
  unfold mixedSmallTreeOutput
  dsimp only
  rw [htsum, add_sub_cancel]

end Hilbert16.MixedLayers
