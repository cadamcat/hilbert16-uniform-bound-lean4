import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
/-! # The first later index of the ratio logarithm -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology BigOperators

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

/-- The inverse-ratio monomial has a later dependent first index.
Source: `08-mixed.tex:41–47,1173–1183`. -/
theorem exists_unbalancedRetirementNode {A : PrimitiveFlagMap (.mixed S C) D} {dominant : Fin 2}
    (g : MixedUnbalancedClockData A dominant) (i : Fin m)
    (hi : 0 < (A.primary g.ratioIndex).coefficient i) :
    ∃ j : Fin m, i < j ∧ 0 < F.coefficient i j ∧
      (∀ l, l < j → F.coefficient i l = 0) ∧ j ∉ Set.range F.freeNode := by
  have hdep : i ∉ Set.range F.freeNode :=
    (A.primary g.ratioIndex).primary_logs i hi.ne'
  obtain ⟨j, hij, hjpos, hjzero⟩ := F.leading i hdep
  have hjdep : j ∉ Set.range F.freeNode :=
    (A.primary g.ratioIndex).polynomial_logs i hi.ne' j hjpos.ne'
  exact ⟨j, hij, hjpos, hjzero, hjdep⟩

end Hilbert16.MixedLayers
