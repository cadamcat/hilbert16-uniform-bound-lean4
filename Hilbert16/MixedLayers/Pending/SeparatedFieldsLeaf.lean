import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.CoefficientBridge
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.FormalArray
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedSeparatedChart

variable (X : MixedSeparatedChart G c₀ word A)

/- Proof sketch. As `MixedComparableChart.terminalArray_coeff_eq` (Pending/MixedLeafBridge.lean), with the separated monomials:
`e^{-(ν - B c₀) L - B W} L^{c-d} H^{s-u}` is the flag evaluation of the separated clock part (clock slot of `(B, a, τ)` times powers
of `A_L (1+Θ_L)`, `h₀ (1+Θ_L)⁻¹`, `δ` or `(A_L/A_H)(1+Θ_L)/(1+Θ_H)`), using `formalDetuning = A_H formalScale i' (1 + Θ̂_H)`. -/
theorem leaf : ∀ sign (e : Space m),
    ((mixedTerminalArray (fun _ => (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).restrict C) A) sign).coeff (exponentOfCoordinates m e) =
    ordinaryGermAt b (fun t => if hν : 0 ≤ mixedLeadCharge A e then
      (X.baseRooms.presentation _ hν).extract m le_rfl e (Fin.append (complexify t) (0 : ComplexSpace k)) else 0) := by
  intro sign e
  exact SeparatedFieldsLeaf.terminal_coeff X sign e

end MixedSeparatedChart

end Hilbert16.MixedLayers
