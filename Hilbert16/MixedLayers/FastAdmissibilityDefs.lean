import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
/-! # Coefficient rooms and formal support of the fast recipe -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

/-- The joint coefficient function of one recipe term.
Source: `08-mixed.tex:1368–1400`. -/
def recipeCoefficientMap (R : MixedTerminalRecipe a) (sign : Bool) (p : ℕ)
    (x : Space a × ℝ × ℝ) : ℂ := R.coefficient sign p x.1 x.2.1 x.2.2

/-- The ordinary coefficient room, with a factor-two margin inside the library room.
Source: `08-mixed.tex:1073–1080,1130–1135`. -/
def fastRecipeRoom (C : MixedCertificate K S) (rE rv reta : ℝ) : Set (Space a) :=
  {x | mixedKernelPoint C x ∈ mixedCoefficientBox S (2 * rE) (2 * rv) (2 * reta)}

/-- Endpoint decay charges: output left charges plus input right charges.
Source: `08-mixed.tex:1011–1013,1368–1374`. -/
def fastEndpointCharge (S : MixedSpec) (tau : ℚ) : Prop :=
  ∃ mu nu : MixedFastIndex S, mixedChartLeftCharge S mu + mixedChartRightCharge S nu = tau

/-- The balanced exponential degree is bounded by the endpoint decay charge.
Source: `08-mixed.tex:1014–1022,1368–1374`. -/
def fastRecipeIndexAllowed (S : MixedSpec) (delta : ℝ) (t : MixedFastRecipeIndex) : Prop :=
  fastEndpointCharge S t.2.1 ∧ delta * (t.2.2.1 : ℝ) ≤ (t.2.1 : ℝ)

/-- A monomial after at most fixed numbers of clock derivatives. Terms differentiating a zero
power have zero coefficient and need not appear in this support envelope.
Source: `08-mixed.tex:1138–1151,1368–1379`. -/
def fastShiftedRecipeMonomial (t : MixedFastRecipeIndex) (lcut wcut : ℕ) : MixedMonomial :=
  ⟨![(t.2.1 : ℝ), (t.1 : ℝ)], ![t.2.2.1 + t.2.2.2 - lcut, 0],
    ![0, t.2.2.2 + wcut], 0, 0, 0⟩

/-- A formal monomial family, filtered by the endpoint charge and balanced-degree bounds.
Source: `08-mixed.tex:1368–1379`. -/
def fastFormalFamily (delta : ℝ) (A : PrimitiveFlagMap (.mixed S C) D)
    (lcut wcut p : ℕ) : FlagArray m n b := by
  classical
  exact if ht : ∃ t, mixedFastRecipeNumbering t = p ∧ fastRecipeIndexAllowed S delta t then
    mixedMonomialArray A (fastShiftedRecipeMonomial ht.choose lcut wcut)
  else 0

end Hilbert16.MixedLayers
