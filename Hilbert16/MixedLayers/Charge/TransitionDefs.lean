import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.Retest.FormalArray
/-!
# Raw values and transition remainders of a charge chart

Source: `08-mixed.tex:438–517,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}


namespace MixedChargeChart

variable (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)

/-- The value of the raw function of a charge chart at a label: the cases of
`mixedRaw` and `MixedChargeChart.prefixRaw`. -/
def rawFun (sign : Bool) (α : PacketLabel m) : ComplexSpace (n + k) → ℂ := by
  classical
  exact if α.1 = 0 then fun x => mixedComplexJet X.passage C word (X.data.point x)
    else if labelAbsent (X.jet array).tree sign α then fun _ => 0
    else if h : α.1 = Fin.last m then fun x =>
      (flagCoefficient (((X.jet array).tree.array sign).coeff
        (exponentOfCoordinates m (leafExponent α h)))).value (complexOrdinaryPart x)
    else if α.1.val ≤ (mixedLeadNode A).val then fun x => mixedComplexJet X.passage C word (X.data.point x)
    else if hν : 0 ≤ mixedLeadCharge A α.2 then
      (X.rawPres _ hν).extract α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2
    else fun _ => 0

/-- The value of the transition remainder of a charge chart at a transition
request with a finite set of extracted children. -/
def transitionFun (t : TransitionRequest m) (terms : Finset ℝ) (x : ComplexSpace (n + k)) : ℂ :=
  X.rawFun array t.sign ⟨t.band.castSucc, t.prefixValues⟩ x -
    ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales X.extension x t.band) *
      X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x

end MixedChargeChart

end Hilbert16.MixedLayers
