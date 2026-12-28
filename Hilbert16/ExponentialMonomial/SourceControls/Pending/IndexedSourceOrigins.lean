import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedIndexedSources
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSourceCoefficients
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.DisplayedSourceOccurrences
import Hilbert16.ExponentialMonomial.DisplayedSourcePoints
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.FormulaBaseSources
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.SourceControls.RawSourceOrigins
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Exact source origins under the indexed displayed products -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Select D.baseIndex q. Member, sign and band are definitional.
Use S.mechanism with displayedMechanism_joinIndex, then S.cost,
S.precision and S.costLower. S.value makes product nonvanishing imply
base nonvanishing; combine the supplied readiness and room to obtain
membership in that same base source's active set.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–452. -/
theorem displayedIndexedSources_exact_origin {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : UniformPacketBounds A E)
    (i : ι) (sign : Bool) (band : Fin m) (alpha : Space band.val)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (D : FormulaBaseSourceData B i sign band
      (formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) word) direction)
    (points : ∀ (z : ℂ), z ∈ displayedSourcePaidRegion (C := C) (γ := gamma)
        (σ := scaleCoeff) (ρ := scaleRep) (R := R) (T := A.test i) B.threshold sign band alpha →
      DisplayedSourcePointData (E i) gamma sign band alpha z)
    (H : RateThreshold m)
    (hready : ∀ u, H.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u)
    (lambda K : ℝ)
    (S : DisplayedIndexedSources C gamma scaleCoeff scaleRep h_src B
      i sign band alpha word direction D points H lambda K) :
    ∀ q, DisplayedSourceOrigin B i sign band H lambda (S.source q) := by
  intro q
  let sb : PacketSourceIndex B := D.baseIndex q
  refine ⟨sb, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [S.mechanism q]
    exact displayedMechanism_joinIndex F C gamma scaleCoeff scaleRep sb.term.mechanism
  · exact S.cost q
  · exact S.precision q
  · exact S.costLower q
  · intro z hz hr hv
    apply displayed_product_active h_src D points q
    rw [← S.value q]
    exact hv

end Hilbert16.ExponentialMonomial
