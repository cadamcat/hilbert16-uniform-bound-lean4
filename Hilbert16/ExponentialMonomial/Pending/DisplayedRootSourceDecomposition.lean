import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # The root displayed raw has the empty source decomposition -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- The first band uses its symmetric monomial directly. The root
is holomorphic on the corresponding representatives, so the empty
sum is exact throughout the admitted source region.
Source: 04-calculus.tex:95–109,315–354,407–452. -/
theorem displayedRootSourceDecomposition_exists {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (sign : Bool) (band : Fin m) (hzero : band.val = 0) (alpha : Space band.val)
    (hlabel : (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q).RequestedMainLabel
      sign ⟨band.castSucc, alpha⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (H : RateThreshold m) :
    ∃ d : SourceDecomposition
      (displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src E)
      sign band (PacketAtom.raw sign ⟨band.castSucc, alpha⟩) word direction H,
      d.count = 0 := by
  let Ed := displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src E
  have hdom := displayedEvaluationOfBase_root gamma scaleCoeff scaleRep h_src E sign band hzero alpha
  have hWQ := displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep R Q h_src
  have domain : ((T.weaken hWQ).geometry.room sign band).domain ⊆
      (T.geometry.room sign band).domain :=
      fun _ hz => T.weaken_domain_subset hWQ hz
  refine ⟨emptyDecomposition (fun z hz => hdom (domain hz.1.1.1)) ?_, rfl⟩
  intro z hz
  exact firstBand_atom_sourceDefect_zero Ed sign band hzero
    (.raw sign ⟨band.castSucc, alpha⟩) (Or.inl ⟨alpha, rfl, hlabel⟩)
    (domain.trans hdom) word direction hz.1.1.1

end Hilbert16.ExponentialMonomial
