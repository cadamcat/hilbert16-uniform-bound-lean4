import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.Pending.DisplayedLeafRoomJets
import Hilbert16.ExponentialMonomial.Pending.TerminalTaylorValues
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.ExponentialMonomial.TerminalTaylorValuation
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.Retest.FormalArray
/-! # Actual displayed terminal jets in a common coefficient valuation -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

/-- Each requested terminal child has the original Taylor-term jets under
the same valuation of the atlas coefficients at the ordinary projection.
First use displayedLeaf_independentJets_of_sourceUse. Unfold leafOrdinary's
value, then use leafValue_eq_terminalTermValues pointwise and function
extensionality before taking independent jets. No new domain premise is needed.
Source: 04-calculus.tex:46–58,141–158,337–346; 03-separation.tex:1225–1238. -/
theorem displayedLeaf_jets_eq_terminalTermValues {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (T : PacketTest F n b Q) (u : PacketDomainUse m)
    (hu : u ∈ displayedSourceUses F C γ scaleCoeff R)
    (hbg : u.backgroundNode = none) (hleaf : u.label.1.val = m)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room u.sign u.owner).domain) :
    complexIndependentJet word (fun x : ComplexSpace (n + k) =>
      (displayedCoeff F C γ scaleCoeff scaleRep u.sign (castLeaf u.label hleaf)).value
        (ordinaryProjection x)) (T.input z) =
    complexIndependentJet word (fun x : ComplexSpace (n + k) =>
      ((leafTerms C γ u.sign (castLeaf u.label hleaf)).map fun τ =>
        τ.value (terminalTermValuation C u.sign (ordinaryProjection x))).sum) (T.input z) := by
  have hfun : (fun x : ComplexSpace (n + k) =>
      (leafOrdinary C u.sign (leafTerms C γ u.sign (castLeaf u.label hleaf))).value
        (ordinaryProjection x)) =
      (fun x : ComplexSpace (n + k) =>
        ((leafTerms C γ u.sign (castLeaf u.label hleaf)).map fun τ =>
          τ.value (terminalTermValuation C u.sign (ordinaryProjection x))).sum) := by
    funext x
    exact leafValue_eq_terminalTermValues C u.sign
      (leafTerms C γ u.sign (castLeaf u.label hleaf)) (ordinaryProjection x)
  rw [← hfun]
  exact displayedLeaf_independentJets_of_sourceUse C γ scaleCoeff scaleRep h_src T u hu
    hbg hleaf word hz

end Hilbert16.ExponentialMonomial
