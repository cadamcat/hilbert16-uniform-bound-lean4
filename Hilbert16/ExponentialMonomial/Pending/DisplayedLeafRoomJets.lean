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
import Hilbert16.ExponentialMonomial.Pending.OrdinaryVanishRoomJets
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.Retest.FormalArray
/-! # Actual source-request points retain the original terminal Taylor jets. -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology

/-- Actual source-request points retain the original terminal Taylor jets.
Use h_src's larger-room inclusion, displayedSourceRoom_larger_subset_terminal,
and displayedTerminalUsesDomain_subset_of_mem with hbg/hleaf for the coefficient
 domain. T.full_ordinary_range puts ordinaryProjection(T.input z) in Q's room;
apply ordinaryVanish_jets_on_room and unfold the value-preserving germ rewrite.
Source: 04-calculus.tex:46–58,90–158,337–346. -/
theorem displayedLeaf_independentJets_of_sourceUse {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (γ : Space m)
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
      (leafOrdinary C u.sign (leafTerms C γ u.sign (castLeaf u.label hleaf))).value
        (ordinaryProjection x)) (T.input z) := by
  let A : OrdinaryCoefficient n b _ := ordinaryCoefficientRewrite (by
    change _ = leafGerm C u.sign (leafTerms C γ u.sign
      (exponentCoordinates m (exponentOfCoordinates m (castLeaf u.label hleaf))))
    rw [exponentCoordinates_ofCoordinates])
    (leafOrdinary C u.sign (leafTerms C γ u.sign (castLeaf u.label hleaf)))
  have hroomRefine : Q.ordinary.larger ⊆
      (displayedSourceRoom F C γ scaleCoeff scaleRep R).larger := by
    rcases h_src with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hroom, _⟩
    change Q.ordinary.larger ⊆
      (displayedSourceRoom F C γ scaleCoeff scaleRep R).larger at hroom
    exact hroom
  have hroomDomain : Q.ordinary.larger ⊆
      (displayedCoeff F C γ scaleCoeff scaleRep u.sign
        (castLeaf u.label hleaf)).domain := by
    intro x hx
    have hxSource := hroomRefine hx
    have hxUses := displayedSourceRoom_larger_subset_terminal
      F C γ scaleCoeff scaleRep R hxSource
    have hxUse := displayedTerminalUsesDomain_subset_of_mem
      F C γ scaleCoeff scaleRep hu hxUses
    simpa [displayedTerminalUseDomain, hbg, dite_eq_left hleaf] using hxUse
  have hproj : ordinaryProjection (T.input z) = T.ordinary.value z := by
    funext j
    simp [ordinaryProjection, ordinaryProjectionCLM, PacketTest.input]
  have hxQ : ordinaryProjection (T.input z) ∈ Q.ordinary.larger := by
    rw [hproj]
    exact (T.room_ordinary_range hz).2
  change complexIndependentJet word
      (fun x : ComplexSpace (n + k) => (ordinaryVanish A).value (ordinaryProjection x))
        (T.input z) =
    complexIndependentJet word
      (fun x : ComplexSpace (n + k) => A.value (ordinaryProjection x)) (T.input z)
  exact ordinaryVanish_jets_on_room A Q.ordinary hroomDomain word hxQ

end Hilbert16.ExponentialMonomial
