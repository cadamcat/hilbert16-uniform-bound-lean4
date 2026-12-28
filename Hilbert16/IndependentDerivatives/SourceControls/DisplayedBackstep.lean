import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeCore
import Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # A displayed monomial on a longer backward interval

Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,288–313,315–354.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.ExponentialMonomial

open private preparedTailDomain overlay_owner from Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

set_option maxHeartbeats 1600000 in
/-- The source cuts and exponent gaps of a displayed monomial read the
finite labels, transitions and words. Its covered domains read only the
member's input, rooms, retained lifts and the factor domains.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,288–313,315–354. -/
theorem displayedMonomial_backstep (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (γ : Space m)
    (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    TailBackstepStable (displayedMonomialTailCoreOf C D p hp γ hγ scaleCoeff scaleRep) where
  demand _ _ _ _ _ := rfl
  domain _ _ _ _ _ _ _ _ _ _ := rfl
  side _ _ _ _ := rfl
  covers R _ W hw T E z cover sign α used := by
    let M := displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep
    let S := tailRequested p 0 R
    have le : (M.prepare S).Refines W := hw
    change z ∈ preparedTailDomain (M.evaluateOverlay le E) p 0 sign α
    unfold preparedTailDomain
    split
    · exact (coverAt_preparedOverlayEvaluation M.coverage le E cover).1 sign α
        (PacketTest.mainDemandAt_mono (overlay_owner T ((M.refines S).trans le)) used)
    · exact Set.mem_univ _

end Hilbert16.IndependentDerivatives
