import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.PacketCalculus.FormalRateTranslation
/-!
# The displayed source request is monotone

Source: 04-calculus.tex:288–354; 03-separation.tex:91–112.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `(displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep).prepare` is
`displayedSourceRequest F C γ scaleCoeff scaleRep` (MonomialOutputBounds.lean:181–186), which is `R` with
labels `displayedSourceLabels`, uses `displayedSourceUses`, transitions `displayedSourceTransitions` and room
`displayedSourceRoom` (DisplayedPlanData.lean:342–352); its docstring records that every ingredient is
monotone. Unpack `h : R.Refines R'` (PacketTests.lean:197–207, fourteen conjuncts). Labels, uses and
transitions: each builder is a union / append / flatMap over the request's labels, uses and transitions
(and fixed data of `C`, `γ`), so membership passes along `h`'s conjuncts. Room: `displayedSourceRoom` cuts each input box by the minimum of
fixed per-use radii (`displayedRequestRadius`). The generated-use list grows with the request, so
`displayedRequestRadius_anti` gives a smaller radius and `displayedSourceRequest_mono` combines
the box inclusions with the ball inclusions. Every other conjunct is the one of `h` (`{ R with … }` keeps the
remaining fields, the requirement list included).
Source: 04-calculus.tex:288–354; 03-separation.tex:91–112. -/
/-- The preparation of the displayed monomial map is monotone in the request.
Source: 04-calculus.tex:288–354; 03-separation.tex:91–112. -/
theorem displayedPrepare_mono (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    ∀ R R' : PacketRequest m n k b, R.Refines R' →
      ((displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep).prepare R).Refines
        ((displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep).prepare R') := by
  intro R R' h
  exact displayedSourceRequest_mono F C γ scaleCoeff scaleRep h

end Hilbert16.OwningSymbols
