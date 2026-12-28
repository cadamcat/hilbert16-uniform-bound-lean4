import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.DerivativeRateReply
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.DerivHistories
import Hilbert16.IndependentDerivatives.Pending.DerivForwardFamilies
import Hilbert16.Separation.SuccessorFamilies
/-! # Exact derivative histories with selected common bounds

A derivative family has the states induced by its base member states.
Its common differentiated bounds can be chosen on the rate-only view of
the base family and moved back to the original tests.
Source: `03-separation.tex:91–112,142–172,1335–1392`; `04-calculus.tex:46–77,245–313`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.IndependentDerivatives Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {symbols : OwningDerivativeSymbols C} {slot : ComplexDerivativeSlot (n + k)}

open private derivFamily_heq_of_base derivEval_heq_of_base packetPathState_exact_of_heq from
  Hilbert16.IndependentDerivatives.Pending.DerivForwardFamilies

/-- On the exact base history, replacing the derivative family's common
bounds keeps each of its selected member states. -/
theorem derivFamilyOf_exact_with_bounds (D : PacketData C) (K : DerivativeConstruction C symbols slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    {r W : PacketRequest m n k b} (S : ControlledHistoryFamily D W)
    (exactBase : S.Exact) (prep : (K.evaluationMap.prepare (derivRaised D K r)).Refines W)
    (joins : W.retainedJoins = r.retainedJoins)
    (memberGrowth : ∀ q, PacketLabelGrowth (D.availability.state (S.history q)).family
      (D.availability.state (S.history q)).evaluation
      (K.evaluationMap.prepare (derivRaised D K r))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K r))))
    (familyGrowth : PacketLabelGrowth S.family S.evaluation (K.evaluationMap.prepare (derivRaised D K r))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K r))))
    (side : K.evaluationMap.sideNeed (derivRaised D K r)
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K r))) ≤
      (derivRaised D K r).minimumSideWeight) :
    let T := derivFamilyOf D K reads S prep joins memberGrowth familyGrowth side
    ∀ B : DifferentiatedPacketBounds T.family T.evaluation, ({ T with bounds := B }).Exact := by
  let T := derivFamilyOf D K reads S prep joins memberGrowth familyGrowth side
  change ∀ B : DifferentiatedPacketBounds T.family T.evaluation, ({ T with bounds := B }).Exact
  intro bounds q
  obtain ⟨B, same⟩ := exactBase q
  have request := T.request q
  have family : HEq ((derivAvailability_def D K reads).state (T.history q)).family
      (T.family.reindex (fun (_ : Unit) => q)) :=
    derivFamily_heq_of_base D K (D.availability.state (S.history q)) S.family S.evaluation
      q B same prep (T.history q).prep_refines
  have evaluation : HEq ((derivAvailability_def D K reads).state (T.history q)).evaluation
      (fun (_ : Unit) => T.evaluation q) :=
    derivEval_heq_of_base D K (D.availability.state (S.history q)) S.family S.evaluation
      q B same prep (T.history q).prep_refines
  exact packetPathState_exact_of_heq _ _ _ request family evaluation

#print axioms derivFamilyOf_exact_with_bounds

end Hilbert16.CleanRoom.JointGrowth
