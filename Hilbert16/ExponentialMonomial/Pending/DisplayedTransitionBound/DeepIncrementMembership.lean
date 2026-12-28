import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepIncrementCoefficients
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SeriesMembershipBelow
import Hilbert16.ExponentialMonomial.Pending.TaylorCoreIncrementCoefficients
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Literal common increment terms of core and deep child lists -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Original core increments retain the same literal terms below either
child cutoff, even when their finite list orders differ. -/
theorem backgroundIncrement_core_members_below
    (C : PacketCore Tag F n b) (sign : Bool) (j : Fin m)
    (N T1 T2 : ℝ) (hN1 : N ≤ T1) (hN2 : N ≤ T2) (l : Fin m) :
    TaylorSeries.MembersEqBelow N
      (BandExpansion.backgroundIncrement (coreChildren C sign j.val j.isLt T1) l)
      (BandExpansion.backgroundIncrement (coreChildren C sign j.val j.isLt T2) l) := by
  apply TaylorSeries.membersEqBelow_of_coeffAt_eq
  intro a ha
  exact BandExpansion.backgroundIncrement_coeffAt_stable C sign j.isLt T1 T2 a
    (lt_of_lt_of_le ha hN1) (lt_of_lt_of_le ha hN2) l

/-- A common lower cutoff compares actual deep increments with any original
core cutoff. The original core cutoff itself may exceed the deep budget. -/
theorem backgroundIncrement_core_deep_members_below
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (N T : ℝ) (hNT : N ≤ T)
    (hNdeep : N ≤ max 0 t.budget + displayedTransitionDepth C γ t) (l : Fin m) :
    TaylorSeries.MembersEqBelow N
      (BandExpansion.backgroundIncrement (coreChildren C t.sign t.band.val t.band.isLt T) l)
      (BandExpansion.backgroundIncrement (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) l) := by
  let L := min T (max 0 t.budget + displayedTransitionDepth C γ t)
  have hNL : N ≤ L := le_min hNT hNdeep
  have hLdeep : L ≤ max 0 t.budget + displayedTransitionDepth C γ t := min_le_right _ _
  apply TaylorSeries.membersEqBelow_of_coeffAt_eq
  intro a ha
  rw [BandExpansion.backgroundIncrement_coeffAt_stable C t.sign t.band.isLt T L a
    (lt_of_lt_of_le ha hNT) (lt_of_lt_of_le ha hNL) l,
    BandExpansion.backgroundIncrement_coeffAt_membership,
    BandExpansion.backgroundIncrement_coeffAt_membership,
    coreZeroChildren_eq_deepChildren_filter C γ scaleCoeff scaleRep h_src A E B t ht l L hLdeep]
  simp [Finset.mem_filter, lt_of_lt_of_le ha hNL]

end Hilbert16.ExponentialMonomial
