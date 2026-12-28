import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonReplay
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.IdentityPrefix
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.TaylorReplay
import Hilbert16.CleanRoom.Tools.FirstTermProof
import Hilbert16.CleanRoom.Tools.ProjectProof
import Hilbert16.CleanRoom.Tools.PromotionFromRelativeOccurrences
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionDispatch
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RelativeLeafCompletion
import Hilbert16.CleanRoom.Tools.RestrictionChangeList
import Hilbert16.CleanRoom.Tools.RetestPrimitiveSlice
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SimpleExact
import Hilbert16.CleanRoom.Tools.SimpleThickness
import Hilbert16.CleanRoom.Tools.SimpleVisible
import Hilbert16.CleanRoom.Tools.UnitFloorProof
import Hilbert16.CleanRoom.Unit
import Hilbert16.CleanRoom.ZeroExit
/-! # Simultaneous elimination from the named cases

The identity exits use the same matched floor in the existential
and universal assertions. Replaying a lower center never calls
the induction at a larger dimension.
Source: `05-elimination.tex:618–708,710–1036`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  (origin : RootCertificate P A)

/-- The order and dimension induction uses the actual retest on
the matched clock and the three geometric center cases. -/
theorem recursion_of_matched_cases (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests origin.prepared)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (replay : ∀ (I J : Endpoint origin.prepared) (p : Retention I.first J), RetestAlong I J p)
    (bounded : BoundedWithLower origin) (unbounded : Unbounded origin)
    (thickness : Thickness origin) : Packages.EliminationRecursion origin := by
  classical
  have retest := retests_of_along replay
  have room := initialRoom_of_retestAlong (origin := origin) replay
  have given : available origin := ⟨calculus,retest,
    Packages.FormulaPacketClosure.elimination_lift origin calculus,
    Packages.FormulaPacketClosure.elimination_common_domain origin calculus⟩
  have steps : StepsWithLower origin := ⟨simple_zero origin,simple_visible_of_retests record recorded replay,
    simple_thickness_of_retests record recorded replay,restriction origin,project origin,bounded,unbounded,
    promote_of_relative_completion_and_retests record recorded relativePrimitiveCompletion replay,thickness⟩
  intro d
  induction d using Nat.strong_induction_on with
  | h d low =>
    intro X dim i
    have finish (mode : Mode) (ask : asks X i mode)
        (nz : ¬ (X.slots i).core.tree.array.IsZero) (nonunit : ¬ X.UnitAt i)
        (live : ∀ δ, mode = .coarse δ → ∀ h, ¬ FloorNegligible δ (X.leadingSize i h)) :
        answer X i mode := by
      by_cases zero : X.n = 0
      · exact False.elim (nonunit (X.unit_in_dimension_zero i calculus zero nz))
      obtain ⟨r,pos,order⟩ := firstTerm origin.prepared calculus X i nz nonunit
      exact solve_order_with_lower origin given steps d low r X dim i mode ⟨ask,pos,order,nonunit,live⟩
    refine ⟨fun vanish => ?_,fun δ seen => ?_,fun δ tiny => ?_⟩
    · by_cases zero : (X.slots i).core.tree.array.IsZero
      · exact exact_of_zero X i zero
      exact finish .zeros vanish zero (X.no_unit_of_zero i vanish) (by intro δ eq; cases eq)
    · by_cases unit : X.UnitAt i
      · exact visible_of_unit X i unit
      exact finish (.visible δ) seen (X.not_zero_of_visible i seen) unit (by intro δ eq; cases eq)
    · by_cases small : ∀ h, FloorNegligible δ (X.leadingSize i h)
      · exact immediate _ calculus retest (insertFloor record recorded) room X i δ small
      obtain ⟨nz,live⟩ := not_forall.mp small
      refine finish (.coarse δ) tiny nz (fun unit => live (unitFloor origin.prepared X i δ unit tiny nz)) ?_
      intro δ' eq h
      cases eq
      exact live

#print axioms recursion_of_matched_cases

end Hilbert16.CleanRoom.InductionCases
