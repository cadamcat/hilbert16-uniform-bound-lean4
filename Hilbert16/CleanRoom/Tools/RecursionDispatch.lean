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
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # Dispatch by dimension, directional order and center behavior

The lower-dimensional assertion is applied to the stored center
sum before choosing either lift. Only the bounded-ratio case
may use induction at the same dimension.
Source: `05-elimination.tex:618–686,710–1036`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  (origin : RootCertificate P A)

/-- The three single-coordinate exits and the center alternatives. -/
def Steps : Prop :=
  SimpleZero origin ∧ SimpleVisible origin ∧ SimpleThickness origin ∧
  Restriction origin ∧ Project origin ∧ Bounded origin ∧ Unbounded origin ∧
  Promote origin ∧ Thickness origin

/-- A completed bounded rescaling can use the dimension induction if
its actual ordinary dimension decreased.
Source: `05-elimination.tex:618–625,792–803`. -/
def BoundedWithLower : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → ∀ Z j l s w θ,
    centerCall X i r mode Z j l s w θ → Visible θ (Z.samples j) →
    boundedRatio Z j l w → lower origin.prepared X.n →
    (∀ p < r, atOrder origin.prepared X.n p) → answer X i mode

def StepsWithLower : Prop :=
  SimpleZero origin ∧ SimpleVisible origin ∧ SimpleThickness origin ∧
  Restriction origin ∧ Project origin ∧ BoundedWithLower origin ∧ Unbounded origin ∧
  Promote origin ∧ Thickness origin

theorem Steps.withLower {origin : RootCertificate P A} (steps : Steps origin) :
    StepsWithLower origin := by
  obtain ⟨single,visible,thin,cut,center,bounded,large,promote,thick⟩ := steps
  exact ⟨single,visible,thin,cut,center,
    fun given X i r mode high act Z j l s w θ h seen small _ =>
      bounded given X i r mode high act Z j l s w θ h seen small,
    large,promote,thick⟩

theorem solve_order_with_lower (given : available origin) (steps : StepsWithLower origin)
    (d : ℕ) (smaller : lower origin.prepared d) (r : ℕ) :
    atOrder origin.prepared d r := by
  classical
  obtain ⟨single,visible,thin,cut,center,bounded,large,promote,thick⟩ := steps
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro X dim i mode run
    have low : lower origin.prepared X.n := dim.symm ▸ smaller
    have pos := run.2.1
    by_cases one : r = 1
    · subst r
      cases mode with
      | zeros => exact single given X i run
      | visible δ => exact visible given X i δ run
      | coarse δ => exact thin given X i δ run
    have high : 1 < r := by omega
    by_cases restrict : restrictible X i r mode
    · exact cut given X i r mode high run restrict low
    apply Reached.elim (center given X i r mode high run restrict)
    rintro Z ⟨j,l,s,w,θ,call⟩
    have previous := low Z.n call.1.1 Z rfl j
    rcases call.2.2 with seen | tiny
    · have output := previous.2.1 θ seen
      by_cases small : boundedRatio Z j l w
      · apply bounded given X i r mode high run Z j l s w θ call seen small low
        intro p hp
        rw [dim]
        exact ih p hp
      exact large given X i r mode high run Z j l s w θ call seen output small
    · have output := previous.2.2 θ tiny
      rcases call.2.1 with direct | ⟨inherited,small⟩
      · exact promote given X i r mode high run Z j l s w θ call tiny output direct
      exact thick given X i r mode high run Z j l s w θ call tiny output inherited small

theorem solve_order (given : available origin) (steps : Steps origin)
    (d : ℕ) (smaller : lower origin.prepared d) (r : ℕ) :
    atOrder origin.prepared d r :=
  solve_order_with_lower origin given steps.withLower d smaller r

#print axioms solve_order_with_lower
#print axioms solve_order

end Hilbert16.CleanRoom.InductionCases
