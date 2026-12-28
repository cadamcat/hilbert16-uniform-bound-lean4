import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorOperand
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.PrefixSupport
/-! # The fields and powers needed to start replay -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {v : Fin t → Space (D.n + D.k) → ℝ}

namespace ScheduledTaylorOperand

def slot (D : ScheduledPreparedEndpoint source) (ν : FlagExponent D.m)
    (j : Fin (D.d + 1)) : ScheduledTaylorOperand D ν :=
  .bounded (.base j) trivial (boundedNear_of_restriction (A := D.anchors)
    (D.chain.rawReady.2.2.1 j) (fun _ _ => rfl)
    (D.chain.rawReady.1.complex j) (D.chain.solverReady.2.1 j))

/-- The nonnegative powers are kept whole. For a negative
exponent use the stored denominator and the corrected reciprocal.
Source: `05-elimination.tex:264–281,283–317`. -/
theorem power (D : ScheduledPreparedEndpoint source) (ν : FlagExponent D.m)
    (γ : Space D.m) (moderate : exponentOfCoordinates D.m γ < 0 →
      D.SourceModerate (-γ) (exponentCoordinates D.m ν)) :
    ∃ f : ScheduledTaylorOperand D ν, f.target = monomialValue D.field γ ∧
      ∀ δ ∈ f.base.Monomials, 0 ≤ exponentOfCoordinates D.m δ := by
  by_cases neg : exponentOfCoordinates D.m γ < 0
  · have pos : 0 ≤ exponentOfCoordinates D.m (-γ) := by
      rw [negate_order]
      exact neg_nonneg.mpr neg.le
    refine ⟨.inverse (-γ) pos (moderate neg), ?_, fun δ h => ?_⟩
    · funext x
      exact (congrArg Inv.inv (Factors.exponential_neg γ (D.field.scale x))).trans (inv_inv _)
    · obtain rfl : δ = -γ := h
      exact pos
  · refine ⟨.bounded (.monomial γ) trivial (monomial_boundedNear D.field D.anchors γ (le_of_not_gt neg)),
      rfl, fun δ h => ?_⟩
    obtain rfl : δ = γ := h
    exact le_of_not_gt neg

end ScheduledTaylorOperand

/-- Each named slot and each distinct monomial of the remaining
calculation has one ambient operand on the independent chart.
The entire family is fixed before solving for the transverse
coordinate. Source: `05-elimination.tex:254–281,307–332`. -/
structure ScheduledTaylorLeaves (U D : ScheduledPreparedEndpoint source) (ν : FlagExponent D.m)
    (used : Set (Space U.m)) where
  slot : Fin (U.d + 1) → Fin (D.d + 1)
  power : Space U.m → Space D.m
  moderate : ∀ γ ∈ used, exponentOfCoordinates D.m (power γ) < 0 →
    D.SourceModerate (-(power γ)) (exponentCoordinates D.m ν)

namespace ScheduledTaylorLeaves

variable {U : ScheduledPreparedEndpoint source} {used : Set (Space U.m)}
  (L : ScheduledTaylorLeaves U D ν used)

abbrev Index (U : ScheduledPreparedEndpoint source) (used : Set (Space U.m)) :=
  Fin (U.d+1) ⊕ ↥used

def operand : Index U used → ScheduledTaylorOperand D ν
  | .inl j => .slot D ν (L.slot j)
  | .inr γ => (ScheduledTaylorOperand.power D ν (L.power γ) (L.moderate γ γ.property)).choose

theorem slot_read (i : Fin (U.d+1)) :
    (L.operand (.inl i)).target = (D.slots (L.slot i)).value := rfl

theorem power_read (γ : ↥used) :
    (L.operand (.inr γ)).target = monomialValue D.field (L.power γ) :=
  (ScheduledTaylorOperand.power D ν _ (L.moderate γ γ.property)).choose_spec.1

theorem safe (i : Index U used) : ∀ γ ∈ (L.operand i).base.Monomials,
    0 ≤ exponentOfCoordinates D.m γ := by
  cases i with
  | inl j => exact fun γ h => (notMem_empty _ h).elim
  | inr γ => exact (ScheduledTaylorOperand.power D ν _ (L.moderate γ γ.property)).choose_spec.2

#print axioms safe

#print axioms slot_read
#print axioms power_read

end ScheduledTaylorLeaves

#print axioms ScheduledTaylorOperand.slot
#print axioms ScheduledTaylorOperand.power

end Hilbert16.CleanRoom.Route
