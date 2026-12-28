import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.OperandPositions
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The reciprocal factors in the actual replayed formulas -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

namespace PacketFormula

/-- Subexpressions of the finite arithmetic, including those under
independent derivatives and inside analytic operands. -/
def pieces : PacketFormula d n m k → List (PacketFormula d n m k)
  | .base i => [.base i]
  | .ordinary i => [.ordinary i]
  | .const c => [.const c]
  | .monomial γ => [.monomial γ]
  | .add f g => .add f g :: (f.pieces ++ g.pieces)
  | .mul f g => .mul f g :: (f.pieces ++ g.pieces)
  | .deriv j f => .deriv j f :: f.pieces
  | .freeDeriv j f => .freeDeriv j f :: f.pieces
  | .analytic s G U fs =>
      .analytic s G U fs :: (List.ofFn fun i => (fs i).pieces).flatten

/-- The factor on the new chart is used in the formula itself.
The unit one is allowed when no relative correction is needed.
Source: `05-elimination.tex:283–314,451–462`. -/
def usesFactor (f : PacketFormula d n m k) (ν : Space m) (unit : PacketFormula d n m k) : Prop :=
  (.mul unit (.monomial ν)) ∈ f.pieces ∨ (.mul (.monomial ν) unit) ∈ f.pieces ∨
    (unit = .const 1 ∧ .monomial ν ∈ f.pieces)

end PacketFormula

namespace LiftRequest

variable (R : LiftRequest X I L)

/-- A divided expression is a monomial of negative order. Its
replayed reciprocal is the current reciprocal times a unit.
The target factor occurs at the corresponding structural stage
and has the relative differentiated accuracy there.
Source: `05-elimination.tex:283–314,439–493,508–526`. -/
def relativeDivisors (V : Segment X I E) (ρ : ℕ → ℝ) (N : ℕ → ℕ)
    (order accuracy : ℕ) : Prop :=
  ∀ i ≤ C.shape.length, ∀ q ∈ C.interval i,
    let U := q.before
    ∀ f : PacketFormula (U.d + 1) U.n U.m U.k,
      q.instruction = .absorb f →
      ∀ γ : Space U.m, γ ∈ (f.exposed U.instructions).exponents → exponentOfCoordinates U.m γ < 0 →
      ∃ s ∈ V.interval (V.shape.length - C.shape.length + i),
        let W := s.before
        ∃ (g unit : PacketFormula (W.d + 1) W.n W.m W.k)
          (p : CommonInputs U W R.mode.fresh) (ν : Space W.m),
          s.instruction = .absorb g ∧ C.retainsUses V q s ∧ p.retains ∧ HEq ν γ ∧
          g.usesFactor ν unit ∧ Correction W (some unit) ∧
          R.relative V p ρ (N i) order accuracy (U.history.value (.monomial γ)) ν unit

/-- All independent arguments are compared before any subsequent
regular solve, including the equation on its entire ordinary box.
Source: `05-elimination.tex:264–332,439–493`. -/
def argumentComparisons (V : Segment X I E) (ρ : ℕ → ℝ) (N : ℕ → ℕ)
    (order accuracy : ℕ) : Prop :=
  R.operands V ρ N order accuracy ∧
  R.compareCalls V ρ N order accuracy ∧
  R.relativeWidths V ρ N order accuracy ∧
  R.relativeDivisors V ρ N order accuracy ∧
  ∀ i < C.changes.length, ∀ c, C.changes[i]? = some c → c.shape.isSome →
    ∀ (l q d : ℕ) (b : Space l) (v : Space q) (idx : Fin q → Fin (d + 1)),
      D.instructions[C.boundary (i + 1) - 1]? = some (.solve b v idx) →
      ∃ j < V.changes.length,
        V.structuralIndex j + C.shape.length = C.structuralIndex i + V.shape.length ∧
        (∃ h, V.changes[j]? = some h ∧ h.shape.isSome) ∧
        ∃ (l' d' : ℕ) (b' : Space l') (idx' : Fin q → Fin (d'+1)),
          E.instructions[V.boundary (j + 1) - 1]? = some (.solve b' v idx') ∧
          R.ordinaryEquation (D.atStep (C.boundary (i + 1) - 1))
            (E.atStep (V.boundary (j + 1) - 1)) accuracy idx idx'

#print axioms argumentComparisons

end LiftRequest
end Hilbert16.CleanRoom
