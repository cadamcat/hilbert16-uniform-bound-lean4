import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBudgetOutputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCarried
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedReciprocal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDivisorLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The two kinds of ambient Taylor operands -/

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

/-- Bounded expressions are Taylor expanded as a whole. A
nonnegative-order divisor with moderate inverse is expanded
before taking the reciprocal of its relative unit.
Source: `05-elimination.tex:264–281,283–317`. -/
inductive ScheduledTaylorOperand (D : ScheduledPreparedEndpoint source) (ν : FlagExponent D.m) where
  | bounded (f : PacketFormula (D.d+1) D.n D.m D.k) (valid : Stage.wellFormed D.slots D.anchors f)
      (bound : BoundedNear D.anchors.point D.b (value D.slots f))
  | inverse (γ : Space D.m) (nonnegative : 0 ≤ exponentOfCoordinates D.m γ)
      (moderate : D.SourceModerate γ (exponentCoordinates D.m ν))

namespace ScheduledTaylorOperand

variable (f : ScheduledTaylorOperand D ν)

def base : PacketFormula (D.d+1) D.n D.m D.k :=
  match f with
  | .bounded g _ _ => g
  | .inverse γ _ _ => .monomial γ

def target : Space (D.n+D.k) → ℝ :=
  match f with
  | .bounded g _ _ => value D.slots g
  | .inverse γ _ _ => fun x => (monomialValue D.field γ x)⁻¹

def loss (j : ℕ) : ℕ :=
  match f with
  | .bounded _ _ _ => 0
  | .inverse _ _ h => (h.lowerPower + 1) * (j + 1)

def depth (budget : ℕ) : ℕ :=
  budget + (f.loss budget + f.loss budget) + budget + 1

theorem valid : Stage.wellFormed D.slots D.anchors f.base := by
  cases f with
  | bounded _ ok _ => exact ok
  | inverse => exact True.intro

theorem bounded_base : BoundedNear D.anchors.point D.b (value D.slots f.base) := by
  cases f with
  | bounded _ _ bound => exact bound
  | inverse γ h _ => exact monomial_boundedNear D.field D.anchors γ h

variable (S : ScheduledBatch D.chain v)
  (G : ScheduledRatioGraph S.history.endpoint (S.kept w) ν r) (i : Fin t)

def carried : ScheduledCarried (G.result.d+1) G.result.m :=
  match f with
  | .bounded _ _ _ => .slot (G.slot (S.output i))
  | .inverse γ _ _ => .reciprocal (G.slot (S.output i)) (-(extendScaleCoefficient (S.composite G).oldNode γ))

/-- The receiving expression for each operand is formed on the
actual solved product. Growth at each derivative order uses the
loss announced before the Taylor depth was fixed.
Source: `05-elimination.tex:264–281,283–317,319–332`. -/
theorem estimates (formation : ScheduledPreparedFormationOn source)
    (uncut : D.NoCut) (form : ScheduledRatio r) (strict : 0 < ν)
    (axis : Fin D.n) (center : D.b axis = 0)
    (coordinate : ∀ x ∈ D.field.core.realDomain, (D.slots w).value x = x (Fin.castAdd D.k axis))
    (budget : ℕ) (operand : v i = reverseTaylor (Fin.castAdd D.k axis)
      (f.depth budget) (value D.slots f.base)) :
    let formula : PacketFormula (G.result.d+1) G.result.n G.result.m G.result.k := (f.carried S G i).formula
    let centered := f.target ∘ transverseCenter (Fin.castAdd D.k axis) ∘ (S.composite G).map
    Stage.wellFormed G.result.slots G.result.anchors formula ∧
    ∀ j a, j + a ≤ budget →
      G.result.Compares (S.widthExponent G) j a (value G.result.slots formula) centered ∧
      G.result.Grows (S.widthExponent G) j (f.loss j) centered := by
  cases f with
  | bounded g valid bound =>
    obtain ⟨read⟩ := formation (ScheduledPreparedRawStack.start D.chain) g valid
    refine ⟨trivial, ?_⟩
    intro j a le
    exact S.positive_output G uncut form strict axis coordinate i center read
      (read.positive_of_bound bound) budget budget operand (by omega) (by omega)
  | inverse γ h moderate =>
    refine ⟨(S.corrected_formula G uncut form strict axis coordinate i γ moderate formation
      (Nat.succ_pos _) operand).1, ?_⟩
    intro j a le
    exact S.inverse_output G uncut form strict axis coordinate i center formation γ h moderate budget operand le

#print axioms valid
#print axioms bounded_base
#print axioms estimates

end ScheduledTaylorOperand
end Hilbert16.CleanRoom.Route
