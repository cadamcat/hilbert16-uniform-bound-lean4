import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCarried
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Root
/-! # The comparison data carried along a finite calculation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

theorem finite_monomials {d n m k : ℕ} (f : PacketFormula d n m k) : f.Monomials.Finite := by
  induction f with
  | base | ordinary | const => exact finite_empty
  | monomial => exact finite_singleton _
  | add _ _ h g | mul _ _ h g => exact h.union g
  | deriv _ _ h | freeDeriv _ _ h => exact h
  | analytic _ _ _ _ h => exact finite_iUnion h

namespace ScheduledReplayPair

variable (R : ScheduledReplayPair D E)

/-- The extra ordinary parameters precede the entire center block.
This ensures that the unknowns of each ensuing regular equation
remain the last coordinates of the product.
Source: `05-elimination.tex:233–245,254–269,319–332`. -/
structure Ready (extra : ℕ) (B : ℕ → ℕ) (budget : ℕ) (used : Set (Space D.m)) where
  size : E.n = extra + D.n
  shift : ∀ i, (R.ordinary i).val = extra + i.val
  graph : E.GraphRecipe
  names : R.Names used
  bounds : R.Operands B budget used

/-- A comparison of specified scalar outputs, with a bound on
the growth of the center output. The same condition applies to
physical inputs and record coordinates.
Source: `05-elimination.tex:319–337,384–400`. -/
def Outputs (B : ℕ → ℕ) (budget : ℕ)
    (f : Space (D.n+D.k) → ℝ) (g : Space (E.n+E.k) → ℝ) : Prop :=
  ∀ j a : ℕ, j + a ≤ budget →
    E.Compares R.width j a g (f ∘ R.input) ∧ E.Grows R.width j (B j) (f ∘ R.input)

variable {R} {extra next budget : ℕ} {B : ℕ → ℕ} {used more : Set (Space D.m)}

def Ready.mono (h : R.Ready extra B budget used) (le : next ≤ budget) (sub : more ⊆ used) :
    R.Ready extra B next more :=
  ⟨h.size, h.shift, h.graph,
    ⟨h.names.slot, h.names.agrees, fun γ hγ => h.names.power γ (sub hγ)⟩, h.bounds.mono le sub⟩

theorem Outputs.mono {f : Space (D.n+D.k) → ℝ} {g : Space (E.n+E.k) → ℝ}
    (h : R.Outputs B budget f g) (le : next ≤ budget) : R.Outputs B next f g :=
  fun j a hja => h j a (hja.trans le)

#print axioms Ready.mono
#print axioms Outputs.mono

end ScheduledReplayPair

#print axioms finite_monomials

end Hilbert16.CleanRoom.Route
