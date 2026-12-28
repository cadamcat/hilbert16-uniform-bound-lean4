import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayState
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTail
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Root
/-! # The finite monomial occurrences in a selected suffix -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledReplayTail

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

theorem finite_powers (i : Instruction) : (powers i).Finite := by
  cases i with
  | absorb f => exact (finite_monomials f).image _
  | _ => exact finite_empty

/-- Only powers used after the specified equation are read on
the solved center chart. The indices are the actual independent
scale coordinates of the instructions.
Source: `05-elimination.tex:264–281,283–317`. -/
def inventory (E : ScheduledPreparedEndpoint source)
    (p : ScheduledPreparedPosition source (E.n+E.k)) (l : ℕ) : Set (Space l) :=
  {γ | ∃ q ∈ E.path, p.before.path.length < q.before.path.length ∧
    (⟨l, γ⟩ : Σ l, Space l) ∈ powers q.instruction}

theorem finite_inventory (E : ScheduledPreparedEndpoint source)
    (p : ScheduledPreparedPosition source (E.n+E.k)) (l : ℕ) : (inventory E p l).Finite := by
  have all := E.path.finite_toSet.biUnion fun q _ => finite_powers q.instruction
  have inj : Function.Injective (Sigma.mk l : Space l → Σ l, Space l) := by
    intro x y h
    exact eq_of_heq (Sigma.mk.inj h).2
  refine (all.preimage inj.injOn).subset ?_
  rintro γ ⟨q, hq, _, mem⟩
  exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, mem⟩⟩

theorem covers_inventory (E : ScheduledPreparedEndpoint source)
    (p q : ScheduledPreparedPosition source (E.n+E.k)) (hq : q ∈ E.path)
    (after : p.before.path.length < q.before.path.length) :
    listedInstruction (inventory E p) q.instruction := by
  have cover : ∀ l γ, (⟨l, γ⟩ : Σ l, Space l) ∈ powers q.instruction → γ ∈ inventory E p l :=
    fun l γ h => ⟨q, hq, after, h⟩
  generalize q.instruction = i at cover ⊢
  cases i with
  | absorb f => exact fun γ h => cover _ γ ⟨γ, h, rfl⟩
  | _ => exact True.intro

#print axioms finite_powers
#print axioms finite_inventory
#print axioms covers_inventory

end Hilbert16.CleanRoom.Route.ScheduledReplayTail
