import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayState
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Two-sided bounds at the positions using a negative power -/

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

open ScheduledReplayTail

/-- At each actual storage instruction, the bound is on its
own independent inputs and scale coordinates. The width vector
has the same numbered nodes as on the final chart.
Source: `05-elimination.tex:264–281,436–461,495–526`. -/
def ChargedAt (D : ScheduledPreparedEndpoint source) (i : Instruction) {l : ℕ} (β : Space l) : Prop :=
  ∀ γ : Space D.m, (⟨D.m, γ⟩ : Σ l, Space l) ∈ powers i → exponentOfCoordinates D.m γ < 0 →
    ∃ b : Space D.m, HEq b β ∧ D.SourceModerate γ b

def ChargedSince (D : ScheduledPreparedEndpoint source) (start : ℕ) {l : ℕ} (β : Space l) : Prop :=
  ∀ p ∈ D.path, start ≤ p.before.path.length → ChargedAt p.before p.instruction β

variable {l j start : ℕ} {β : Space l} {β' : Space j}

theorem ChargedAt.unchanged {i : Instruction} (empty : powers i = ∅) : ChargedAt D i β := by
  intro γ h
  rw [empty] at h
  exact (notMem_empty _ h).elim

theorem ChargedAt.store {f : PacketFormula (D.d+1) D.n D.m D.k} {b : Space D.m}
    (allowed : ∀ γ ∈ f.Monomials, exponentOfCoordinates D.m γ < 0 → D.SourceModerate γ b) :
    ChargedAt D (.absorb f) b := by
  rintro γ ⟨δ, h, eq⟩ neg
  obtain rfl : δ = γ := eq_of_heq (Sigma.mk.inj eq).2
  exact ⟨b, HEq.rfl, allowed _ h neg⟩

theorem ChargedSince.change (h : ChargedSince D start β) (eq : HEq β β') :
    ChargedSince D start β' := by
  intro p hp le γ hγ neg
  obtain ⟨b, hb, paid⟩ := h p hp le γ hγ neg
  exact ⟨b, hb.trans eq, paid⟩

/-- Transport the earlier bounds through any further instruction
of the same calculation, checking only the new instruction.
Source: `05-elimination.tex:264–281,436–461,649–673`. -/
theorem ChargedSince.append (h : ChargedSince D start β) {i : Instruction}
    {f : Space (E.n+E.k) → Space (D.n+D.k)} {s : ℕ → ℕ} {hs : StrictMono s}
    (shape : E.path = ScheduledPreparedPosition.append D D.path i f s hs)
    (last : ChargedAt D i β) : ChargedSince E start β := by
  intro p hp
  rw [shape, ScheduledPreparedPosition.append, List.mem_append] at hp
  rcases hp with earlier | final
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp earlier
    exact h q hq
  · obtain rfl := List.mem_singleton.mp final
    exact fun _ => last

theorem ChargedSince.plain (h : ChargedSince D start β)
    {f : Space (E.n+E.k) → Space (D.n+D.k)} {s : ℕ → ℕ} {hs : StrictMono s}
    (ext : PlainExtension D E f s hs) : ChargedSince E start β := by
  intro p hp le
  rcases ext.costs p hp with good | ⟨q, hq, before, same⟩
  · intro γ mem neg
    exact (not_lt_of_ge (good _ _ mem) neg).elim
  · rw [← before] at le
    rw [← before, ← same]
    exact h q hq le

#print axioms ChargedSince.plain
#print axioms ChargedAt.unchanged
#print axioms ChargedAt.store
#print axioms ChargedSince.change
#print axioms ChargedSince.append

end Hilbert16.CleanRoom.Route
