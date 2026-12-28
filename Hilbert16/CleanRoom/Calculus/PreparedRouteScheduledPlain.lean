import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Extensions that add no negative monomial occurrences -/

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
namespace ScheduledReplayTail

def powers : Instruction → Set (Σ l, Space l)
  | .absorb f => Sigma.mk _ '' f.Monomials
  | _ => ∅

def Nonnegative (i : Instruction) : Prop :=
  ∀ l (γ : Space l), (⟨l, γ⟩ : Σ l, Space l) ∈ powers i → 0 ≤ exponentOfCoordinates l γ

theorem Nonnegative.store {a b d l : ℕ} (f : PacketFormula a b l d)
    (ok : ∀ γ ∈ f.Monomials, 0 ≤ exponentOfCoordinates l γ) : Nonnegative (.absorb f) := by
  rintro r δ ⟨γ, h, eq⟩
  cases eq
  exact ok γ h

theorem Nonnegative.empty {i : Instruction} (none : powers i = ∅) : Nonnegative i := by
  intro l γ h
  rw [none] at h
  exact (notMem_empty _ h).elim

end ScheduledReplayTail

open ScheduledReplayTail

/-- The extension preserves the positions, maps and selections of
the earlier calculation. Every new instruction uses only monomials
of nonnegative order.
Source: `05-elimination.tex:233–269,283–317,436–461`. -/
structure PlainExtension (D E : ScheduledPreparedEndpoint source)
    (f : Space (E.n+E.k) → Space (D.n+D.k)) (s : ℕ → ℕ) (hs : StrictMono s) : Prop where
  prior : ∀ p ∈ D.path, (⟨p.before, p.instruction, p.input ∘ f,
    p.index ∘ s, p.strict.comp hs⟩ : ScheduledPreparedPosition source (E.n+E.k)) ∈ E.path
  costs : ∀ p ∈ E.path, Nonnegative p.instruction ∨
    ∃ q ∈ D.path, q.before = p.before ∧ q.instruction = p.instruction

namespace PlainExtension

variable {J : ScheduledPreparedEndpoint source}
  {f : Space (E.n+E.k) → Space (D.n+D.k)} {g : Space (J.n+J.k) → Space (E.n+E.k)}
  {s t : ℕ → ℕ} {hs : StrictMono s} {ht : StrictMono t}

theorem refl (D : ScheduledPreparedEndpoint source) : PlainExtension D D id id strictMono_id :=
  ⟨fun _ h => h, fun p h => Or.inr ⟨p, h, rfl, rfl⟩⟩

theorem append (i : Instruction) (ok : Nonnegative i)
    (shape : E.path = ScheduledPreparedPosition.append D D.path i f s hs) :
    PlainExtension D E f s hs := by
  constructor
  · intro p hp
    rw [shape]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · intro p hp
    rw [shape, ScheduledPreparedPosition.append, List.mem_append] at hp
    rcases hp with earlier | last
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp earlier
      exact Or.inr ⟨q, hq, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp last
      exact Or.inl ok

theorem trans (first : PlainExtension D E f s hs) (next : PlainExtension E J g t ht) :
    PlainExtension D J (f ∘ g) (s ∘ t) (hs.comp ht) := by
  refine ⟨fun p hp => next.prior _ (first.prior p hp), ?_⟩
  intro p hp
  rcases next.costs p hp with good | ⟨q, hq, before, same⟩
  · exact Or.inl good
  rcases first.costs q hq with good | ⟨r, hr, left, eq⟩
  · exact Or.inl (same ▸ good)
  exact Or.inr ⟨r, hr, left.trans before, eq.trans same⟩

end PlainExtension

#print axioms ScheduledReplayTail.Nonnegative.store
#print axioms ScheduledReplayTail.Nonnegative.empty
#print axioms PlainExtension.refl
#print axioms PlainExtension.append
#print axioms PlainExtension.trans

end Hilbert16.CleanRoom.Route
