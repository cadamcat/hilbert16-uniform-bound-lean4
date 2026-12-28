import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Root
/-! # Evaluation of a chart at an actual prefix -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}
  {p : Position source (E.n + E.k)}

theorem before_earlier (hp : p ∈ E.path) : p.before.Earlier E :=
  Or.inr ⟨p,hp,rfl⟩

theorem indexAt_before (hp : p ∈ E.path) :
    p.before.indexAt E (before_earlier hp) = p.index := by
  have ne := before_ne hp
  let receipt := (before_earlier hp).resolve_left ne
  have eq := E.ordered.unique receipt.choose_spec.1 hp receipt.choose_spec.2
  rw [indexAt, dite_eq_right ne]
  exact congrArg Position.index eq

theorem inputAt_before (hp : p ∈ E.path) :
    p.before.inputAt E (before_earlier hp) = p.input := by
  have ne := before_ne hp
  have recover (q : Position source (E.n + E.k)) (hq : q ∈ E.path)
      (matching : q.before = p.before) :
      (matching ▸ q.input : Space (E.n + E.k) → Space (p.before.n + p.before.k)) = p.input := by
    have eq := E.ordered.unique hq hp matching
    subst q
    rfl
  unfold inputAt
  split
  · contradiction
  · exact recover _ ((before_earlier hp).resolve_left ne).choose_spec.1 _

theorem last_position {D : Endpoint source} {i : Instruction}
    {f : Space (E.n + E.k) → Space (D.n + D.k)} {s : ℕ → ℕ}
    (path : E.path = Position.append D D.path i f s) :
    (⟨D,i,f,s⟩ : Position source (E.n + E.k)) ∈ E.path := by
  rw [path]
  exact List.mem_append_right _ (List.mem_singleton_self _)

theorem at_last_step {D : Endpoint source} {i : Instruction}
    {f : Space (E.n + E.k) → Space (D.n + D.k)} {s : ℕ → ℕ}
    (path : E.path = Position.append D D.path i f s) :
    ∃ h : D.Earlier E, D.inputAt E h = f ∧ D.indexAt E h = s := by
  have mem := last_position path
  exact ⟨before_earlier mem, inputAt_before mem, indexAt_before mem⟩

#print axioms at_last_step

end Hilbert16.CleanRoom.Endpoint
