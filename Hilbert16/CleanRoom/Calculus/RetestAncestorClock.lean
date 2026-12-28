import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # The original clock of each retested ancestor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem Position.append_clock {E : Endpoint source} {l : ℕ}
    {path : List (Position source (E.n + E.k))} {action : Instruction}
    {input : Space l → Space (E.n + E.k)} {index : ℕ → ℕ} (strict : StrictMono index)
    (old : ∀ p ∈ path, StrictMono p.index ∧ p.before.index ∘ p.index = E.index) :
    ∀ q ∈ Position.append E path action input index,
      StrictMono q.index ∧ q.before.index ∘ q.index = E.index ∘ index := by
  intro q hq
  rcases List.mem_append.mp hq with prior | last
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp prior
    obtain ⟨mono, clock⟩ := old p hp
    exact ⟨mono.comp strict, funext fun a => congrFun clock (index a)⟩
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨strict, rfl⟩

/-- Composing an ancestor's calculated suffix clock with its original sequence index
recovers the final stage's actual index. Each suffix clock is strictly increasing.
Source: `05-elimination.tex:43–58,254–269`. -/
theorem StageChain.path_clock {m k : ℕ} {F : FlagSignature m k} {free : Fin k₀ ↪o Fin k}
    {Tag : Type} {n d : ℕ} {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} (H : StageChain source free Y B) :
    ∀ p ∈ H.path, StrictMono p.index ∧ p.before.index ∘ p.index = H.index := by
  induction H with
  | start =>
    intro p hp
    simp [StageChain.path] at hp
  | absorb H ready f admitted ok pos can ih =>
    exact Position.append_clock (fun _ _ lt => Nat.add_lt_add_right lt _) ih
  | move H M ok points ih => exact Position.append_clock strictMono_id ih
  | implicit H slots ready reg ok seq strict along ih => exact Position.append_clock strict ih
  | adjust H offset small fixed ok ih => exact Position.append_clock strictMono_id ih
  | narrow H U W cut inside ih => exact Position.append_clock strictMono_id ih
  | subsequence H seq strict ih => exact Position.append_clock strict ih

/-- The clock of any actual chronological ancestor reads the same original selection.
Source: `05-elimination.tex:43–58,254–269`. -/
theorem Endpoint.ancestor_clock {E D : Endpoint source} (earlier : E.Earlier D) :
    StrictMono (E.indexAt D earlier) ∧ E.index ∘ E.indexAt D earlier = D.index := by
  classical
  unfold Endpoint.indexAt
  split
  · next equal =>
    subst D
    exact ⟨strictMono_id, rfl⟩
  · next distinct =>
    let p := (earlier.resolve_left distinct).choose
    have chosen := (earlier.resolve_left distinct).choose_spec
    have clock := D.history.chain.path_clock p chosen.1
    exact ⟨clock.1, (congrArg (fun Q => Q.index ∘ p.index) chosen.2.symm).trans clock.2⟩

#print axioms StageChain.path_clock
#print axioms Endpoint.ancestor_clock

end Hilbert16.CleanRoom
