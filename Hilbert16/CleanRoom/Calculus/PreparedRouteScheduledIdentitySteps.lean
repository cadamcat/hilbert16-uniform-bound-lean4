import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestIdentity
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.FlagSequences.ExponentTransport
/-! # Each recorded instruction retains its own input names -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}


open Hilbert16.FlagSequences

namespace ScheduledPreparedRetention

private theorem fixed_formula {E : ScheduledPreparedEndpoint source}
    (f : PacketFormula (E.d+1) E.n E.m E.k) : (identity E).raise f = f := by
  have eq : extendScaleCoefficient (identity E).node = id := by
    funext x i
    exact extendScaleCoefficient_old (identity E).node x i
  rw [raise, eq]
  change f.map id id id id = f
  induction f <;> simp_all [PacketFormula.map]

private theorem more {N : ℕ} {E : ScheduledPreparedEndpoint source} {i : Instruction}
    {f : Space N → Space (E.n+E.k)} {s : ℕ → ℕ} {hs : StrictMono s}
    (prev : ∀ p ∈ E.path, (identity p.before).step p.instruction p.instruction)
    (last : (identity E).step i i) :
    ∀ p ∈ ScheduledPreparedPosition.append E E.path i f s hs,
      (identity p.before).step p.instruction p.instruction := by
  intro p hp
  rcases List.mem_append.mp hp with old | new
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp old
    exact prev q hq
  · obtain rfl := List.mem_singleton.mp new
    exact last

theorem identity_steps (H : ScheduledPreparedChain source free Y B) :
    ∀ p ∈ H.path, (identity p.before).step p.instruction p.instruction := by
  induction H with
  | start | startRetested => intro p hp; exact (List.not_mem_nil hp).elim
  | absorb H f _ _ _ ih =>
    rw [ScheduledPreparedChain.path]
    refine more (E := H.endpoint) ih (Or.inl ⟨f, rfl, ?_⟩)
    exact congrArg Instruction.absorb (fixed_formula (E := H.endpoint) f).symm
  | move H M _ ih =>
    rw [ScheduledPreparedChain.path]
    refine more (E := H.endpoint) ih ?_
    cases M with
    | affine b c L =>
      exact Or.inr (Or.inl ⟨c, L, c, L, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
        fun j hj => (hj ⟨j, rfl⟩).elim⟩)
    | passive _ r _ _ => exact Or.inr (Or.inr (Or.inl ⟨_, r, rfl, rfl⟩))
    | «section» => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩)))
  | narrow H U W _ _ ih =>
    rw [ScheduledPreparedChain.path]
    refine more (E := H.endpoint) ih ?_
    right; right; right; right; right; left
    exact ⟨U, W, U, W, rfl, rfl, fun _ hx => hx, fun _ hx => hx⟩
  | implicit H idx _ _ _ ih =>
    rw [ScheduledPreparedChain.path]
    refine more (E := H.endpoint) ih ?_
    right; right; right; right; left
    exact ⟨_, _, _, _, _, _, idx, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | adjust H _ _ _ _ ih =>
    rw [ScheduledPreparedChain.path]
    refine more (E := H.endpoint) ih ?_
    right; right; right; right; right; right; right
    exact ⟨rfl, rfl⟩
  | subsequence H _ _ ih =>
    rw [ScheduledPreparedChain.path]
    refine more (E := H.endpoint) ih ?_
    right; right; right; right; right; right; left
    exact ⟨rfl, rfl⟩

#print axioms identity_steps

end ScheduledPreparedRetention
end Hilbert16.CleanRoom
