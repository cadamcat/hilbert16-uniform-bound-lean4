import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestDeterminations
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Replay of a finite sequence of real restrictions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {m k : ℕ} {F : FlagSignature m k} {free : Fin k₀ ↪o Fin k}

/-- Every operation recorded in the given history is a real product restriction. -/
def StageChain.OnlyRestrictions :
    {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d + 1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    StageChain source free Y B → Prop
  | _, _, _, _, _, _, .start _ _ => True
  | _, _, _, _, _, _, .narrow H _ _ _ _ => H.OnlyRestrictions
  | _, _, _, _, _, _, _ => False

private theorem Retention.transport_primitive_left {E E' J : Endpoint source} (eq : E = E')
    (p : Retention E J) {s : ℕ → ℕ} (h : p.Primitive s) :
    let g : Retention E' J := eq ▸ p
    g.Primitive s ∧ HEq p.node g.node ∧ HEq p.free g.free := by
  subst E'
  exact ⟨h, HEq.rfl, HEq.rfl⟩

private theorem StageChain.replay_restrictions
    {Tag : Type} {n d : ℕ} {b : Space n}
    {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
    (H : StageChain source free Y B) (restrictions : H.OnlyRestrictions)
    {J : Endpoint source} (p : Retention H.endpoint.first J) (sub : ℕ → ℕ)
    (initial : p.Primitive sub) :
    Reached source fun D => D.first = J ∧ ∃ (out : Retention H.endpoint D) (anchors : ℕ → ℕ),
      out.sameInsertion p ∧ out.chronological anchors ∧
      ∀ a, out.project (D.anchors.point a) = H.endpoint.anchors.point (anchors a) := by
  induction H generalizing J sub with
  | start origin identifies =>
    obtain ⟨N, late⟩ := eventually_atTop.mp initial.2.2.2.1.2.1
    let choose (a : ℕ) := a + N
    have grows : StrictMono choose := fun a d h => Nat.add_lt_add_right h N
    let D := J.selectAnchors choose grows
    have chronology := p.chronological_initialSelect grows initial
    refine D.reached _ ⟨(J.first_selectAnchors choose grows).trans (retest_starting_chart p initial).1,
      p.selectRefined grows, sub ∘ choose, ⟨HEq.rfl, HEq.rfl, initial.2.2.1, rfl⟩, chronology, ?_⟩
    exact fun a => late _ (Nat.le_add_left N a)
  | absorb => exact False.elim restrictions
  | move => exact False.elim restrictions
  | implicit => exact False.elim restrictions
  | adjust => exact False.elim restrictions
  | subsequence => exact False.elim restrictions
  | narrow H U W cut oldAnchors ih =>
    have first := H.endpoint.first_narrowTo U W cut oldAnchors
    let q : Retention H.endpoint.first J := first ▸ p
    obtain ⟨start, node, free⟩ := Retention.transport_primitive_left first p initial
    obtain ⟨Tag, m', k', n', d', F', b', Y', B', H', base, retained, anchors, insertion, same, hit⟩ :=
      ih restrictions q sub start
    let D := H'.endpoint
    obtain ⟨V, W', refinedCut, refined, out, kept, chronology, hit'⟩ :=
      retained.replay_narrow same cut oldAnchors hit
    let final := D.narrowTo V W' refinedCut refined
    refine final.reached _ ⟨(D.first_narrowTo V W' refinedCut refined).trans base, out, anchors,
      ⟨node.trans (insertion.1.trans kept.1), free.trans (insertion.2.1.trans kept.2.1),
        initial.2.2.1, ?_⟩, chronology, hit'⟩
    change J.n - (H.endpoint.narrowTo U W cut oldAnchors).first.n = D.n - H.endpoint.n
    rw [first]
    exact insertion.2.2.2

/-- Retest any finite sequence of real restrictions. Select a cofinal set of exact matches
once before the first cut. Each restriction keeps that clock and the same ordinary
projection. Source: `04-calculus.tex:34–42,1107–1137`, `05-elimination.tex:35–48,254–269`. -/
theorem retestFiniteRecipeDetermined_of_restrictions
    {Tag : Type} {n d : ℕ} {b : Space n}
    {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
    (H : StageChain source free Y B) (restrictions : H.OnlyRestrictions)
    {J : Endpoint source} (p : Retention H.endpoint.first J) (sub : ℕ → ℕ) :
    RetestFiniteRecipeDetermined H.endpoint J p sub := by
  intro matched _
  obtain ⟨Tag, m', k', n', d', F', b', Y', B', H', first, out, anchors, insertion, chronology, _⟩ :=
    H.replay_restrictions restrictions p sub matched.1
  exact ⟨matched.1.receipt, H'.endpoint.reached _ ⟨first, out, anchors, insertion, chronology⟩⟩

#print axioms retestFiniteRecipeDetermined_of_restrictions

end Hilbert16.CleanRoom
