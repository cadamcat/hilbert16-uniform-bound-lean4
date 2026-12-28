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
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedSupport
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.UnusedFree
import Hilbert16.CleanRoom.UnusedGraph
import Hilbert16.CleanRoom.UnusedMonomials
import Hilbert16.CleanRoom.UnusedNames
import Hilbert16.CleanRoom.UnusedScales
import Hilbert16.CleanRoom.UnusedTransport
/-! # Independence along the full retested history

The old stores use only the retained exponent support. The starting
frame, ordinary changes and implicit branches preserve independence
of each extra free input, as do selections and corrections of the
reference sequence.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:138–155,254–269,387–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {kept : Set (Fin k)} {S : Set ℕ}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

theorem Position.support_append {N : ℕ} {E : Endpoint source}
    {ps : List (Position source (E.n + E.k))} {i : Instruction}
    {f : Space N → Space (E.n + E.k)} {s : ℕ → ℕ}
    (h : ∀ p ∈ Position.append E ps i f s, p.instruction.supportedBy S) :
    (∀ p ∈ ps, p.instruction.supportedBy S) ∧ i.supportedBy S := by
  constructor
  · intro p hp
    exact h ⟨p.before, p.instruction, p.input ∘ f, p.index ∘ s⟩
      (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  exact h ⟨E, i, f, s⟩ (List.mem_append_right _ List.mem_cons_self)

theorem StageChain.unused {free : Fin k₀ ↪o Fin k} (H : StageChain source free Y B)
    (original : range free ⊆ kept) (closed : ClosedRows F S kept)
    (support : ∀ p ∈ H.path, p.instruction.supportedBy S) :
    UnusedInputs Y kept := by
  induction H with
  | start O h => exact O.unused (h ▸ original)
  | absorb H r f adm ok pos can ih =>
    simp only [path] at support
    obtain ⟨prev, last⟩ := Position.support_append support
    exact (ih prev).store closed H.endpoint.history f last adm ok pos can
  | move H M ok points ih =>
    simp only [path] at support
    exact (ih (Position.support_append support).1).move M ok
  | @implicit _ _ _ _ _ _ Y B H idx r reg ok s strict along ih =>
    simp only [path] at support
    exact (ih (Position.support_append support).1).solve
      ((Stage.solveWithRaws Y B idx r reg).get ok)
  | adjust _ _ _ _ _ ih | subsequence _ _ _ ih =>
    simp only [path] at support
    exact ih (Position.support_append support).1
  | narrow _ U W h _ ih =>
    simp only [path] at support
    obtain ⟨slots, bg⟩ := ih (Position.support_append support).1
    exact ⟨fun i x hx y hy => slots i x ((h.choose 0).2.2.2 hx) y ((h.choose 0).2.2.2 hy),
      fun i dep x hx y hy => bg i dep x ((h.choose 0).2.2.2 hx) y ((h.choose 0).2.2.2 hy)⟩

/-- A property of every instruction restricts to the preceding list
and the new last instruction. -/
theorem Position.instructions_append {N : ℕ} {E : Endpoint source}
    {ps : List (Position source (E.n + E.k))} {i : Instruction}
    {f : Space N → Space (E.n + E.k)} {s : ℕ → ℕ} {Q : Instruction → Prop}
    (h : ∀ p ∈ Position.append E ps i f s, Q p.instruction) :
    (∀ p ∈ ps, Q p.instruction) ∧ Q i := by
  constructor
  · intro p hp
    exact h ⟨p.before,p.instruction,p.input ∘ f,p.index ∘ s⟩
      (List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
  exact h ⟨E,i,f,s⟩ (List.mem_append_right _ List.mem_cons_self)

/-- The selected stored names and the backgrounds remain independent
of the added free variables along the actual history. -/
theorem StageChain.unusedNames {free : Fin k₀ ↪o Fin k} (H : StageChain source free Y B)
    {names : Set ℕ} (original : range free ⊆ kept) (closed : ClosedRows F S kept)
    (support : ∀ p ∈ H.path, p.instruction.retainedUse names S) :
    UnusedInputsOn Y kept names := by
  induction H with
  | start O h => exact (O.unused (h ▸ original)).on
  | absorb H r f adm ok pos can ih =>
    simp only [path] at support
    obtain ⟨prev,last⟩ := Position.instructions_append support
    exact (ih prev).store closed H.endpoint.history f last adm ok pos can
  | move H M ok points ih =>
    simp only [path] at support
    exact (ih (Position.instructions_append support).1).move M ok
  | @implicit _ _ _ _ _ _ Y B H idx r reg ok s strict along ih =>
    simp only [path] at support
    obtain ⟨prev,last⟩ := Position.instructions_append support
    exact (ih prev).solve ((Stage.solveWithRaws Y B idx r reg).get ok) last
  | adjust _ _ _ _ _ ih | subsequence _ _ _ ih =>
    simp only [path] at support
    exact ih (Position.instructions_append support).1
  | narrow _ U W h _ ih =>
    simp only [path] at support
    obtain ⟨slots,bg⟩ := ih (Position.instructions_append support).1
    exact ⟨fun i hi x hx y hy => slots i hi x ((h.choose 0).2.2.2 hx) y ((h.choose 0).2.2.2 hy),
      fun i dep x hx y hy => bg i dep x ((h.choose 0).2.2.2 hx) y ((h.choose 0).2.2.2 hy)⟩

theorem Retention.Starts.unused {X I : Endpoint source} {p : Retention X I} {s : ℕ → ℕ}
    (h : p.Starts s) : UnusedInputsOn I.slots (range p.free) (retainedNames p.slot) := by
  rcases h with ⟨rfl, ep, _⟩ | ⟨chron, _⟩
  · obtain rfl := eq_of_heq ep
    have eq {x y : Space (X.n + X.k)} (hxy : FreePair (range (Retention.identity X).free) x y) :
        x = y := by
      funext i
      exact Fin.addCases hxy.ordinary (fun t => hxy.free t ⟨t, rfl⟩) i
    exact ⟨fun _ _ _ _ _ _ hxy => congrArg _ (eq hxy), fun i _ _ _ _ _ hxy =>
      congrArg (fun z => (X.slots 0).core.realBackgroundFunction z i) (eq hxy)⟩
  have original : range I.history.oldFree ⊆ range p.free :=
    fun _ ⟨u,hu⟩ => ⟨X.oldFree u,(p.oldFree u).trans hu⟩
  rcases chron.2.2 with plain | embedded
  · exact (I.history.chain.unused original p.closed_rows
      (show p.chronological s from ⟨chron.1,chron.2.1,plain⟩).supported).on
  · exact I.history.chain.unusedNames original p.closed_rows embedded.retainedUse

#print axioms StageChain.unusedNames

#print axioms StageChain.unused
#print axioms Retention.Starts.unused

end Hilbert16.CleanRoom
