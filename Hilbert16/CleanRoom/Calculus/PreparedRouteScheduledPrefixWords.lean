import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonWords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
/-! # One radius and one selection for the derivative words of all prefixes -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)

/-- An open component serving every derivative of all retained
expressions, scales and physical outputs at a stage. -/
def WordRoom (a : ℕ) (r : ℝ) : Prop :=
  (ball (D.anchors.point a) r ∩ frozenSlice D.oldFree D.anchors.point a ⊆ p.component a) ∧
  ∀ x ∈ p.component a,
    (∀ φ, p.AllWords x (value D.slots (p.raise φ)) (value E.slots φ)) ∧
    (∀ i, p.AllWords x (fun y => D.field.scale y (p.node i)) (fun y => E.field.scale y i)) ∧
    ∀ j, p.AllWords x (fun y => D.chain.rootMap.map y j) (fun y => E.chain.rootMap.map y j)

theorem wordRoom {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop} (same : p.SameStage sub compare)
    (old : E.NoCut) (new : D.NoCut) : ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, p.WordRoom a r := by
  obtain ⟨r, hr, room⟩ := p.component_room same old new
  exact ⟨r, hr, room.and (p.current_words same)⟩

variable {p} in
theorem WordRoom.mono {a : ℕ} {r s : ℝ} (room : p.WordRoom a r) (le : s ≤ r) :
    p.WordRoom a s :=
  ⟨fun _ h => room.1 ⟨ball_subset_ball le h.1, h.2⟩, room.2⟩

variable {sub : ℕ → ℕ} {compare : SlotComparison source}
  {U : ScheduledPreparedPosition source (E.n + E.k)} {V : ScheduledPreparedPosition source (D.n + D.k)}

/-- Fix the same insertion at this position before reading the
selected derivative words. The prefix uses its own anchored inputs,
and its suffix is differentiated at the final independent inputs.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,410–435`. -/
def PositionWords (sub : ℕ → ℕ) (compare : SlotComparison source) (N : ℕ) (r : ℝ)
    (U : ScheduledPreparedPosition source (E.n + E.k))
    (V : ScheduledPreparedPosition source (D.n + D.k)) : Prop :=
  ∃ (g : ScheduledPreparedRetention U.before V.before) (s : ℕ → ℕ),
    g.SameStage s (compare _ _ g) ∧ p.sameInsertion g ∧ g.step U.instruction V.instruction ∧
    g.EarlierPairs s ∧ ∀ a ≥ N, s (V.index a) = U.index (sub a) ∧ g.WordRoom (V.index a) r ∧
      ∀ x ∈ p.component a, ∀ j,
        p.AllWords x (fun y => g.project (V.input y) j) (fun y => U.input y j)

variable {p} in
theorem PositionWords.mono {N M : ℕ} {r t : ℝ} (h : p.PositionWords sub compare N r U V)
    (late : N ≤ M) (small : t ≤ r) : p.PositionWords sub compare M t U V := by
  obtain ⟨g, s, matched, ins, step, deep, read⟩ := h
  refine ⟨g, s, matched, ins, step, deep, fun a ha => ?_⟩
  have data := read a (late.trans ha)
  exact ⟨data.1, data.2.1.mono small, data.2.2⟩

variable {p} in
theorem PositionMatch.words (h : p.PositionMatch sub U V compare)
    (paired : p.Chronological sub compare) (uncut : E.NoCut)
    (old : U ∈ E.path) (new : V ∈ D.path) :
    ∃ (N : ℕ) (r : ℝ), 0 < r ∧ p.PositionWords sub compare N r U V := by
  obtain ⟨g, s, matched, ins, step, timing, deep, maps⟩ := h
  obtain ⟨r, hr, reads⟩ := g.wordRoom matched (E.chain.earlier_uncut uncut U old)
    (D.chain.earlier_uncut (paired.noCut uncut) V new)
  have tail := timing.and ((V.strict.tendsto_atTop.eventually reads).and
    (p.suffix_words paired.1 old new g maps))
  obtain ⟨N, all⟩ := eventually_atTop.mp tail
  exact ⟨N, r, hr, g, s, matched, ins, step, deep, all⟩

private theorem list_words
    {ps : List (ScheduledPreparedPosition source (E.n + E.k))}
    {qs : List (ScheduledPreparedPosition source (D.n + D.k))}
    (paired : p.Chronological sub compare) (uncut : E.NoCut)
    (pairs : List.Forall₂ (fun old new => p.PositionMatch sub old new compare) ps qs)
    (old : ∀ i ∈ ps, i ∈ E.path) (new : ∀ j ∈ qs, j ∈ D.path) :
    ∃ (N : ℕ) (r : ℝ), 0 < r ∧ List.Forall₂ (p.PositionWords sub compare N r) ps qs := by
  induction pairs with
  | nil => exact ⟨0, 1, one_pos, List.Forall₂.nil⟩
  | @cons i j is js pair _ ih =>
    obtain ⟨N, r, hr, head⟩ := pair.words paired uncut (old i List.mem_cons_self) (new j List.mem_cons_self)
    obtain ⟨M, t, ht, tail⟩ := ih (fun x hx => old x (List.mem_cons_of_mem _ hx))
      (fun x hx => new x (List.mem_cons_of_mem _ hx))
    refine ⟨max N M, min r t, lt_min hr ht,
      List.Forall₂.cons (head.mono (le_max_left _ _) (min_le_left _ _)) ?_⟩
    exact tail.imp fun _ _ h => h.mono (le_max_right _ _) (min_le_right _ _)

/-- The selected components, radius, index threshold and all prefix
embeddings work together before any derivative order is requested.
The one possible initial selection is the selection of the retested
primitive.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,410–435`. -/
theorem chronological_words (paired : p.Chronological sub compare) (uncut : E.NoCut) :
    ∃ (skip N : ℕ) (r : ℝ), skip ≤ 1 ∧ (skip = 1 → D.instructions[0]? = some .select) ∧
      0 < r ∧ (∀ a ≥ N, p.WordRoom a r) ∧
        List.Forall₂ (p.PositionWords sub compare N r) E.path (D.path.drop skip) := by
  obtain ⟨s, hs, select, pairs⟩ := paired.2.2
  obtain ⟨N, r, hr, earlier⟩ := p.list_words paired uncut pairs (fun _ h => h)
    (fun _ h => List.mem_of_mem_drop h)
  obtain ⟨t, ht, current⟩ := p.wordRoom paired.1 uncut (paired.noCut uncut)
  obtain ⟨M, late⟩ := eventually_atTop.mp current
  exact ⟨s, max N M, min r t, hs, select, lt_min hr ht,
    fun a ha => (late a ((le_max_right _ _).trans ha)).mono (min_le_right _ _),
    earlier.imp fun _ _ h => h.mono (le_max_left _ _) (min_le_left _ _)⟩

#print axioms wordRoom
#print axioms PositionMatch.words
#print axioms chronological_words

end Hilbert16.CleanRoom.ScheduledPreparedRetention
