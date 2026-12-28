import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionNumber
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixSelect
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSelectedCopy
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # Matching nested earlier positions after reselection -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {sub t : ℕ → ℕ} {C : PacketRegimeWitness (D.slots 0).core}
  (J : ScheduledPreparedChain source D.oldFree D.slots C) (chart : J.rootMap = D.chain.rootMap)


open ScheduledPreparedPosition Route.ScheduledPositions

theorem combine_lists {X Y Z : Type*} {r : X → Y → Prop} {s : Y → Z → Prop} {q : X → Z → Prop}
    {xs : List X} {ys : List Y} {zs : List Z} (one : List.Forall₂ r xs ys)
    (two : List.Forall₂ s ys zs)
    (step : ∀ (i : ℕ) a b c, xs[i]? = some a → ys[i]? = some b → r a b → s b c → q a c) :
    List.Forall₂ q xs zs := by
  induction one generalizing zs with
  | nil => cases two; exact List.Forall₂.nil
  | cons h _ ih =>
    cases two with
    | cons h' tail =>
      exact List.Forall₂.cons (step 0 _ _ _ rfl rfl h h')
        (ih tail fun i a b c ha hb => step (i+1) a b c ha hb)

private theorem skip_eq {skip : ℕ} (bound : skip ≤ 1) (selected : skip = 1 → D.instructions[0]? = some .select)
    {r : ScheduledPreparedPosition source (E.n+E.k) → ScheduledPreparedPosition source (D.n+D.k) → Prop}
    (pairs : List.Forall₂ r E.path (D.path.drop skip)) : D.path.length = skip + E.path.length := by
  have large : skip ≤ D.path.length := by
    by_contra! h
    have empty := List.length_eq_zero_iff.mp (show D.path.length = 0 by omega)
    have first := selected (by omega)
    simp [ScheduledPreparedEndpoint.instructions, empty] at first
  have eq := pairs.length_eq
  rw [List.length_drop] at eq
  omega

variable {p J chart}

theorem reselect_depth {n skip : ℕ} (prior : prefixDepth source n E D p sub)
    (size : D.path.length = skip + E.path.length) (ht : StrictMono t)
    (points : C.point = D.anchors.point ∘ t)
    (copy : selectionDepth source skip n (D.n+D.k) t D.path J.path)
    (chart : J.rootMap = D.chain.rootMap) :
    prefixDepth source n E J.endpoint (p.selectedCopy J chart) (sub ∘ t) := by
  induction n generalizing E D p sub t C J with
  | zero => exact True.intro
  | succ n ih =>
    rw [prefixDepth] at prior ⊢
    rw [selectionDepth] at copy
    obtain ⟨sk, bound, selected, matched⟩ := prior
    have eq := skip_eq (D := D) (E := E) bound selected matched
    have eqsk : sk = skip := by omega
    subst sk
    refine ⟨1, le_rfl, fun _ => copy.1, combine_lists matched copy.2 ?_⟩
    intro i I K L old new a c
    have len : K.before.path.length = skip + I.before.path.length := by
      rw [List.getElem?_drop] at new
      rw [index (E := D) new, index (E := E) old]
    obtain ⟨C', G, rfl, pts, same, clock, child⟩ := c
    obtain ⟨g, seq, stage, insert, instruction, timing, tree, inputs⟩ := a
    have current := g.sameStage_selectedCopy G same stage (K.strict.comp ht) pts clock
    refine ⟨g.selectedCopy G same, seq ∘ K.index ∘ t,
      ⟨current.strict, current.anchors, current.clock, current.common, fun _ => True.intro⟩,
      ⟨insert.1, insert.2.1, insert.2.2.1, insert.2.2.2⟩, instruction,
      ht.tendsto_atTop.eventually timing, ih tree len (K.strict.comp ht) pts child same, ?_⟩
    change ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (C.point a), g.project (K.input x) = I.input (p.project x)
    rw [points]
    exact ht.tendsto_atTop.eventually inputs

theorem EarlierPairs.reselect {skip : ℕ} (prior : p.EarlierPairs sub)
    (size : D.path.length = skip + E.path.length) (ht : StrictMono t)
    (points : C.point = D.anchors.point ∘ t)
    (copy : allSelected source skip (D.n+D.k) t D.path J.path)
    (chart : J.rootMap = D.chain.rootMap) :
    (p.selectedCopy J chart).EarlierPairs (sub ∘ t) :=
  fun n => reselect_depth (prior n) size ht points (copy n) chart

#print axioms reselect_depth
#print axioms EarlierPairs.reselect

end Hilbert16.CleanRoom.ScheduledPreparedRetention
