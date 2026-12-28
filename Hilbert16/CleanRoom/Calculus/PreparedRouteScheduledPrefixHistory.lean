import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionNumber
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # Retaining every pair of earlier calculation prefixes -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft Hilbert16.FlagSequences Hilbert16.LocalElimination
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}


namespace ScheduledPreparedRetention

variable {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
    {sub : ℕ → ℕ}

open Route.ScheduledPositions

abbrev PrefixProperty (source : RootCertificate P A) :=
  (U W : ScheduledPreparedEndpoint source) → ScheduledPreparedRetention U W → (ℕ → ℕ) → Prop

/-- At each pair of earlier stages, require the comparison of
their own prefixes separately from the agreement after composing
with the remaining suffix. Source: `05-elimination.tex:254–269,653–673`. -/
def PrefixMatch (sub : ℕ → ℕ) (old : ScheduledPreparedPosition source (E.n + E.k))
    (new : ScheduledPreparedPosition source (D.n + D.k))
    (compare : SlotComparison source) (prior : PrefixProperty source) : Prop :=
  ∃ (g : ScheduledPreparedRetention old.before new.before) (s : ℕ → ℕ),
    g.SameStage s (compare old.before new.before g) ∧ p.sameInsertion g ∧ g.step old.instruction new.instruction ∧
    (∀ᶠ a in atTop, s (new.index a) = old.index (sub a)) ∧ prior old.before new.before g s ∧
    ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a), g.project (new.input x) = old.input (p.project x)

abbrev noSlots (source : RootCertificate P A) : SlotComparison source := fun _ _ _ _ => True

def PairLayer (s : ℕ → ℕ) (prior : PrefixProperty source) : Prop :=
  ∃ skip : ℕ, skip ≤ 1 ∧ (skip = 1 → D.instructions[0]? = some .select) ∧
    List.Forall₂ (fun old new => p.PrefixMatch s old new (noSlots source) prior)
      E.path (D.path.drop skip)

def prefixDepth (source : RootCertificate P A) : ℕ → PrefixProperty source
  | 0 => fun _ _ _ _ => True
  | n+1 => fun _ _ g s => g.PairLayer s (prefixDepth source n)

def EarlierPairs (s : ℕ → ℕ) : Prop := ∀ n, prefixDepth source n E D p s

theorem forall₂_index {X Y : Type*} {r q : X → Y → Prop} {xs : List X} {ys : List Y}
    (pairs : List.Forall₂ r xs ys)
    (step : ∀ (i : ℕ) x y, xs[i]? = some x → ys[i]? = some y → r x y → q x y) :
    List.Forall₂ q xs ys := by
  induction pairs with
  | nil => exact List.Forall₂.nil
  | cons h _ ih =>
    exact List.Forall₂.cons (step 0 _ _ rfl rfl h)
      (ih fun i x y a b => step (i+1) x y a b)

variable {p}

theorem depth_full {n : ℕ} (depth : prefixDepth source n E D p sub)
    (large : E.path.length < n) :
    p.PairLayer sub (fun _ _ g s => g.EarlierPairs s) := by
  induction n generalizing E D p sub with
  | zero => omega
  | succ n ih =>
    rw [prefixDepth] at depth
    obtain ⟨skip, bound, selected, matching⟩ := depth
    refine ⟨skip, bound, selected, forall₂_index matching ?_⟩
    rintro j x y hx hy ⟨g, t, same, ins, step, clock, old, germ⟩
    have le : x.before.path.length < n := by
      have idx := index (E := E) hx
      have lt := (List.getElem?_eq_some_iff.mp hx).choose
      omega
    obtain ⟨a, b, c, pairs⟩ := ih old le
    refine ⟨g, t, same, ins, step, clock, ?_, germ⟩
    intro k
    cases k with
    | zero => exact True.intro
    | succ k =>
      rw [prefixDepth]
      refine ⟨a, b, c, pairs.imp ?_⟩
      rintro u v ⟨f, s, h, insertion, matched, indices, more, input⟩
      exact ⟨f, s, h, insertion, matched, indices, more k, input⟩

theorem EarlierPairs.open_layer (prior : p.EarlierPairs sub) :
    p.PairLayer sub (fun _ _ g s => g.EarlierPairs s) :=
  depth_full (prior (E.path.length+1)) (Nat.lt_succ_self _)

theorem earlier_of_matches {compare : SlotComparison source} {skip : ℕ}
    (bound : skip ≤ 1) (selected : skip = 1 → D.instructions[0]? = some .select)
    (positions : List.Forall₂ (fun i j => p.PrefixMatch sub i j compare (fun _ _ g s => g.EarlierPairs s))
      E.path (D.path.drop skip)) : p.EarlierPairs sub := by
  intro k
  cases k with
  | zero => exact True.intro
  | succ k =>
    rw [prefixDepth]
    refine ⟨skip, bound, selected, positions.imp ?_⟩
    rintro i j ⟨g, s, same, ins, step, clock, more, input⟩
    exact ⟨g, s, ⟨same.strict, same.anchors, same.clock, same.common, fun _ => True.intro⟩,
      ins, step, clock, more k, input⟩

#print axioms forall₂_index
#print axioms depth_full
#print axioms EarlierPairs.open_layer
#print axioms earlier_of_matches

end ScheduledPreparedRetention

end Hilbert16.CleanRoom
