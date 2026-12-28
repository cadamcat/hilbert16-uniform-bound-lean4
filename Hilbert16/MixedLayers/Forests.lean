import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.CarlemanBasic
/-!
# Ordered forests of mixed field events

An ordered forest has `r` chronologically labelled events and `k` ordered root
slots. Each event carries a fast field index and an ordered list of children;
a child or a root slot is either an earlier event or a homogeneous input leaf
(`none`, allowed only in the damped model). Every event occurs exactly once,
as a child or in a root slot. The latest event is therefore a root; removing it
puts its children in its slot. Inserting a new latest event in a root slot,
taking the following `arity` slots as its children, is the inverse operation.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- A fast field index: at least one fast profile occurs. -/
def IsMixedFast (S : MixedSpec) (μ : MixedFastIndex S) : Prop :=
  (∃ j ∈ S.left.fast, 0 < μ (Fin.castAdd S.right.count j)) ∨
    ∃ j ∈ S.right.fast, 0 < μ (Fin.natAdd S.left.count j)

/-- An event label: a fast field index and the number of children. -/
abbrev MixedEventLabel (S : MixedSpec) := {μ : MixedFastIndex S // IsMixedFast S μ} × ℕ

/-- An ordered forest with `r` events and `k` root slots. -/
@[ext]
structure MixedForest (S : MixedSpec) (r k : ℕ) where
  index : Fin r → MixedFastIndex S
  children : Fin r → List (Option (Fin r))
  roots : List (Option (Fin r))
  roots_length : roots.length = k
  chronological : ∀ parent child, some child ∈ children parent → child < parent
  occurrence : ∀ child,
    (∑ parent, (children parent).count (some child)) + roots.count (some child) = 1
  no_undamped_input : S.damped = false → (∀ parent, none ∉ children parent) ∧ none ∉ roots
  fast_event : ∀ parent, IsMixedFast S (index parent)

/-- Lift a slot to a forest with one more (later) event. -/
def liftSlot {r : ℕ} : Option (Fin r) → Option (Fin (r + 1)) := Option.map Fin.castSucc

/-- Lower a slot to a forest without its latest event (the latest event itself,
which never occurs where this is used, goes to `none`). -/
def lowerSlot {r : ℕ} : Option (Fin (r + 1)) → Option (Fin r)
  | none => none
  | some j => if h : (j : ℕ) < r then some ⟨j, h⟩ else none

section Insert

variable {S : MixedSpec} {r m : ℕ}

/-- Event indices after inserting a new latest event with index `μ`. -/
def insertIndex (F : MixedForest S r m) (μ : MixedFastIndex S) :
    Fin (r + 1) → MixedFastIndex S :=
  Fin.lastCases (motive := fun _ => MixedFastIndex S) μ F.index

/-- Children after inserting a new latest event in root slot `slot` with `arity`
children: the new event takes the root slots `slot, …, slot + arity - 1`. -/
def insertChildren (F : MixedForest S r m) (slot arity : ℕ) :
    Fin (r + 1) → List (Option (Fin (r + 1))) :=
  Fin.lastCases (motive := fun _ => List (Option (Fin (r + 1))))
    (((F.roots.drop slot).take arity).map liftSlot) (fun i => (F.children i).map liftSlot)

/-- Root slots after inserting a new latest event in root slot `slot` with
`arity` children. -/
def insertRoots (F : MixedForest S r m) (slot arity : ℕ) : List (Option (Fin (r + 1))) :=
  (F.roots.take slot).map liftSlot ++ some (Fin.last r) :: (F.roots.drop (slot + arity)).map liftSlot

end Insert

section Remove

variable {S : MixedSpec} {r m : ℕ}

/-- The root slot of the latest event. -/
def latestSlot (G : MixedForest S (r + 1) m) : ℕ := G.roots.idxOf (some (Fin.last r))

/-- The label of the latest event. -/
def latestLabel (G : MixedForest S (r + 1) m) : MixedEventLabel S :=
  (⟨G.index (Fin.last r), G.fast_event _⟩, (G.children (Fin.last r)).length)

def removeIndex (G : MixedForest S (r + 1) m) : Fin r → MixedFastIndex S :=
  fun i => G.index i.castSucc

def removeChildren (G : MixedForest S (r + 1) m) : Fin r → List (Option (Fin r)) :=
  fun i => (G.children i.castSucc).map lowerSlot

/-- Root slots after removing the latest event: its children take its slot. -/
def removeRoots (G : MixedForest S (r + 1) m) : List (Option (Fin r)) :=
  (G.roots.take (latestSlot G) ++ G.children (Fin.last r) ++
    G.roots.drop (latestSlot G + 1)).map lowerSlot

end Remove

end Hilbert16.MixedLayers
