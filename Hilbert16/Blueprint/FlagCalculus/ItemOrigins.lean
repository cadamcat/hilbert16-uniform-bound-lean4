import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false

namespace Hilbert16.Blueprint

/-- Finite requests distinguish global labels, uses at their owning domains,
transitions at their fixed prefixes, and normalizations.
Source: 03-separation.tex:91–112,132–147,191–205; 04-calculus.tex:291–313. -/
inductive RequestItem (m : ℕ) where
  | label (key : Bool × PacketLabel m)
  | use (demand : PacketDomainUse m)
  | transition (demand : TransitionRequest m)
  | normalization (demand : NormalizationRequest m)

namespace RequestItem

variable {m n k : ℕ} {b : Space n}

/-- Membership in the appropriate list of a finite request. -/
def RequestedIn (item : RequestItem m) (R : PacketRequest m n k b) : Prop :=
  match item with
  | .label key => key ∈ R.labels
  | .use demand => demand ∈ R.domainUses
  | .transition demand => demand ∈ R.transitions
  | .normalization demand => demand ∈ R.normalizations

/-- The level in the flag at which the entry is requested. -/
def level : RequestItem m → ℕ
  | .label key => key.2.1.val
  | .use demand => demand.owner.val
  | .transition demand => demand.band.val
  | .normalization demand => demand.band.val

/-- An item uses data fixed at an earlier join or at its entering band.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:223–231,505–537. -/
def Touches (item : RequestItem m) (j : Fin m) : Prop :=
  match item with
  | .label key => key.2.1.val ≤ j.val + 1 ∨ key.2.1.val = m
  | .use demand => demand.owner ≤ j ∨ (demand.owner.val = j.val + 1 ∧ demand.region = .band)
  | .transition demand => demand.band ≤ j
  | .normalization demand => ∃ i ≤ j, demand.exponent i ≠ 0

/-- The coverage of the output request preserves each item read at a held join. -/
theorem kept {R L : PacketRequest m n k b} {j : Fin m}
    (items : HeldItemsCovered R L)
    (hj : j ∈ R.retainedJoins) (item : RequestItem m)
    (mem : item.RequestedIn L) (touches : item.Touches j) : item.RequestedIn R := by
  cases item with
  | label key => exact items.labels j hj key mem touches
  | use demand => exact items.uses j hj demand mem touches
  | transition demand => exact items.earlierTransitions j hj demand mem touches
  | normalization demand =>
    obtain ⟨i, hi, hne⟩ := touches
    exact (items.normalizations j hj demand mem).resolve_right (fun zero => hne (zero i hi))

end RequestItem

/-- For an item used at the retained join, the earlier preparation either
already includes it or includes it whenever the originating item at that same
level is kept. Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313. -/
def ItemOrigins {m n k : ℕ} {b : Space n} (j : Fin m)
    (L R X Y : PacketRequest m n k b) : Prop :=
  ∀ item : RequestItem m, item.RequestedIn X → item.Touches j →
    item.RequestedIn Y ∨ ∃ origin : RequestItem m, origin.RequestedIn L ∧
      origin.level = item.level ∧ origin.Touches j ∧
      (origin.RequestedIn R → item.RequestedIn Y)

namespace ItemOrigins

variable {m n k : ℕ} {b : Space n} {j : Fin m}
  {L R X Y Z W : PacketRequest m n k b}

/-- A preparation retaining the item's type and value can use the item itself
as its origin. -/
theorem of_same_items
    (left : ∀ item : RequestItem m, item.RequestedIn X → item.RequestedIn L)
    (right : ∀ item : RequestItem m, item.RequestedIn R → item.RequestedIn Y) :
    ItemOrigins j L R X Y :=
  fun item mem touch => Or.inr ⟨item, left item mem, rfl, touch, right item⟩

/-- Each contribution keeps its origin through a second finite preparation. -/
theorem trans (first : ItemOrigins j L R X Y) (second : ItemOrigins j X Y Z W) :
    ItemOrigins j L R Z W := by
  intro item mem touch
  rcases second item mem touch with paid | ⟨source, sourceMem, same, sourceTouch, keep⟩
  · exact Or.inl paid
  rcases first source sourceMem sourceTouch with paid | ⟨root, rootMem, same', rootTouch, keep'⟩
  · exact Or.inl (keep paid)
  exact Or.inr ⟨root, rootMem, same'.trans same, rootTouch, fun h => keep (keep' h)⟩

/-- When the original request retains the origins, the preparation retains
their contributions. -/
theorem keeps (origins : ItemOrigins j L R X Y)
    (old : ∀ item : RequestItem m, item.RequestedIn L → item.Touches j → item.RequestedIn R)
    (item : RequestItem m) (mem : item.RequestedIn X)
    (touch : item.Touches j) : item.RequestedIn Y := by
  rcases origins item mem touch with paid | ⟨root, rootMem, _, rootTouch, keep⟩
  · exact paid
  exact keep (old root rootMem rootTouch)

end ItemOrigins

end Hilbert16.Blueprint
