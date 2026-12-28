import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RegionCalculus
/-! # Power neighborhoods with fixed original free coordinates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The cut power balls about the points lie eventually in a set. -/
def RoomIn {N : ℕ} (a : ℕ → Space N) (ρ : ℕ → ℝ) (power : ℕ) (slice : ℕ → Set (Space N))
    (U : Set (Space N)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, region a ρ power slice c i ⊆ U

/-- The points whose old free inputs are those of the anchor. -/
def frozenSlice {n k k₀ : ℕ} (free : Fin k₀ → Fin k) (a : ℕ → Space (n + k)) (i : ℕ) :
    Set (Space (n + k)) :=
  {x | ∀ j, x (Fin.natAdd n (free j)) = a i (Fin.natAdd n (free j))}

end Hilbert16.CleanRoom
