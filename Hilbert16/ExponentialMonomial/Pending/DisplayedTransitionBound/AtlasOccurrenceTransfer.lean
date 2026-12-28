import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorOccurrenceTransfer
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Actual atlas occurrences in original child expansions -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original finite child list contains every actual atlas child below
its stated cutoff. -/
theorem coreChildren_contains_atlas_child
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m) (T : ℝ)
    (l : Fin m) (α : Space d) (a : ℝ)
    (ha : a ∈ (C.backgroundAtlas l).tree.children sign ⟨d, hd⟩ α) (haT : a < T) :
    a ∈ (coreChildren C sign d hd T).kids l α := by
  apply Finset.mem_filter.mpr
  exact ⟨(Set.Finite.mem_toFinset _).mpr ⟨ha, haT.le⟩, by simpa using haT⟩

/-- An actual finite factor occurrence and a nonnegative positive-part
exponent fit into the original child-defining factor cutoff. -/
theorem factorProduct_to_original_child
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m)
    (K : BandChildren m d)
    (hK : ∀ l α, ∀ a ∈ K.kids l α,
      a ∈ (C.backgroundAtlas l).tree.children sign ⟨d, hd⟩ α)
    (τ : TaylorTerm m d) (β : ℝ) (ρ : TaylorTerm m (d + 1))
    (hρ : (β, ρ) ∈ BandExpansion.factorProduct K τ)
    (a : ℝ) (ha : 0 ≤ a) :
    (β, ρ) ∈ BandExpansion.factorProduct
      (coreChildren C sign d hd
        (BandExpansion.childCutoff (β + a + τ.rate ⟨d, hd⟩) + coreKidShift C sign d hd τ)) τ := by
  let L := fun l α => atlasChildLower C sign d hd l α
  have hn : ∀ l α, L l α ≤ 0 := by
    intro l α
    unfold L atlasChildLower
    rw [Finset.fold_min_le]
    exact Or.inl le_rfl
  have hb : ∀ l α, ∀ e ∈ K.kids l α, L l α ≤ e :=
    fun l α e he => atlasChildLower_le C sign d hd l α (hK l α e he)
  apply BandExpansion.factorProduct_transfer_below K _ L hn hb _
    (fun l α e he hT => coreChildren_contains_atlas_child C sign hd _ l α e (hK l α e he) hT) τ (β, ρ) hρ
  have hc := BandExpansion.lt_childCutoff (β + a + τ.rate ⟨d, hd⟩)
  have hm := min_le_right (0 : ℝ) (termLower C sign d hd τ)
  dsimp [coreKidShift, termLower, L] at hm ⊢
  linarith

/-- A positive atlas seed fits the original child cutoff whenever the
positive contribution contains at least one copy of that seed. -/
theorem atlas_seed_to_original_child
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m)
    (K : BandChildren m d)
    (hK : ∀ l α, ∀ a ∈ K.kids l α,
      a ∈ (C.backgroundAtlas l).tree.children sign ⟨d, hd⟩ α)
    (τ : TaylorTerm m d) (β : ℝ) (ρ : TaylorTerm m (d + 1))
    (hρ : (β, ρ) ∈ BandExpansion.factorProduct K τ)
    (l : Fin m) (a : ℝ) (ha : 0 < a) (haK : a ∈ K.kids l 0)
    (N : ℕ) (hN : 1 ≤ N) :
    a ∈ (coreChildren C sign d hd
      (BandExpansion.childCutoff (β + (N : ℝ) * a + τ.rate ⟨d, hd⟩) +
        coreKidShift C sign d hd τ)).kids l 0 := by
  apply coreChildren_contains_atlas_child C sign hd _ l 0 a (hK l 0 a haK)
  have hb := BandExpansion.factors_lowerBound K
    (fun l α => atlasChildLower C sign d hd l α)
    (fun l α e he => atlasChildLower_le C sign d hd l α (hK l α e he)) τ.factors (β, ρ) hρ
  have hNa : a ≤ (N : ℝ) * a := by
    have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hc := BandExpansion.lt_childCutoff (β + (N : ℝ) * a + τ.rate ⟨d, hd⟩)
  have hm := min_le_right (0 : ℝ) (termLower C sign d hd τ)
  dsimp [coreKidShift, termLower] at hm ⊢
  dsimp at hb
  linarith

end Hilbert16.ExponentialMonomial
