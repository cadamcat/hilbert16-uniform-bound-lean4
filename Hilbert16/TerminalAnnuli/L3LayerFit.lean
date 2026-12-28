import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3Index
import Hilbert16.TerminalAnnuli.L3Phi0
import Hilbert16.TerminalAnnuli.LayerTrims
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
/-!
# One-rate indices of straightening cells

Clock powers split the profiles into fast decaying (negative), fast growing
(positive) and slow (zero) layers; the slow set is the straightening set.
The forward index enumerates them in this order, the reversed index swaps
the two fast blocks and negates the orientation. One-rate data over the flat
straightened factor with these indices fit the clock powers.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Hilbert16.Blueprint

variable {r : ℕ}

/-- Negative clock powers. -/
def negSet (aq : Fin r → ℚ) : Finset (Fin r) := Finset.univ.filter fun j => aq j < 0

/-- Positive clock powers. -/
def posSet (aq : Fin r → ℚ) : Finset (Fin r) := Finset.univ.filter fun j => 0 < aq j

section Index

variable (aq : Fin r → ℚ) (S0 : Finset (Fin r)) (hS0 : ∀ j, j ∈ S0 ↔ aq j = 0)

include hS0 in
theorem sets_cover : ∀ j, j ∈ negSet aq ∨ j ∈ posSet aq ∨ j ∈ S0 := by
  intro j
  rcases lt_trichotomy (aq j) 0 with h | h | h
  · exact Or.inl (by simp [negSet, h])
  · exact Or.inr (Or.inr ((hS0 j).mpr h))
  · exact Or.inr (Or.inl (by simp [posSet, h]))

theorem neg_pos_disjoint : Disjoint (negSet aq) (posSet aq) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  simp only [negSet, posSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  linarith

include hS0 in
theorem neg_slow_disjoint : Disjoint (negSet aq) S0 := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  rw [(hS0 j).mp h2] at h1
  exact lt_irrefl _ h1

include hS0 in
theorem pos_slow_disjoint : Disjoint (posSet aq) S0 := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  rw [(hS0 j).mp h2] at h1
  exact lt_irrefl _ h1

/-- The forward one-rate index. -/
def l3Idx (βq : Fin r → ℚ) (κ : ℚ) :
    LogLayerIdx (negSet aq).card (posSet aq).card S0.card r where
  τ := triEquiv (negSet aq) (posSet aq) S0 (sets_cover aq S0 hS0) (neg_pos_disjoint aq)
    (neg_slow_disjoint aq S0 hS0) (pos_slow_disjoint aq S0 hS0)
  β := βq
  κ := κ

/-- The reversed one-rate index. -/
def l3IdxRev (βq : Fin r → ℚ) (κ : ℚ) :
    LogLayerIdx (posSet aq).card (negSet aq).card S0.card r where
  τ := triEquiv (posSet aq) (negSet aq) S0
    (fun j => by rcases sets_cover aq S0 hS0 j with h | h | h <;> tauto)
    (neg_pos_disjoint aq).symm (pos_slow_disjoint aq S0 hS0) (neg_slow_disjoint aq S0 hS0)
  β := βq
  κ := -κ

variable (βq : Fin r → ℚ) (κ : ℚ)

theorem l3Idx_left (i : Fin (negSet aq).card) :
    aq ((l3Idx aq S0 hS0 βq κ).τ (.inl i)) < 0 := by
  have h := ((negSet aq).orderIsoOfFin rfl i).2
  simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h

theorem l3Idx_right (i : Fin (posSet aq).card) :
    0 < aq ((l3Idx aq S0 hS0 βq κ).τ (.inr (.inl i))) := by
  have h := ((posSet aq).orderIsoOfFin rfl i).2
  simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h

theorem l3Idx_slow (s : Fin S0.card) :
    (l3Idx aq S0 hS0 βq κ).τ (.inr (.inr s)) = (S0.orderIsoOfFin rfl s).1 := rfl

theorem l3IdxRev_left (i : Fin (posSet aq).card) :
    -aq ((l3IdxRev aq S0 hS0 βq κ).τ (.inl i)) < 0 := by
  have h : 0 < aq ((posSet aq).orderIsoOfFin rfl i).1 :=
    (Finset.mem_filter.mp ((posSet aq).orderIsoOfFin rfl i).2).2
  show -aq ((posSet aq).orderIsoOfFin rfl i).1 < 0
  linarith

theorem l3IdxRev_right (i : Fin (negSet aq).card) :
    0 < -aq ((l3IdxRev aq S0 hS0 βq κ).τ (.inr (.inl i))) := by
  have h : aq ((negSet aq).orderIsoOfFin rfl i).1 < 0 :=
    (Finset.mem_filter.mp ((negSet aq).orderIsoOfFin rfl i).2).2
  show 0 < -aq ((negSet aq).orderIsoOfFin rfl i).1
  linarith

theorem l3IdxRev_slow (s : Fin S0.card) :
    (l3IdxRev aq S0 hS0 βq κ).τ (.inr (.inr s)) = (S0.orderIsoOfFin rfl s).1 := rfl

end Index

namespace L3Setup

variable {nL nR k : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

/-- One-rate data over the flat straightened factor whose slow layers sit at
the straightening set are globally flat. -/
theorem layerFlat_of (L : LogLayerData nL nR S0.card r k) (hfac : L.factor = T.flatField)
    (hτs : ∀ s, L.I.τ (.inr (.inr s)) = (S0.orderIsoOfFin rfl s).1) : LayerFlat L := by
  intro ord t z W es
  rw [hfac]
  refine T.flat_realValue_one _ (fun j hj => ?_)
  simp only [Fin.append_left, Fin.append_right]
  exact llProfilesR0_fast_zero L.I hτs t z W es j hj

/-- Fit of one-rate data with prescribed weights, signs and slow positions. -/
theorem layerFit_of (L : LogLayerData nL nR S0.card r k) (a : Fin r → ℚ)
    (hfac : L.factor = T.flatField)
    (hτs : ∀ s, L.I.τ (.inr (.inr s)) = (S0.orderIsoOfFin rfl s).1)
    (wL_eq : ∀ i, (L.wL i : ℝ) = (L.Da : ℝ) * |(a (L.I.τ (.inl i)) : ℝ)|)
    (wR_eq : ∀ i, (L.wR i : ℝ) = (L.Da : ℝ) * |(a (L.I.τ (.inr (.inl i))) : ℝ)|)
    (hleft : ∀ i, a (L.I.τ (.inl i)) < 0)
    (hright : ∀ i, 0 < a (L.I.τ (.inr (.inl i))))
    (hslow : ∀ s, a (L.I.τ (.inr (.inr s))) = 0) : LayerFit L a :=
  ⟨wL_eq, wR_eq, hleft, hright, hslow, T.layerFlat_of L hfac hτs⟩

end L3Setup

#print axioms l3Idx
#print axioms L3Setup.layerFlat_of

end Hilbert16.TerminalAnnuli
