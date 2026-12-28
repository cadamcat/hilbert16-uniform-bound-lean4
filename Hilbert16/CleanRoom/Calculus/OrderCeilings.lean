import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # A property of requests below one ceiling of the angles for every bound of the orders

The orders of a request are fixed before its angles. A service of a chart is therefore stated for each bound of the jet
and Taylor orders: one positive ceiling of the angles is fixed after the bound, and every request whose orders are at
most the bound and whose angles lie below the ceiling has the property.
Source: `03-separation.tex:91–98`; `04-calculus.tex:34–77,128–134,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- For every bound of the orders, one positive ceiling of the angles is fixed, and every request with its jet and
Taylor orders at most the bound and its angles below the ceiling has the property. -/
def OrderCeilings (P : PacketRequest m n k b → Prop) : Prop :=
  ∀ T : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
    ∀ W : PacketRequest m n k b, W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ ceiling j) → P W

variable {P Q : PacketRequest m n k b → Prop}

/-- The ceiling of the angles at one bound of the orders. -/
def OrderCeilings.ceiling (h : OrderCeilings P) (T : ℕ) : Fin m → ℝ :=
  Classical.choose (h T)

theorem OrderCeilings.ceiling_positive (h : OrderCeilings P) (T : ℕ) (j : Fin m) : 0 < h.ceiling T j :=
  (Classical.choose_spec (h T)).1 j

/-- The property at one request with orders at most a bound and angles below the ceiling of the bound. -/
theorem OrderCeilings.at (h : OrderCeilings P) (T : ℕ) (W : PacketRequest m n k b) (jet : W.jetOrder ≤ T)
    (taylor : W.taylorOrder ≤ T) (below : ∀ j, W.maximumJoinEpsilon j ≤ h.ceiling T j) : P W :=
  (Classical.choose_spec (h T)).2 W jet taylor below

/-- A request lies below ceilings given for each bound of the orders: its orders are at most some bound and its angles
below the ceiling of the bound. -/
def BelowCeilings (ceiling : ℕ → Fin m → ℝ) (W : PacketRequest m n k b) : Prop :=
  ∃ T : ℕ, W.jetOrder ≤ T ∧ W.taylorOrder ≤ T ∧ ∀ j, W.maximumJoinEpsilon j ≤ ceiling T j

/-- A request lies below the ceilings of a property. -/
def OrderCeilings.Below (h : OrderCeilings P) (W : PacketRequest m n k b) : Prop :=
  BelowCeilings h.ceiling W

/-- The property at a request below the ceilings. -/
theorem OrderCeilings.Below.holds {h : OrderCeilings P} {W : PacketRequest m n k b} (below : h.Below W) : P W := by
  obtain ⟨T, jet, taylor, under⟩ := below
  exact h.at T W jet taylor under

/-- A property which follows from another holds below the same ceilings. -/
theorem OrderCeilings.mono (h : OrderCeilings P) (f : ∀ W, P W → Q W) : OrderCeilings Q := by
  intro T
  obtain ⟨ceiling, positive, all⟩ := h T
  exact ⟨ceiling, positive, fun W jet taylor below => f W (all W jet taylor below)⟩

/-- A property below one ceiling for all orders holds below ceilings for every bound. -/
theorem OrderCeilings.of_ceiling (ceiling : Fin m → ℝ) (positive : ∀ j, 0 < ceiling j)
    (all : ∀ W : PacketRequest m n k b, (∀ j, W.maximumJoinEpsilon j ≤ ceiling j) → P W) : OrderCeilings P :=
  fun _ => ⟨ceiling, positive, fun W _ _ below => all W below⟩

/-- Two properties below ceilings for every bound hold together below the smaller ceilings. -/
theorem OrderCeilings.and (h : OrderCeilings P) (g : OrderCeilings Q) : OrderCeilings fun W => P W ∧ Q W := by
  intro T
  obtain ⟨c₁, p₁, h₁⟩ := h T
  obtain ⟨c₂, p₂, h₂⟩ := g T
  exact ⟨fun j => min (c₁ j) (c₂ j), fun j => lt_min (p₁ j) (p₂ j), fun W jet taylor below =>
    ⟨h₁ W jet taylor fun j => (below j).trans (min_le_left _ _),
      h₂ W jet taylor fun j => (below j).trans (min_le_right _ _)⟩⟩

/-- For every bound of the orders, one positive ceiling of the angles and one number of jets are fixed, and every
request with its jet and Taylor orders at most the bound and its angles below the ceiling has the property at that
number of jets. The number of jets is thus fixed before the angles. -/
def OrderJetCeilings (P : ℕ → PacketRequest m n k b → Prop) : Prop :=
  ∀ T : ℕ, ∃ (ceiling : Fin m → ℝ) (jets : ℕ), (∀ j, 0 < ceiling j) ∧
    ∀ W : PacketRequest m n k b, W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ ceiling j) → P jets W

namespace OrderJetCeilings

variable {Pj Qj : ℕ → PacketRequest m n k b → Prop}

/-- The ceiling of the angles at one bound of the orders. -/
def ceiling (h : OrderJetCeilings Pj) (T : ℕ) : Fin m → ℝ :=
  Classical.choose (h T)

/-- The number of jets at one bound of the orders. -/
def jets (h : OrderJetCeilings Pj) (T : ℕ) : ℕ :=
  Classical.choose (Classical.choose_spec (h T))

theorem ceiling_positive (h : OrderJetCeilings Pj) (T : ℕ) (j : Fin m) : 0 < h.ceiling T j :=
  (Classical.choose_spec (Classical.choose_spec (h T))).1 j

/-- The property at one request with orders at most a bound and angles below the ceiling of the bound, at the number
of jets of the bound. -/
theorem «at» (h : OrderJetCeilings Pj) (T : ℕ) (W : PacketRequest m n k b) (jet : W.jetOrder ≤ T)
    (taylor : W.taylorOrder ≤ T) (below : ∀ j, W.maximumJoinEpsilon j ≤ h.ceiling T j) : Pj (h.jets T) W :=
  (Classical.choose_spec (Classical.choose_spec (h T))).2 W jet taylor below

/-- A property which follows from another at the same number of jets holds below the same ceilings. -/
theorem mono (h : OrderJetCeilings Pj) (f : ∀ J W, Pj J W → Qj J W) : OrderJetCeilings Qj := by
  intro T
  obtain ⟨ceiling, jets, positive, all⟩ := h T
  exact ⟨ceiling, jets, positive, fun W jet taylor below => f jets W (all W jet taylor below)⟩

/-- The number of jets can be forgotten. -/
theorem forget {R : PacketRequest m n k b → Prop} (h : OrderJetCeilings Pj) (f : ∀ J W, Pj J W → R W) :
    OrderCeilings R := by
  intro T
  obtain ⟨ceiling, jets, positive, all⟩ := h T
  exact ⟨ceiling, positive, fun W jet taylor below => f jets W (all W jet taylor below)⟩

/-- A property below one ceiling and at one number of jets for all orders. -/
theorem of_ceiling (ceiling : Fin m → ℝ) (positive : ∀ j, 0 < ceiling j) (jets : ℕ → ℕ)
    (all : ∀ T (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ ceiling j) → Pj (jets T) W) : OrderJetCeilings Pj :=
  fun T => ⟨ceiling, jets T, positive, all T⟩

end OrderJetCeilings

#print axioms OrderJetCeilings.ceiling_positive
#print axioms OrderJetCeilings.at
#print axioms OrderJetCeilings.mono
#print axioms OrderJetCeilings.forget
#print axioms OrderJetCeilings.of_ceiling
#print axioms OrderCeilings.ceiling_positive
#print axioms OrderCeilings.at
#print axioms OrderCeilings.Below.holds
#print axioms OrderCeilings.mono
#print axioms OrderCeilings.of_ceiling
#print axioms OrderCeilings.and

end Hilbert16.CleanRoom
