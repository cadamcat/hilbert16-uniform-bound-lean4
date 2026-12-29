import Hilbert16.Blueprint.PacketTests
/-! # A property of requests below one ceiling of the angles for every bound of the orders

The orders of a request are fixed before its angles. A service of a chart is therefore stated for each bound of the jet
and Taylor orders: one positive ceiling of the angles is fixed after the bound, and every request whose orders are at
most the bound and whose angles lie below the ceiling has the property.
Source: `03-separation.tex:91–98`; `04-calculus.tex:34–77,128–134,223–241`. -/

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

/-- A property below one ceiling for all orders holds below ceilings for every bound. -/
theorem OrderCeilings.of_ceiling (ceiling : Fin m → ℝ) (positive : ∀ j, 0 < ceiling j)
    (all : ∀ W : PacketRequest m n k b, (∀ j, W.maximumJoinEpsilon j ≤ ceiling j) → P W) : OrderCeilings P :=
  fun _ => ⟨ceiling, positive, fun W _ _ below => all W below⟩

namespace OrderJetCeilings

variable {Pj Qj : ℕ → PacketRequest m n k b → Prop}

end OrderJetCeilings

end Hilbert16.CleanRoom
