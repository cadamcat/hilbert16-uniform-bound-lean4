import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Path
import Hilbert16.OrdinaryPacketPackages.Passive.TailCapabilities
/-! # Uniform rational offsets for the original passive anchor families -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/-- A pole placed sufficiently far left of the original start gives uniform
controls without moving the original anchor.
Source: 04-calculus.tex:40–56,67–77,1089–1144. -/
structure PassiveRationalPoleControl {n q : ℕ} (d : PassiveDatum n q) (s : ℝ) : Prop where
  /-- The pole lies left of the fixed negative unit. Source: 04-calculus.tex:40–54. -/
  pole_negative : d.pole ≤ -1
  /-- One unit separates the pole and the original forward ray.
  Source: 04-calculus.tex:46–54,67–77. -/
  pole_before : d.pole + 1 ≤ s
  /-- The original anchor numerator is bounded by twice the start denominator.
  Source: 04-calculus.tex:40–56,67–77. -/
  anchor_ratio : d.anchor - d.pole ≤ 2 * (s - d.pole)

/-- Uniform complex range of one rational term on its original half-plane.
Source: 04-calculus.tex:40–56,67–77,1089–1144. -/
def PassiveRationalRangeStatement (n q : ℕ) : Prop :=
  ∀ (d : PassiveDatum n q) (s : ℝ), PassiveRationalPoleControl d s →
    ∀ z : ℂ, s < z.re → ‖d.rationalOffset z‖ ≤ 2 * ‖d.offset‖

/-- Exact finite-order decay bounds for each scalar rational reference jet.
Source: 04-calculus.tex:40–56,1089–1144. -/
def PassiveRationalJetStatement (n q : ℕ) : Prop :=
  ∀ (d : PassiveDatum n q) (s : ℝ), PassiveRationalPoleControl d s →
    ∀ (j : Fin q) (a : ℕ) (u : ℝ), s < u →
      ‖realJet a (fun v : ℝ => d.rationalOffset (v : ℂ) j) u‖ ≤
        2 * ‖d.offset‖ * (a.factorial : ℝ) / (max u 0 + 1) ^ a

/-- Bounded offsets and the pole conditions give one vanishing modulus for
all members on their original full rays; the anchors are not moved.
Source: 04-calculus.tex:46–56,67–77,1089–1144. -/
def PassiveRationalFamilyModulusStatement (n q : ℕ) : Prop :=
  ∀ (ι : Type) (d : ι → PassiveDatum n q) (s : ι → ℝ) (K : ℝ) (N : ℕ),
    0 ≤ K → (∀ i, ‖(d i).offset‖ ≤ K) →
    (∀ i, PassiveRationalPoleControl (d i) (s i)) →
    ∃ μ : VanishingModulus, ∀ (i : ι) (j : Fin q) (a : ℕ), 0 < a → a ≤ N →
      ∀ u : ℝ, s i < u →
        ‖realJet a (fun v : ℝ => (d i).rationalOffset (v : ℂ) j) u‖ ≤ μ.value u

/-- The two controls used by an initial passive family, before any later
member-dependent restriction is selected.
Source: 04-calculus.tex:46–77,1089–1144. -/
def PassiveUniformRationalStatement (n q : ℕ) : Prop :=
  PassiveRationalRangeStatement n q ∧ PassiveRationalFamilyModulusStatement n q

end Hilbert16.OrdinaryPacketPackages
