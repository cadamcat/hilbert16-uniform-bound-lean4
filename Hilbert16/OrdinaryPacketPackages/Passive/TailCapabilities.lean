import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTailControl
import Hilbert16.OrdinaryPacketPackages.Passive.Path
/-! # Tail capabilities for passive ordinary paths -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- The rational part of the passive path, separated from its linear part.
Source: 04-calculus.tex:40–42,1089–1144. -/
def PassiveDatum.rationalOffset {n q : ℕ} (d : PassiveDatum n q) (z : ℂ) : ComplexSpace q :=
  fun j => (d.offset j : ℂ) * (((d.anchor - d.pole : ℝ) : ℂ) / (z - (d.pole : ℂ)))

/-- One left cut makes a fixed rational offset small throughout the entire
complex half-plane. The onset can depend on the fixed path datum and radius.
Source: 04-calculus.tex:40–42,71–77,1089–1144. -/
def PassiveRationalTailStatement (n q : ℕ) : Prop :=
  ∀ (d : PassiveDatum n q) (ε : ℝ), 0 < ε →
    ∃ s : ℝ, d.pole + 1 ≤ s ∧
      ∀ z : ℂ, s ≤ z.re → ‖d.rationalOffset z‖ ≤ ε

end Hilbert16.OrdinaryPacketPackages
