import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
/-!
# Passive coordinate paths

A lifted test moves its passive coordinates along
`p(z) = r + Λ (v(z) − b) + κ · (a − c)/(z − c)`, where `v` is the old ordinary
value, `Λ` a real linear part (used to stay in a prescribed ordinary subspace),
`κ` a passive offset (`p(a) = r + Λ(v(a) − b) + κ` at the anchor time `a`),
and `c < a` a real pole left of the whole test. The path is real-symmetric, holomorphic right of the pole, returns
to `r` with the old path, and its positive-order jets are those of `Λ v` plus
explicit rational terms.
Source: 04-calculus.tex:40–42 (ordinary tests are real-symmetric holomorphic
paths returning to the germ with slow jets), 46–77, 1089–1144.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- The data of a passive coordinate path. -/
structure PassiveDatum (n q : ℕ) where
  linear : Fin q → Fin n → ℝ
  offset : Space q
  anchor : ℝ
  pole : ℝ
  pole_lt : pole < anchor

variable {n q : ℕ}

/-- The complex passive path along an old ordinary value function. -/
def passivePath (b : Space n) (r : Space q) (d : PassiveDatum n q) (v : ℂ → ComplexSpace n)
    (z : ℂ) : ComplexSpace q :=
  fun j => (r j : ℂ) + ∑ i, (d.linear j i : ℂ) * (v z i - (b i : ℂ)) +
    (d.offset j : ℂ) * (((d.anchor - d.pole : ℝ) : ℂ) / (z - (d.pole : ℂ)))

/-- The real passive path along an old real reference. -/
def passivePathReal (b : Space n) (r : Space q) (d : PassiveDatum n q) (v : ℝ → Space n)
    (u : ℝ) : Space q :=
  fun j => r j + ∑ i, d.linear j i * (v u i - b i) +
    d.offset j * ((d.anchor - d.pole) / (u - d.pole))

/-- The domain of the lifted ordinary test: the old domain right of the pole. -/
def passiveLiftDomain {N : ℕ} {b : Space n} (O : OrdinaryTest n b N) (d : PassiveDatum n q) :
    Set ℂ :=
  O.domain ∩ {z | d.pole < z.re}

/-- The axioms of an ordinary test for the old test with the passive path
appended, on the old domain right of the pole, from `max O.start d.pole`. -/
def PassivePathFacts (n q : ℕ) : Prop :=
  ∀ (b : Space n) (r : Space q) (N : ℕ) (O : OrdinaryTest n b N) (d : PassiveDatum n q),
    IsOpen (passiveLiftDomain O d) ∧
    AnalyticOnNhd ℂ (fun z => Fin.append (O.value z) (passivePath b r d O.value z))
      (passiveLiftDomain O d) ∧
    (∀ z, z ∈ passiveLiftDomain O d → star z ∈ passiveLiftDomain O d →
      Fin.append (O.value (star z)) (passivePath b r d O.value (star z)) =
        fun j => star (Fin.append (O.value z) (passivePath b r d O.value z) j)) ∧
    (∀ z : ℂ, max O.start d.pole < z.re → |z.im| < O.halfWidth → z ∈ passiveLiftDomain O d) ∧
    (∀ u : ℝ, (u : ℂ) ∈ passiveLiftDomain O d →
      Fin.append (O.value u) (passivePath b r d O.value u) =
        fun j => ((Fin.append (O.real_reference u) (passivePathReal b r d O.real_reference u) :
          Space (n + q)) j : ℂ)) ∧
    Tendsto (fun u : ℝ => Fin.append (O.value u) (passivePath b r d O.value u)) atTop
      (𝓝 (fun j => ((Fin.append b r : Space (n + q)) j : ℂ))) ∧
    ∀ j (a : ℕ), 0 < a → a ≤ N →
      Tendsto (realJet a (fun u =>
        ((Fin.append (O.real_reference u) (passivePathReal b r d O.real_reference u) :
          Space (n + q)) j : ℂ)))
        atTop (𝓝 0)

end Hilbert16.OrdinaryPacketPackages
