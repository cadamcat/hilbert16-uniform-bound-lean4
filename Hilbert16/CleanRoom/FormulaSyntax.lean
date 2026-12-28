import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
/-!
# Finite formulas on the current chart

The syntactic indices are the base slots, ordinary directions and current
flag nodes. No field occurs in this syntax. Packet interpretation follows
the operands from the leaves upwards. When multiplication by a monomial
shifts an exponent through zero, the next operation reads the zero
coefficient of the resulting series.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A packet formula on a stage with `n` ordinary inputs and `m` scale nodes, over `count` base
packets of the stage. A regular analytic operation is a holomorphic `G` on an open domain `U`.
There is no reciprocal node.
Source: `04-calculus.tex:183–241`; `05-elimination.tex:48–58,264–293`. -/
inductive PacketFormula (count n m k : ℕ) : Type
  | base (i : Fin count)
  | ordinary (j : Fin n)
  | const (c : ℝ)
  | monomial (γ : Space m)
  | add (f g : PacketFormula count n m k)
  | mul (f g : PacketFormula count n m k)
  | deriv (j : Fin n) (f : PacketFormula count n m k)
  | freeDeriv (j : Fin k) (f : PacketFormula count n m k)
  | analytic (s : ℕ) (G : ComplexSpace s → ℂ) (U : Set (ComplexSpace s))
      (args : Fin s → PacketFormula count n m k)

namespace PacketFormula

variable {count n m k : ℕ}

/-- The value of a packet formula, given the values of the base packets and the current scales of
the stage. A monomial `h^γ = exp(-∑ γ_i Z_i)` is read from the current scales `Z_i`.
Source: `04-calculus.tex:187–195`; `05-elimination.tex:264–281`. -/
def eval (base : Fin count → Space (n + k) → ℝ) (scale : Space (n + k) → Space m) :
    PacketFormula count n m k → Space (n + k) → ℝ
  | .base i => base i
  | .ordinary j => fun x => x (Fin.castAdd k j)
  | .const c => fun _ => c
  | .monomial γ => fun x => Real.exp (-(∑ i, γ i * scale x i))
  | .add f g => fun x => eval base scale f x + eval base scale g x
  | .mul f g => fun x => eval base scale f x * eval base scale g x
  | .deriv j f => fun x => fderiv ℝ (eval base scale f) x (Pi.single (Fin.castAdd k j) 1)
  | .freeDeriv j f => fun x => fderiv ℝ (eval base scale f) x (Pi.single (Fin.natAdd n j) 1)
  | .analytic _ G _ args => fun x => (G fun i => (eval base scale (args i) x : ℂ)).re

/-- Re-index a formula: base packets by `τ`, ordinary inputs by `σ`, exponents by `ρ`. -/
def map {count' n' m' k' : ℕ} (τ : Fin count → Fin count') (σ : Fin n → Fin n')
    (τF : Fin k → Fin k') (ρ : Space m → Space m') : PacketFormula count n m k → PacketFormula count' n' m' k'
  | .base i => .base (τ i)
  | .ordinary j => .ordinary (σ j)
  | .const c => .const c
  | .monomial γ => .monomial (ρ γ)
  | .add f g => .add (map τ σ τF ρ f) (map τ σ τF ρ g)
  | .mul f g => .mul (map τ σ τF ρ f) (map τ σ τF ρ g)
  | .deriv j f => .deriv (σ j) (map τ σ τF ρ f)
  | .freeDeriv j f => .freeDeriv (τF j) (map τ σ τF ρ f)
  | .analytic s G U args => .analytic s G U fun i => map τ σ τF ρ (args i)

/-- A formula reads the ordinary input `u`: as a coordinate or as a derivative direction. -/
def ReadsInput (u : Fin n) : PacketFormula count n m k → Prop
  | .base _ => False
  | .ordinary j => j = u
  | .const _ => False
  | .monomial _ => False
  | .add f g => ReadsInput u f ∨ ReadsInput u g
  | .mul f g => ReadsInput u f ∨ ReadsInput u g
  | .deriv j f => j = u ∨ ReadsInput u f
  | .freeDeriv _ f => ReadsInput u f
  | .analytic _ _ _ args => ∃ i, ReadsInput u (args i)

/-- A formula re-indexed into new inputs by `σ` does not read an input outside the range of `σ`. -/
theorem map_not_reads {count' n' m' k' : ℕ} (τ : Fin count → Fin count') (σ : Fin n → Fin n')
    (τF : Fin k → Fin k') (ρ : Space m → Space m') (u : Fin n') (hu : ∀ j, σ j ≠ u) :
    ∀ f : PacketFormula count n m k, ¬ (f.map τ σ τF ρ).ReadsInput u
  | .base _ => id
  | .ordinary j => fun h => hu j h
  | .const _ => id
  | .monomial _ => id
  | .add f g => fun h => h.elim (map_not_reads τ σ τF ρ u hu f) (map_not_reads τ σ τF ρ u hu g)
  | .mul f g => fun h => h.elim (map_not_reads τ σ τF ρ u hu f) (map_not_reads τ σ τF ρ u hu g)
  | .deriv j f => fun h => h.elim (hu j) (map_not_reads τ σ τF ρ u hu f)
  | .freeDeriv _ f => map_not_reads τ σ τF ρ u hu f
  | .analytic _ _ _ args => fun ⟨i, h⟩ => map_not_reads τ σ τF ρ u hu (args i) h

/-- A scalar is bounded on an ordinary neighborhood along a tail of
the supplied free anchors. Source: `04-calculus.tex:561–568,607–621`. -/
def BoundedNear (a : ℕ → Space (n + k)) (b : Space n)
    (v : Space (n + k) → ℝ) : Prop :=
  ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ᶠ q in atTop, ∀ t ∈ Metric.ball b r,
    |v (Fin.append t (fun j => a q (Fin.natAdd n j)))| ≤ M

/-- Admissibility is tested before choosing a packet. Arguments must be
bounded on a genuine ordinary neighborhood. Their limiting tuple at
the selected saturated regime must lie in the domain of the operation.
By the positive calculus this tuple agrees with the actual coefficients
at zero, which are checked again by the analytic operation.
Source: `04-calculus.tex:197–209,561–586,623–652`,
`05-elimination.tex:48–58,319–328,436–485`. -/
def Admissible (a : ℕ → Space (n + k)) (b : Space n)
    (base : Fin count → Space (n + k) → ℝ) (scale : Space (n + k) → Space m) :
    PacketFormula count n m k → Prop
  | .base _ | .ordinary _ | .const _ | .monomial _ => True
  | .add f g | .mul f g => Admissible a b base scale f ∧ Admissible a b base scale g
  | .deriv _ f | .freeDeriv _ f => Admissible a b base scale f
  | .analytic _ G U args =>
      IsOpen U ∧ AnalyticOnNhd ℂ G U ∧ (∀ t ∈ U, (∀ i, (t i).im = 0) → (G t).im = 0) ∧
      (∀ i, Admissible a b base scale (args i)) ∧
      (∀ i, BoundedNear a b (eval base scale (args i))) ∧
      ∃ z ∈ U, Tendsto (fun q i => (eval base scale (args i) (a q) : ℂ)) atTop (𝓝 z)

end PacketFormula

end Hilbert16.CleanRoom
