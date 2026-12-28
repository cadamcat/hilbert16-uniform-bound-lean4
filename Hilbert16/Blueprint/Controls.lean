import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Hilbert16.Blueprint.Systems
/-!
# Finite background controls

Every numerical constant belongs to one finite request. A later request may
shrink the ordinary box and move the start separately for each test.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

abbrev ComplexSpace (n : ℕ) := Fin n → ℂ

/-- Independent ambient derivatives, taken before any graph restriction. -/
def independentJet {n : ℕ} (word : List (Fin n)) (f : Space n → ℝ) : Space n → ℝ :=
  match word with
  | [] => f
  | j :: rest => fun x => fderiv ℝ (independentJet rest f) x (Pi.single j 1)

def realJet (k : ℕ) (f : ℝ → ℂ) : ℝ → ℂ :=
  ((fun g : ℝ → ℂ => deriv g)^[k]) f

/-- Taylor continuation of specified real reference jets at one real anchor. -/
def realTaylor (N : ℕ) (reference : ℝ → ℂ) (u v : ℝ) : ℂ :=
  ∑ h ∈ Finset.range (N + 1),
    (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference u

/-- One finite control request, with explicit spare ordinary room. -/
structure ControlRequest (n : ℕ) where
  jetOrder : ℕ
  derivativeWords : Finset (List (Fin n))
  ordinaryBox : Set (Space n)
  largerBox : Set (Space n)
  box_compact : IsCompact (closure ordinaryBox)
  larger_open : IsOpen largerBox
  box_inside : closure ordinaryBox ⊆ largerBox
  slack : ℝ
  slack_positive : 0 < slack
  slack_ball : ∀ x ∈ closure ordinaryBox, Metric.ball x slack ⊆ largerBox
  backstep : ℝ
  backstep_nonnegative : 0 ≤ backstep
  angularBuffer : ℝ
  angularBuffer_positive : 0 < angularBuffer

/-- A selected background determination and its independently specified real
reference jets. This records Taylor comparison, not an exponential bound on
an antiholomorphic defect. -/
structure ControlledBackground (N : ℕ) where
  domain : Set ℂ
  domain_open : IsOpen domain
  reference : ℝ → ℂ
  value : ℂ → ℂ
  smooth : ContDiffOn ℝ (N + 1) value domain
  reference_smooth : ContDiff ℝ (N + 1) reference
  constant : ℝ
  constant_positive : 0 < constant
  comparison : ∀ (a : ℕ), a ≤ N → ∀ u v : ℝ,
    (u : ℂ) + Complex.I * v ∈ domain →
      ‖realJet a (fun w => value ((u : ℂ) + Complex.I * w)) v -
        realJet a (realTaylor N reference u) v‖ ≤ constant * |v| ^ (N + 1 - a)
  /-- Reference jets are bounded at the real parts read by Taylor comparison.
  Source: 02-flags.tex:352–364. -/
  real_jet_bound : ∀ a : ℕ, a ≤ N + 1 → ∀ u : ℝ,
    (∃ v : ℝ, (u : ℂ) + Complex.I * v ∈ domain) →
      ‖realJet a reference u‖ ≤ constant

/-- An ordinary holomorphic test on its entire forward domain. Return to a
smaller box is individual to the test, rather than uniform over all tests. -/
structure OrdinaryTest (n : ℕ) (b : Space n) (N : ℕ) where
  domain : Set ℂ
  domain_open : IsOpen domain
  value : ℂ → ComplexSpace n
  holomorphic : AnalyticOnNhd ℂ value domain
  real_symmetric : ∀ z, z ∈ domain → star z ∈ domain →
    value (star z) = fun j => star (value z j)
  start : ℝ
  halfWidth : ℝ
  halfWidth_positive : 0 < halfWidth
  forward_domain : ∀ z : ℂ, start < z.re → |z.im| < halfWidth → z ∈ domain
  real_reference : ℝ → Space n
  real_agreement : ∀ u : ℝ, (u : ℂ) ∈ domain →
    value u = fun j => (real_reference u j : ℂ)
  return_to_germ : Tendsto (fun u : ℝ => value u) atTop
    (𝓝 (fun j => (b j : ℂ)))
  slow_jets : ∀ j (a : ℕ), 0 < a → a ≤ N →
    Tendsto (realJet a (fun u => (real_reference u j : ℂ))) atTop (𝓝 0)

/-- Uniform finite-jet control with a common small-jet modulus. The starting
point for return to a later, smaller box remains a function of the member. -/
structure ControlledFamily (ι : Type) (n : ℕ) (b : Space n) (N : ℕ) where
  test : ι → OrdinaryTest n b N
  backgroundCount : ℕ
  background : ι → Fin backgroundCount → ControlledBackground N
  commonBound : ℝ
  commonBound_positive : 0 < commonBound
  background_bound : ∀ i j, (background i j).constant ≤ commonBound
  smallJetModulus : ℝ → ℝ
  modulus_nonnegative : ∀ u, 0 ≤ smallJetModulus u
  modulus_zero : Tendsto smallJetModulus atTop (𝓝 0)
  jet_bound : ∀ i j (a : ℕ), 0 < a → a ≤ N → ∀ u : ℝ,
    (u : ℂ) ∈ (test i).domain →
      ‖realJet a (fun w => ((test i).real_reference w j : ℂ)) u‖ ≤ smallJetModulus u
  individual_return : ∀ W : Set (Space n), IsOpen W → b ∈ W →
    ∀ i, ∃ u₀ : ℝ, ∀ u, u₀ ≤ u → (test i).real_reference u ∈ W

end Hilbert16.Blueprint
