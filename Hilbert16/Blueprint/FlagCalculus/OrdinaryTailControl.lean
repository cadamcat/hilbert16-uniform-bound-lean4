import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-! # Finite controls on later ordinary half-planes -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Cutting the domain retains the actual ordinary functions and supplies
finite real jet controls on the entire remaining domain.
Source: 04-calculus.tex:40–56,71–77. -/
structure OrdinaryTailControl {n N : ℕ} {b : Space n}
    (O : OrdinaryTest n b N) (s K : ℝ) (μ : VanishingModulus) where
  /-- The later ordinary test. Source: 04-calculus.tex:40–54. -/
  test : OrdinaryTest n b N
  /-- Only the left half-plane is removed. Source: 04-calculus.tex:71–77. -/
  domain : test.domain = O.domain ∩ {z | s < z.re}
  /-- The actual holomorphic function is retained globally. Source: 04-calculus.tex:40–42. -/
  value : test.value = O.value
  /-- The real reference is retained globally. Source: 04-calculus.tex:40–42. -/
  reference : test.real_reference = O.real_reference
  /-- The later start is prescribed. Source: 04-calculus.tex:46–54,71–77. -/
  start : test.start = s
  /-- The original strip width is retained. Source: 04-calculus.tex:46–54. -/
  halfWidth : test.halfWidth = O.halfWidth
  /-- Every requested real jet has one bound on the cut domain. Source: 04-calculus.tex:49–52. -/
  jet_bound : ∀ j a, a ≤ N → ∀ u : ℝ, (u : ℂ) ∈ test.domain →
    ‖realJet a (fun v => (test.real_reference v j : ℂ)) u‖ ≤ K
  /-- Positive jets have one vanishing modulus. Source: 04-calculus.tex:54–56. -/
  jet_small : ∀ j a, 0 < a → a ≤ N → ∀ u : ℝ, (u : ℂ) ∈ test.domain →
    ‖realJet a (fun v => (test.real_reference v j : ℂ)) u‖ ≤ μ.value u

/-- A single test admits finite tail controls; the onset may depend on that
test. Every later cut uses the same bound and modulus.
Source: 04-calculus.tex:40–56,71–77. -/
def OrdinaryTailControlStatement : Prop :=
  ∀ {n N : ℕ} {b : Space n} (O : OrdinaryTest n b N),
    ∃ s₀ K μ, O.start ≤ s₀ ∧ 0 < K ∧
      ∀ s : ℝ, s₀ ≤ s → Nonempty (OrdinaryTailControl O s K μ)

end Hilbert16.Blueprint
