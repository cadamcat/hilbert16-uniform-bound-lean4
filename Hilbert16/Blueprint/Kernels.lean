import Hilbert16.Blueprint.Systems
/-!
# Independent terminal kernels and endpoint graphs

Physical argument ties are imposed after choosing an open independent-argument
kernel. An ambient rewriting is an identity of the old kernel on an open set,
so it retains the information needed by old independent derivatives.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Distinct roles are retained even when their physical values are tied. -/
inductive ArgumentRole where
  | clock
  | fieldParameter
  | profileParameter
  | amplitude
  | inputState
  | boundedRatio
  deriving DecidableEq

/-- The four analytic passage classes. -/
inductive KernelKind where
  | ordinary
  | additive
  | oneRate
  | mixed
  deriving DecidableEq

/-- An actual scalar ODE transfer on an open set of independent arguments,
with explicit finite margins and larger analytic/existence room. -/
structure ScalarKernel (a : ℕ) where
  kind : KernelKind
  role : Fin a → ArgumentRole
  domain : Set (Space a)
  domain_open : IsOpen domain
  marginCount : ℕ
  margin : Fin marginCount → Space a → ℝ
  margin_analytic : ∀ j, AnalyticOnNhd ℝ (margin j) domain
  margin_positive : ∀ p ∈ domain, ∀ j, 0 < margin j p
  positive_margin_complete : ∀ (p : ℕ → Space a) (b : Space a),
    (∀ k, p k ∈ domain) → Tendsto p atTop (𝓝 b) →
    (∀ j, ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ margin j (p k)) → b ∈ domain
  stateDomain : Set (Space a × ℝ × ℝ)
  stateDomain_open : IsOpen stateDomain
  field : Space a × ℝ × ℝ → ℝ
  field_analytic : AnalyticOnNhd ℝ field stateDomain
  input : Space a → ℝ
  input_analytic : AnalyticOnNhd ℝ input domain
  solution : Space a → ℝ → ℝ
  solution_initial : ∀ p ∈ domain, solution p 0 = input p
  solution_room : ∀ p ∈ domain, ∀ t ∈ Icc (0 : ℝ) 1,
    (p, t, solution p t) ∈ stateDomain
  solution_derivative : ∀ p ∈ domain, ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivAt (solution p) (field (p, t, solution p t)) t
  transfer : Space a → ℝ
  transfer_identity : ∀ p ∈ domain, transfer p = solution p 1
  transfer_analytic : AnalyticOnNhd ℝ transfer domain

/-- A physical passage identity before setting its mismatch to zero.
The base variables include independently proposed endpoints; the parameter
slots tied to them remain graph variables. -/
structure TerminalPresentation (n a : ℕ) where
  kernel : ScalarKernel a
  arguments : RegularGraph n a
  argument_admissible : ∀ x ∈ arguments.base, arguments.branch x ∈ kernel.domain
  outputCoordinate : Space n → ℝ
  output_analytic : AnalyticOnNhd ℝ outputCoordinate arguments.base
  physicalMismatch : Space n → ℝ
  mismatch_analytic : AnalyticOnNhd ℝ physicalMismatch arguments.base
  tied_identity : ∀ x ∈ arguments.base,
    physicalMismatch x = outputCoordinate x - kernel.transfer (arguments.branch x)

end Hilbert16.Blueprint
