import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.SimpleZero.Readings
/-!
# Ball covers of the realized arguments and the reading operations

A compact set inside an open set is covered by finitely many balls whose
doubled balls stay in the open set. Every function analytic on the open set
is then a bounded analytic operation on each of these balls. For the
linearized form this gives the operations reading the clock correction
`H / b̄`, the profile factors `exp(r_j H / b̄)`, the coefficient `b̄` and the
linear state `ψ`.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric

/-- Finitely many balls with doubled balls in an open set cover a compact
subset. -/
theorem exists_dom_ball_cover {m : ℕ} {K U : Set (Space m)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (n : ℕ) (c : Fin n → Space m) (ρ : Fin n → ℝ), (∀ i, 0 < ρ i) ∧
      (∀ i, ball (c i) (2 * ρ i) ⊆ U) ∧ ∀ x ∈ K, ∃ i, x ∈ ball (c i) (ρ i) := by
  classical
  have hloc : ∀ x ∈ K, ∃ ρ > 0, ball x (2 * ρ) ⊆ U := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
    exact ⟨ε / 2, by positivity, by rw [show 2 * (ε / 2) = ε by ring]; exact hball⟩
  choose ρf hρf hρU using hloc
  obtain ⟨t, hcov⟩ := hK.elim_finite_subcover (fun x : K => ball x.1 (ρf x.1 x.2))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hρf x hx)⟩)
  set e := t.equivFin with he
  refine ⟨t.card, fun i => (e.symm i).1.1, fun i => ρf (e.symm i).1.1 (e.symm i).1.2,
    fun i => hρf _ _, fun i => hρU _ _, ?_⟩
  intro x hx
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (hcov hx)
  exact ⟨e ⟨y, hyt⟩, by simpa [he] using hxy⟩

/-- A function analytic on an open set as a bounded analytic operation on a
ball whose double lies in the set. -/
def opOn {m : ℕ} {U : Set (Space m)} (f : Space m → ℝ) (hf : AnalyticOnNhd ℝ f U)
    (c : Space m) (ρ : ℝ) (hρ : 0 < ρ) (hc : ball c (2 * ρ) ⊆ U) : BoundedAnalyticOperation m where
  center := c
  radius := ρ
  radius_positive := hρ
  value := f
  analytic := hf.mono hc

end Hilbert16.BoxKernels
