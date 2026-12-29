import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ModifiedTargets
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
/-! # Uniform ordinary jets at retained free anchors -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- Convergence along successively reselected actual targets is enough
for the full ordinary room. A failing sequence is itself one of the
admissible selections before any further subsequence is taken.
Source: `04-calculus.tex:561–586,675–687`. -/
theorem eventually_uniform_of_reselected_targets {X E : Type} [SeminormedAddCommGroup E]
    (room : ℕ → Set X) (error : ℕ → X → E)
    (every : ∀ (seq : ℕ → ℕ), StrictMono seq → ∀ select : ℕ → X, (∀ a, select a ∈ room (seq a)) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧ Tendsto (fun a => error (seq (sub a)) (select (sub a))) atTop (𝓝 0))
    {ε : ℝ} (positive : 0 < ε) : ∀ᶠ a in atTop, ∀ x ∈ room a, ‖error a x‖ < ε := by
  by_contra fail
  have bad : ∃ᶠ a in atTop, ∃ x ∈ room a, ε ≤ ‖error a x‖ :=
    (Filter.not_eventually.mp fail).mono fun a ha => by
      push Not at ha
      obtain ⟨x, hx, errorLarge⟩ := ha
      exact ⟨x, hx, errorLarge⟩
  obtain ⟨seq, strict, failAt⟩ := extraction_of_frequently_atTop bad
  choose pick admitted diverges using failAt
  obtain ⟨sub, _, tends⟩ := every seq strict pick admitted
  have small := tends.eventually (Metric.ball_mem_nhds (0 : E) positive)
  obtain ⟨a, ha⟩ := small.exists
  exact (not_lt_of_ge (diverges (sub a))) (by simpa only [Metric.mem_ball, dist_zero_right] using ha)

end Hilbert16.CleanRoom
