import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.PacketRequestWitness
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.UniformFamilies
/-!
# A seed request without joins and with its ordinary room in a given neighborhood

A request with no retained join whose ordinary room is a small ball room about the germ.
Source: 03-separation.tex:91–112,1128–1147,1288–1299.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- The flag signature does not occur in the statement, so the request is the ambient witness of
`Hilbert16.ExactZeroCharts.packet_request_nonempty` with its join list emptied. For a neighbourhood
`K` of `x₀ := fun j => (b j : ℂ)` take `r > 0` with `ball x₀ r ⊆ K` (`Metric.mem_nhds_iff`).
Ball room: smaller := ball x₀ (r/4), larger := ball x₀ (r/2), slack := r/8 (open, convex
`convex_ball`, germ inside, compact closure `isCompact_closedBall` via
`Metric.closure_ball_subset_closedBall`, closure ⊆ larger, slack balls inside larger), as in the
terminal room construction. Then `larger ⊆ ball x₀ r ⊆ K`. -/
/-- A request without retained joins whose larger ordinary room lies in a given neighborhood of the
germ. Source: 03-separation.tex:91–112,1128–1147,1288–1299. -/
theorem exists_first_leaf_seed_request (K : Set (ComplexSpace n))
    (hK : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ ∧ R₀.ordinary.larger ⊆ K := by
  classical
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp hK
  let x₀ : ComplexSpace n := fun j => (b j : ℂ)
  let R₀ := Classical.choice (Hilbert16.ExactZeroCharts.packet_request_nonempty m n k b)
  have hclosed : ∀ x ∈ closure (Metric.ball x₀ (r / 4)), dist x x₀ ≤ r / 4 :=
    fun x hx => Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
  refine ⟨{ R₀ with
      retainedJoins := ∅
      ordinary :=
        { smaller := Metric.ball x₀ (r / 4)
          larger := Metric.ball x₀ (r / 2)
          smaller_open := Metric.isOpen_ball
          larger_open := Metric.isOpen_ball
          smaller_convex := convex_ball _ _
          larger_convex := convex_ball _ _
          contains_germ := Metric.mem_ball_self (by positivity)
          compact_closure := (isCompact_closedBall x₀ (r / 4)).of_isClosed_subset
            isClosed_closure Metric.closure_ball_subset_closedBall
          larger_compact_closure := by
            apply (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
            exact Metric.closure_ball_subset_closedBall
          closure_inside := fun x hx =>
            Metric.closedBall_subset_ball (by linarith)
              (Metric.closure_ball_subset_closedBall hx)
          slack := r / 8
          slack_positive := by positivity
          slack_ball := ?_ } }, ?_, ?_⟩
  · intro x hx z hz
    have hx' := hclosed x hx
    have hz' := Metric.mem_ball.mp hz
    rw [Metric.mem_ball]
    have ht := dist_triangle z x x₀
    linarith
  · rfl
  · intro z hz
    exact hrK (Metric.ball_subset_ball (by linarith) hz)

end Hilbert16.Separation
