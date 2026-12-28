import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComposeJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Pullback of a differentiated error through an actual suffix -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k N : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {order : ℕ} {f : Space (D.n + D.k) → Space N}

/-- The fixed constant depends only on the derivative order and
the inner forward bounds, uniformly in the outer error. This also
controls the undifferentiated comparison.
Source: `05-elimination.tex:264–281,307–332,383–386`. -/
theorem ForwardJets.error (jets : D.ForwardJets f order)
    (smooth : ∀ᶠ x in D.sourceFilter, AnalyticAt ℝ f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Space N → ℝ) (W : Space (D.n + D.k) → ℝ),
      (∀ᶠ x in D.sourceFilter, AnalyticAt ℝ g (f x) ∧
        ∀ j ≤ order, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ W x) →
      ∀ᶠ x in D.sourceFilter, ∀ j ≤ order, ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ C * W x := by
  obtain ⟨K, _, bound⟩ := jets
  obtain ⟨C, hC, comp⟩ := scheduled_compose_jets
    (E := Space (D.n + D.k)) (V := Space N) (W := ℝ) order (le_max_left 1 K)
  refine ⟨max C 1, hC.trans_le (le_max_left _ _), ?_⟩
  intro g W outer
  filter_upwards [bound, smooth, outer] with x inner an h j hj
  have pos := (norm_nonneg _).trans (h.2 0 (Nat.zero_le _))
  rcases Nat.eq_zero_or_pos j with rfl | positive
  · have zero := h.2 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at zero ⊢
    exact zero.trans (le_mul_of_one_le_left pos (le_max_right _ _))
  · exact (comp _ pos f g x an.contDiffAt h.1.contDiffAt
      (fun i a b => (inner i a b).trans (le_max_right _ _)) (fun i _ => h.2 i) j positive hj).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) pos)

#print axioms ForwardJets.error

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
