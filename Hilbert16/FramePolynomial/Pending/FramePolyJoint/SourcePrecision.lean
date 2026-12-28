import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
/-! # A common positive precision for a finite family of sources -/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {T : ControlledPacketTests F b R ι} {u : ℕ} {Z : Fin u → FrameAtom C}
  {seed : ∀ e i, PacketEvaluation (Z e).core (T.test i)}
  {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin u),
    PacketEvaluation (Z e).core T → Prop}

variable (B : FrameEstimates T u Z seed Good)

/-- One positive lower bound for all source precisions and cost comparisons. -/
theorem frameCommonSourcePrecision :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧ ∀ e, p₀ ≤ (B.bounds e).sourcePrecision := by
  classical
  let values : Finset ℝ := insert 1 (Finset.univ.image fun e : Fin u => (B.bounds e).sourcePrecision)
  have hne : values.Nonempty := Finset.insert_nonempty _ _
  let p₀ := values.inf' hne id
  refine ⟨p₀, ?_, Finset.inf'_le (s := values) id (Finset.mem_insert_self _ _), ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact one_pos
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
      exact (B.bounds e).sourcePrecision_positive
  · intro e
    exact Finset.inf'_le (s := values) id
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e)))

end Hilbert16.FramePolynomial
