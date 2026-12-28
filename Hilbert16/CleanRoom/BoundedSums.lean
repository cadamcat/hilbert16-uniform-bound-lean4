import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LogRemainder
/-! # Finite sums and products on ordinary neighborhoods -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula.BoundedNear

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n k : ℕ} {a : ℕ → Space (n+k)} {b : Space n}
  {f g : Space (n+k) → ℝ}

theorem add (h : BoundedNear a b f) (j : BoundedNear a b g) :
    BoundedNear a b (fun x => f x + g x) := by
  obtain ⟨r,C,hr,hC,hf⟩ := h
  obtain ⟨s,D,hs,hD,hg⟩ := j
  refine ⟨min r s,C+D,lt_min hr hs,add_pos hC hD,?_⟩
  filter_upwards [hf,hg] with u hu hv t ht
  exact (abs_add_le _ _).trans (add_le_add
    (hu t (ball_subset_ball (min_le_left _ _) ht))
    (hv t (ball_subset_ball (min_le_right _ _) ht)))

theorem mul (h : BoundedNear a b f) (j : BoundedNear a b g) :
    BoundedNear a b (fun x => f x * g x) := by
  obtain ⟨r,C,hr,hC,hf⟩ := h
  obtain ⟨s,D,hs,hD,hg⟩ := j
  refine ⟨min r s,C*D,lt_min hr hs,mul_pos hC hD,?_⟩
  filter_upwards [hf,hg] with u hu hv t ht
  rw [abs_mul]
  exact mul_le_mul (hu t (ball_subset_ball (min_le_left _ _) ht))
    (hv t (ball_subset_ball (min_le_right _ _) ht)) (abs_nonneg _) hC.le

theorem sum {ι : Type} (s : Finset ι) (v : ι → Space (n+k) → ℝ)
    (bounds : ∀ i ∈ s, BoundedNear a b (v i)) :
    BoundedNear a b (fun x => ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact bounded_ordinary (v := fun _ => 0) continuousAt_const _
  | @insert i s fresh ih =>
    simp only [Finset.sum_insert fresh]
    exact (bounds i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => bounds j (Finset.mem_insert_of_mem hj))

#print axioms add
#print axioms mul
#print axioms sum

end Hilbert16.CleanRoom.PacketFormula.BoundedNear
