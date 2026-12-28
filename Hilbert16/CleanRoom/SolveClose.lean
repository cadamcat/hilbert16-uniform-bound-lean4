import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.GraphInsert
import Hilbert16.CleanRoom.RegionCalculus
/-! # Close equations read along an affine map

Componentwise comparisons on whole balls about points `A` hold, for the
equations read along an affine map whose linear part has norm at most one,
on balls of the same size about any points mapped to `A`. This turns the
slot comparisons of the replay into the closeness of the solved equations
on the source balls of the root replay.
Source: `05-elimination.tex:319–332,528–556`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {a b w : ℕ} {ρ : ℕ → ℝ} {power : ℕ}

/-- Comparisons of vector maps on whole balls, read along an affine map. -/
theorem near_along_affine (Λ : Space a →L[ℝ] Space b) (hΛ : ‖Λ‖ ≤ 1) (c : ℕ → Space b)
    {F G : ℕ → Space b → Space w} {A : ℕ → Space b} {z₀ : ℕ → Space a}
    (hA : ∀ q, Λ (z₀ q) + c q = A q) {order T : ℕ}
    (near : ∀ l, NearIn A ρ power (fun _ => univ) order T (fun i y => F i y l)
      (fun i y => G i y l))
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    ∃ c' K : ℝ, 0 < c' ∧ 0 < K ∧ ∀ᶠ q in atTop, ∀ z ∈ ball (z₀ q) (c' * ρ q ^ power),
      ∀ j ≤ order, ‖iteratedFDeriv ℝ j (fun y => F q (Λ y + c q) - G q (Λ y + c q)) z‖ ≤
        K * ρ q ^ T := by
  obtain ⟨c', K, hc', hK, ev⟩ := NearIn.vector_ball near nonneg
  refine ⟨c', K, hc', hK, ?_⟩
  filter_upwards [ev] with q hq z hz j hj
  set H : Space b → Space w := fun y => F q y - G q y with hH
  have mem : ∀ y ∈ ball (z₀ q) (c' * ρ q ^ power), Λ y + c q ∈ ball (A q) (c' * ρ q ^ power) := by
    intro y hy
    rw [mem_ball, ← hA q, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
    refine lt_of_le_of_lt ((Λ.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hΛ)) ?_
    rw [← dist_eq_norm]
    exact hy
  set S : Set (Space b) := (fun y => y + c q) ⁻¹' ball (A q) (c' * ρ q ^ power) with hS
  have openS : IsOpen S := isOpen_ball.preimage (continuous_id.add continuous_const)
  have smooth : ContDiffOn ℝ j (fun y => H (y + c q)) S := fun y hy => by
    obtain ⟨⟨cf, cg⟩, -⟩ := hq (y + c q) hy
    have e : H = (fun y l => F q y l) - fun y l => G q y l := rfl
    have hd : ContDiffAt ℝ order H (y + c q) := by rw [e]; exact cf.sub cg
    have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ (order : WithTop ℕ∞) := by exact_mod_cast hj
    exact ((hd.of_le hj').comp y (contDiffAt_id.add contDiffAt_const)).contDiffWithinAt
  have inS : Λ z ∈ S := by
    show Λ z + c q ∈ ball (A q) (c' * ρ q ^ power)
    exact mem z hz
  have e : (fun y => F q (Λ y + c q) - G q (Λ y + c q)) = (fun y => H (y + c q)) ∘ Λ := rfl
  rw [e]
  refine (norm_iteratedFDeriv_comp_clm_le Λ hΛ openS smooth inS le_rfl).trans ?_
  rw [iteratedFDeriv_comp_add_right]
  have := (hq (Λ z + c q) (mem z hz)).2 j hj
  exact this

#print axioms near_along_affine

end Hilbert16.CleanRoom
