import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.CleanRoom.Recursion
/-! # The two numerical alternatives for a deferred floor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {δ : NumericalWidth} {v : ℕ → ℝ}

/-- Select a subsequence before any of the later flag additions.
The same indices are used for the numerical floor and the value.
Source: `05-elimination.tex:43–48,593–605`. -/
def alongFloor (δ : NumericalWidth) (s : ℕ → ℕ) (hs : StrictMono s) : NumericalWidth where
  value := δ.value ∘ s
  positive a := δ.positive (s a)
  small a := δ.small (s a)
  tends_zero := δ.tends_zero.comp hs.tendsto_atTop

theorem Visible.reindex (h : Visible δ v) (s : ℕ → ℕ) (hs : StrictMono s) :
    Visible (alongFloor δ s hs) (v ∘ s) := by
  obtain ⟨N,pos,bound⟩ := h
  exact ⟨N, pos, hs.tendsto_atTop.eventually bound⟩

theorem negligible_reindex (h : FloorNegligible δ v) (s : ℕ → ℕ) (hs : StrictMono s) :
    FloorNegligible (alongFloor δ s hs) (v ∘ s) :=
  fun N => hs.tendsto_atTop.eventually (h N)

/-- If no tail is negligible, some fixed floor power witnesses
visibility throughout a selected subsequence. -/
theorem floor_alternative (δ : NumericalWidth) (v : ℕ → ℝ) :
    FloorNegligible δ v ∨ ∃ (s : ℕ → ℕ) (hs : StrictMono s),
      Visible (alongFloor δ s hs) (v ∘ s) := by
  classical
  by_cases negligible : FloorNegligible δ v
  · exact Or.inl negligible
  right
  obtain ⟨N,hN⟩ := not_forall.mp negligible
  have often : ∃ᶠ i in atTop, δ.value i ^ N < |v i| := by
    intro no
    apply hN
    exact no.mono fun i hi => by rw [Real.norm_eq_abs]; exact le_of_not_gt hi
  obtain ⟨s,hs,h⟩ := extraction_of_frequently_atTop often
  refine ⟨s,hs,N+1,Nat.succ_pos _, Eventually.of_forall fun a => ?_⟩
  exact (pow_le_pow_of_le_one (δ.positive (s a)).le (δ.small _) (Nat.le_succ N)).trans (h a).le

theorem Visible.not_negligible (visible : Visible δ v) : ¬ FloorNegligible δ v := by
  intro small
  obtain ⟨K,_,lower⟩ := visible
  obtain ⟨i,hi,hu,hl⟩ := (lower.and ((small (K+1)).and
    (δ.tends_zero.eventually (gt_mem_nhds zero_lt_one)))).exists
  rw [Real.norm_eq_abs,pow_succ] at hu
  exact (mul_lt_of_lt_one_right (pow_pos (δ.positive i) K) hl).not_ge (hi.trans hu)

theorem Visible.nonzero (h : Visible δ v) : ∀ᶠ i in atTop, v i ≠ 0 := by
  obtain ⟨K,_,hl⟩ := h
  exact hl.mono fun i hi => abs_pos.mp ((pow_pos (δ.positive i) K).trans_le hi)

#print axioms floor_alternative
#print axioms Visible.not_negligible

end Hilbert16.CleanRoom
