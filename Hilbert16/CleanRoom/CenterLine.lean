import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterExpansion
import Hilbert16.CleanRoom.CenterLimit
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.VisibleExit
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The rescaled limit in the original independent ordinary direction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.VisibleCenter

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {d : ℕ} (f : Space d → ℝ) (j : Fin d)

theorem line_derivative (x : Space d) (t : ℝ) (i : ℕ)
    (analytic : AnalyticAt ℝ f (coordinateLine j x 1 t)) :
    iteratedDeriv i (fun v => f (coordinateLine j x 1 v)) t =
      ambientJet (List.replicate i j) f (coordinateLine j x 1 t) := by
  simpa only [one_pow,one_mul] using iteratedDeriv_coordinateLine j 1 t i analytic

/-- All derivatives here are taken in the original independent
coordinate. Restrict to the segment only after fixing the full
ordinary calculation and the center.
Source: `05-elimination.tex:710–743,766–790`. -/
theorem line_limit {m : ℕ} (hm : 1 < m)
    (x : ℕ → Space d) (h s : ℕ → ℝ) {g u K : ℝ} {γ : ℕ → ℝ}
    (room : Set (Space d)) (op : IsOpen room) (analytic : AnalyticOnNhd ℝ f room)
    (segment : ∀ a, ∀ t ∈ uIcc (0 : ℝ) (h a), coordinateLine j (x a) 1 t ∈ room)
    (bound : ∀ᶠ a in atTop, ∀ t ∈ uIcc (0 : ℝ) (h a),
      |ambientJet (List.replicate (m+1) j) f (coordinateLine j (x a) 1 t)| ≤ K)
    (gap : ∀ a, ambientJet (List.replicate (m-1) j) f (x a) = 0)
    (small : Tendsto h atTop (𝓝 0))
    (input : Tendsto (fun a =>
      ambientJet (List.replicate (m-1) j) f (coordinateLine j (x a) 1 (h a)) / s a)
      atTop (𝓝 u))
    (nonzero : g ≠ 0)
    (top : Tendsto (fun a => ambientJet (List.replicate m j) f (x a)) atTop (𝓝 g))
    (lower : ∀ i < m-1,
      Tendsto (fun a => ambientJet (List.replicate i j) f (x a) / s a ^ (m-i)) atTop (𝓝 (γ i))) :
    Tendsto (fun a => f (coordinateLine j (x a) 1 (h a)) / s a ^ m)
      atTop (𝓝 ((polynomial m g g⁻¹ γ).eval u)) := by
  let c := fun a => coordinateLine j (x a) 1
  let G := fun a => f ∘ c a
  have same (a : ℕ) (i : ℕ) (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) (h a)) :
      iteratedDeriv i (G a) t = ambientJet (List.replicate i j) f (c a t) :=
    line_derivative f j _ _ i (analytic _ (segment a t ht))
  have start (a i : ℕ) : iteratedDeriv i (G a) 0 = ambientJet (List.replicate i j) f (x a) := by
    simpa only [c,coordinateLine,zero_smul,add_zero] using same a i 0 left_mem_uIcc
  refine limit_of_segments hm G h (fun _ => 0) s (K := K) (γ := γ) ?_ ?_ ?_ ?_
    nonzero ?_ ?_
  · filter_upwards [bound] with a ha
    have line : AnalyticOnNhd ℝ (c a) Set.univ := by
      intro t _
      unfold c coordinateLine
      fun_prop
    exact ⟨c a ⁻¹' room,op.preimage (continuous_iff_continuousAt.mpr fun t =>
      (line t (mem_univ t)).continuousAt),
      fun t ht => (analytic _ ht).comp (line t (mem_univ t)),fun _ ht => segment a _ ht,
      fun t ht => by rw [same _ _ _ ht]; exact ha _ ht⟩
  · intro a
    rw [start,gap]
  · simpa only [sub_zero] using small
  · exact input.congr fun a => by simp only [same a _ (h a) right_mem_uIcc]; rfl
  · exact top.congr fun a => (start a m).symm
  · intro i hi
    exact (lower i hi).congr fun a => by simp only [start]

#print axioms line_limit

end Hilbert16.CleanRoom.VisibleCenter
