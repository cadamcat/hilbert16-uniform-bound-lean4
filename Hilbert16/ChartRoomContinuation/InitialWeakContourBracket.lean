import Mathlib.Topology.Algebra.Ring.Real
import Hilbert16.ChartRoomContinuation.InitialClosedContourRoots
/-! # A continuous contour root with a closed sign bracket -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.PackageProofs.RetainedContours

/-- A strictly monotone contour equation on the normalized unit interval
has a continuous root when either bracket value can vanish. The extension
is frozen to the root at the cut for earlier arguments.
Source: `02-flags.tex:581–634`. -/
theorem initialContinuousContourRoot_closed_bracket {cut : ℝ} {F : ℝ → ℝ → ℝ}
    (joint : ∀ u t, cut ≤ u → t ∈ Icc (0 : ℝ) 1 →
      ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (u, t))
    (monotone : ∀ u, cut ≤ u → StrictMonoOn (F u) (Icc (0 : ℝ) 1))
    (signs : ∀ u, cut ≤ u → F u 0 ≤ 0 ∧ 0 ≤ F u 1) :
    ∃ r : ℝ → ℝ, Continuous r ∧ (∀ u, u ≤ cut → r u = r cut) ∧
      ∀ u, cut ≤ u → r u ∈ Icc (0 : ℝ) 1 ∧ F u (r u) = 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, F u t = 0 → t = r u := by
  let clamp (t : ℝ) := max 0 (min 1 t)
  let excess (t : ℝ) := t - clamp t
  let extended (u t : ℝ) := F u (clamp t) + excess t
  have inside (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have fixed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : clamp t = t := by
    dsimp only [clamp]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have clampMonotone : Monotone clamp := fun _ _ h => max_le_max_left 0 (min_le_min_left 1 h)
  have excessEq (t : ℝ) : excess t = min t 0 + max (t - 1) 0 := by
    dsimp only [excess, clamp]
    rcases le_total t 0 with h | h
    · have hOne := h.trans zero_le_one
      rw [min_eq_right hOne, max_eq_left h, min_eq_left h, max_eq_right (by linarith only [h])]
      ring
    · rcases le_total t 1 with hOne | hOne
      · rw [min_eq_right hOne, max_eq_right h, min_eq_right h, max_eq_right (by linarith only [hOne])]
        ring
      · rw [min_eq_left hOne, max_eq_right zero_le_one, min_eq_right h, max_eq_left (sub_nonneg.mpr hOne)]
        ring
  have excessMonotone : Monotone excess := by
    intro a b ab
    rw [excessEq, excessEq]
    exact add_le_add (min_le_min_right 0 ab) (max_le_max_right 0 (sub_le_sub_right ab 1))
  have strict (u : ℝ) (late : cut ≤ u) : StrictMono (extended u) := by
    intro a b ab
    rcases eq_or_lt_of_le (clampMonotone ab.le) with same | ordered
    · have gap : excess a < excess b := by dsimp only [excess]; linarith only [same, ab]
      exact add_lt_add_of_le_of_lt (by rw [same]) gap
    · exact add_lt_add_of_lt_of_le (monotone u late (inside a) (inside b) ordered) (excessMonotone ab.le)
  have extendedContinuous (u t : ℝ) (late : cut ≤ u) :
      ContinuousAt (fun z : ℝ × ℝ => extended z.1 z.2) (u, t) := by
    have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have map : Continuous (fun z : ℝ × ℝ => (z.1, clamp z.2)) :=
      continuous_fst.prodMk (hc.comp continuous_snd)
    have h := ContinuousAt.comp' (f := fun z : ℝ × ℝ => (z.1, clamp z.2)) (x := (u, t))
      (joint u (clamp t) late (inside t)) map.continuousAt
    exact h.add ((continuous_id.sub hc).comp continuous_snd).continuousAt
  have atZero (u : ℝ) : extended u 0 = F u 0 := by norm_num [extended, excess, clamp]
  have atOne (u : ℝ) : extended u 1 = F u 1 := by norm_num [extended, excess, clamp]
  obtain ⟨r, continuity, freeze, root⟩ := initialContinuousContourRoot_at_cut
    (cut := cut) (lo := fun _ => -1) (hi := fun _ => 2) (F := extended)
    (fun _ _ => by norm_num) continuousOn_const continuousOn_const
    (fun u t late _ _ => extendedContinuous u t late)
    (fun u late => (strict u late).strictMonoOn (Icc (-1) 2))
    (fun u late => by
      have lower := (strict u late) (show (-1 : ℝ) < 0 by norm_num)
      have upper := (strict u late) (show (1 : ℝ) < 2 by norm_num)
      rw [atZero] at lower
      rw [atOne] at upper
      exact Or.inl ⟨lower.trans_le (signs u late).1, (signs u late).2.trans_lt upper⟩)
  refine ⟨r, continuity, freeze, ?_⟩
  intro u late
  have equation := (root u late).2
  have lower : 0 ≤ r u := by
    by_contra! h
    have order := (strict u late) h
    rw [equation, atZero] at order
    exact (not_lt_of_ge (signs u late).1) order
  have upper : r u ≤ 1 := by
    by_contra! h
    have order := (strict u late) h
    rw [equation, atOne] at order
    exact (not_lt_of_ge (signs u late).2) order
  have admitted : r u ∈ Icc (0 : ℝ) 1 := ⟨lower, upper⟩
  have correct : F u (r u) = 0 := by simpa [extended, excess, fixed (r u) admitted] using equation
  exact ⟨admitted, correct, fun t ht eq => (monotone u late).injOn ht admitted (eq.trans correct.symm)⟩

#print axioms initialContinuousContourRoot_closed_bracket

end Hilbert16.FramePolynomial.ChartRoomAssembly
