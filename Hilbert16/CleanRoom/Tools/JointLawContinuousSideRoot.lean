import Mathlib.Topology.Algebra.Ring.Real
import Hilbert16.FlagContours.MonoRoot
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
/-! # A continuous side root allowed at the outer endpoint -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagContours

open Set
open scoped Topology

/-- A strictly increasing side function whose inner value is negative
and outer value is nonnegative has a continuous root on the same
interval, including the case of equality at the outer endpoint.
Source: 02-flags.tex:602–630; 03-separation.tex:43–54. -/
theorem continuous_side_root {S : ℝ} {lo hi : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (order : ∀ u, S < u → lo u < hi u)
    (lower : ContinuousOn lo (Ioi S)) (upper : ContinuousOn hi (Ioi S))
    (continuous : ∀ u t, S < u → lo u ≤ t → t ≤ hi u →
      ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (u, t))
    (strict : ∀ u, S < u → StrictMonoOn (F u) (Icc (lo u) (hi u)))
    (signs : ∀ u, S < u → F u (lo u) < 0 ∧ 0 ≤ F u (hi u)) :
    ∃ r : ℝ → ℝ, (∀ u, S < u → r u ∈ Ioc (lo u) (hi u) ∧ F u (r u) = 0) ∧ ContinuousOn r (Ioi S) := by
  let g (u t : ℝ) : ℝ := F u (min t (hi u)) + max (t - hi u) 0
  have cont (u t : ℝ) (past : S < u) (above : lo u ≤ t) (_ : t ≤ hi u + 1) :
      ContinuousAt (fun p : ℝ × ℝ => g p.1 p.2) (u, t) := by
    have endAt : ContinuousAt hi u := upper.continuousAt (isOpen_Ioi.mem_nhds past)
    have upperPoint : ContinuousAt (fun p : ℝ × ℝ => hi p.1) (u, t) := endAt.comp continuousAt_fst
    have clipped : ContinuousAt (fun p : ℝ × ℝ => min p.2 (hi p.1)) (u, t) := continuousAt_snd.min upperPoint
    have outer := continuous u (min t (hi u)) past (le_min above (order u past).le) (min_le_right _ _)
    exact (outer.comp (f := fun p : ℝ × ℝ => (p.1, min p.2 (hi p.1)))
      (continuousAt_fst.prodMk clipped)).add ((continuousAt_snd.sub upperPoint).max continuousAt_const)
  have increasing (u : ℝ) (past : S < u) : StrictMonoOn (g u) (Icc (lo u) (hi u + 1)) := by
    intro x hx y hy xy
    have inside {t : ℝ} (h : lo u ≤ t) : min t (hi u) ∈ Icc (lo u) (hi u) :=
      ⟨le_min h (order u past).le, min_le_right _ _⟩
    have left := (strict u past).monotoneOn (inside hx.1) (inside hy.1) (min_le_min_right _ xy.le)
    have right := max_le_max_right 0 (sub_le_sub_right xy.le (hi u))
    by_cases interior : x < hi u
    · have h : min x (hi u) < min y (hi u) := (min_eq_left interior.le).symm ▸ lt_min xy interior
      exact add_lt_add_of_lt_of_le ((strict u past) (inside hx.1) (inside hy.1) h) right
    · have fromEnd : hi u ≤ x := le_of_not_gt interior
      have h : max (x - hi u) 0 < max (y - hi u) 0 := by
        rw [max_eq_left (sub_nonneg.mpr fromEnd), max_eq_left (sub_nonneg.mpr (fromEnd.trans xy.le))]
        linarith
      exact add_lt_add_of_le_of_lt left h
  have extendedSigns (u : ℝ) (past : S < u) : g u (lo u) < 0 ∧ 0 < g u (hi u + 1) := by
    refine ⟨?_, ?_⟩
    · simpa only [g, min_eq_left (order u past).le, max_eq_right (sub_nonpos.mpr (order u past).le),
        add_zero] using (signs u past).1
    · have h : hi u ≤ hi u + 1 := by linarith
      simp only [g, min_eq_right h, show hi u + 1 - hi u = 1 by ring, max_eq_left zero_le_one]
      linarith [(signs u past).2]
  obtain ⟨r, roots, steady⟩ := continuous_root (F := g) (hi := fun u => hi u + 1)
    (fun u past => by linarith [order u past]) lower (upper.add continuousOn_const) cont increasing
    (fun u past => Or.inl (extendedSigns u past))
  refine ⟨r, fun u past => ?_, steady⟩
  obtain ⟨hr, hz⟩ := roots u past
  have under : r u ≤ hi u := by
    by_contra! beyond
    have z : F u (hi u) + (r u - hi u) = 0 := by
      simpa only [g, min_eq_right beyond.le, max_eq_left (sub_nonneg.mpr beyond.le)] using hz
    linarith [(signs u past).2]
  exact ⟨⟨hr.1, under⟩, by
    simpa only [g, min_eq_left under, max_eq_right (sub_nonpos.mpr under), add_zero] using hz⟩

#print axioms continuous_side_root

end Hilbert16.FlagContours
