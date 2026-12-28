import Mathlib.Topology.Algebra.Ring.Real
import Hilbert16.ChartRoomContinuation.InitialClosedContourRoots
/-! # Closed-endpoint extension of a normalized contour equation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set
open scoped Topology

/-- A continuous inequality on the open forward range holds at its endpoint. -/
theorem initialContinuousAt_le_at_right_endpoint {S : ℝ} {f g : ℝ → ℝ}
    (cf : ContinuousAt f S) (cg : ContinuousAt g S)
    (openBound : ∀ u, S < u → f u ≤ g u) : f S ≤ g S := by
  have eventuallyBound : ∀ᶠ u in 𝓝[Ioi S] S, f u ≤ g u :=
    eventually_mem_nhdsWithin.mono fun u hu => openBound u hu
  exact le_of_tendsto_of_tendsto cf.continuousWithinAt cg.continuousWithinAt eventuallyBound

/-- Uniform slope and sign margins on normalized contour intervals give
a uniquely determined continuous root down to the prescribed cut.
Source: `02-flags.tex:288–295,581–634`. -/
theorem initialNormalizedContourRoot_at_cut {S : ℝ} {F : ℝ → ℝ → ℝ} {slope margin : ℝ}
    (slopePositive : 0 < slope) (marginPositive : 0 < margin)
    (joint : ∀ u t, S ≤ u → t ∈ Icc (0 : ℝ) 1 →
      ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (u, t))
    (monotone : ∀ u, S < u → ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a < b →
      slope * (b - a) ≤ F u b - F u a)
    (opposite : ∀ u, S < u → F u 0 ≤ -margin ∧ margin ≤ F u 1) :
    ∃ r : ℝ → ℝ, Continuous r ∧ (∀ u, u ≤ S → r u = r S) ∧
      ∀ u, S ≤ u → r u ∈ Ioo (0 : ℝ) 1 ∧ F u (r u) = 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, F u t = 0 → t = r u := by
  have continuousAtCut (t : ℝ) (inside : t ∈ Icc (0 : ℝ) 1) :
      ContinuousAt (fun u => F u t) S :=
    ContinuousAt.comp' (f := fun u : ℝ => (u, t)) (x := S)
      (joint S t le_rfl inside) (continuous_id.prodMk continuous_const).continuousAt
  have closedSlope (u : ℝ) (past : S ≤ u) (a b : ℝ)
      (aInside : a ∈ Icc (0 : ℝ) 1) (bInside : b ∈ Icc (0 : ℝ) 1) (lt : a < b) :
      slope * (b - a) ≤ F u b - F u a := by
    rcases past.eq_or_lt with same | after
    · subst u
      exact initialContinuousAt_le_at_right_endpoint (S := S)
        (f := fun _ => slope * (b - a)) (g := fun u => F u b - F u a) continuousAt_const
        ((continuousAtCut b bInside).sub (continuousAtCut a aInside))
        (fun v hv => monotone v hv a b aInside bInside lt)
    · exact monotone u after a b aInside bInside lt
  have closedSign (u : ℝ) (past : S ≤ u) : F u 0 ≤ -margin ∧ margin ≤ F u 1 := by
    rcases past.eq_or_lt with same | after
    · subst u
      have zero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
      have one : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
      exact ⟨initialContinuousAt_le_at_right_endpoint (S := S)
          (g := fun _ => -margin) (continuousAtCut 0 zero) continuousAt_const
          (fun v hv => (opposite v hv).1),
        initialContinuousAt_le_at_right_endpoint (S := S) (f := fun _ => margin)
          continuousAt_const (continuousAtCut 1 one)
          (fun v hv => (opposite v hv).2)⟩
    · exact opposite u after
  have strict (u : ℝ) (past : S ≤ u) : StrictMonoOn (F u) (Icc (0 : ℝ) 1) := by
    intro a ha b hb lt
    have positive := mul_pos slopePositive (sub_pos.mpr lt)
    linarith only [positive, closedSlope u past a b ha hb lt]
  obtain ⟨r, continuity, frozen, root⟩ := initialContinuousContourRoot_at_cut
    (cut := S) (lo := fun _ => 0) (hi := fun _ => 1) (F := F)
    (fun _ _ => zero_lt_one) continuousOn_const continuousOn_const
    (fun u t past a b => joint u t past ⟨a, b⟩) strict (fun u past => by
      obtain ⟨lower, upper⟩ := closedSign u past
      exact Or.inl ⟨lower.trans_lt (neg_neg_of_pos marginPositive), marginPositive.trans_le upper⟩)
  refine ⟨r, continuity, frozen, ?_⟩
  intro u past
  obtain ⟨inside, equation⟩ := root u past
  exact ⟨inside, equation, fun t ht he =>
    (strict u past).injOn ht ⟨inside.1.le, inside.2.le⟩ (he.trans equation.symm)⟩

#print axioms initialContinuousAt_le_at_right_endpoint
#print axioms initialNormalizedContourRoot_at_cut

end Hilbert16.FramePolynomial.ChartRoomAssembly
