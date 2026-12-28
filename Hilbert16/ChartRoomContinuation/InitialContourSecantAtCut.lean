import Hilbert16.ChartRoomContinuation.InitialNormalizedContourRoot
import Hilbert16.ChartRoomContinuation.InitialWeakContourBracket
/-! # Closed contour brackets from a quantitative secant bound -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set

/-- A positive continuous coefficient in a forward secant inequality
preserves strict monotonicity at the cut. Weak opposed signs also extend
there, which suffices for a continuous contour root.
Source: `02-flags.tex:581–634`. -/
theorem initialContourRoot_at_cut_of_secant {cut : ℝ} {F : ℝ → ℝ → ℝ} {slope : ℝ → ℝ}
    (slopeContinuous : ContinuousAt slope cut) (positive : ∀ u, cut ≤ u → 0 < slope u)
    (joint : ∀ u t, cut ≤ u → t ∈ Icc (0 : ℝ) 1 →
      ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (u, t))
    (bounds : ∀ u, cut < u → ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a < b →
      slope u * (b - a) ≤ F u b - F u a)
    (signs : ∀ u, cut < u → F u 0 ≤ 0 ∧ 0 ≤ F u 1) :
    ∃ r : ℝ → ℝ, Continuous r ∧ (∀ u, u ≤ cut → r u = r cut) ∧
      ∀ u, cut ≤ u → r u ∈ Icc (0 : ℝ) 1 ∧ F u (r u) = 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, F u t = 0 → t = r u := by
  have slice (t : ℝ) (inside : t ∈ Icc (0 : ℝ) 1) : ContinuousAt (fun u => F u t) cut :=
    ContinuousAt.comp' (f := fun u : ℝ => (u, t)) (x := cut)
      (joint cut t le_rfl inside) (continuous_id.prodMk continuous_const).continuousAt
  have strict (u : ℝ) (past : cut ≤ u) : StrictMonoOn (F u) (Icc (0 : ℝ) 1) := by
    intro a ha b hb ab
    have slopeBound : slope u * (b - a) ≤ F u b - F u a := by
      rcases past.eq_or_lt with same | after
      · subst u
        exact initialContinuousAt_le_at_right_endpoint (S := cut)
          (f := fun u => slope u * (b - a)) (g := fun u => F u b - F u a)
          (slopeContinuous.mul continuousAt_const)
          ((slice b hb).sub (slice a ha)) (fun v hv => bounds v hv a b ha hb ab)
      · exact bounds u after a b ha hb ab
    exact sub_pos.mp ((mul_pos (positive u past) (sub_pos.mpr ab)).trans_le slopeBound)
  have closedSigns (u : ℝ) (past : cut ≤ u) : F u 0 ≤ 0 ∧ 0 ≤ F u 1 := by
    rcases past.eq_or_lt with same | after
    · subst u
      have zero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
      have one : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
      exact ⟨initialContinuousAt_le_at_right_endpoint (S := cut) (g := fun _ => 0)
        (slice 0 zero) continuousAt_const
        (fun v hv => (signs v hv).1),
        initialContinuousAt_le_at_right_endpoint (S := cut) (f := fun _ => 0)
          continuousAt_const (slice 1 one)
          (fun v hv => (signs v hv).2)⟩
    · exact signs u after
  exact initialContinuousContourRoot_closed_bracket joint strict closedSigns

#print axioms initialContourRoot_at_cut_of_secant

end Hilbert16.FramePolynomial.ChartRoomAssembly
