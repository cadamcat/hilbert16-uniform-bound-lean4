import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.CleanRoom.Calculus.ScheduledFringeMaximum
/-! # The part of a disc beyond the entering join

Write the upper edge of the collar using the lower edge of the
following room. This gives a continuous defining function without
a separate regularity assumption on the collar width.
Source: `03-separation.tex:115–147,959–1058`,
`04-calculus.tex:407–429,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j q : Fin m}
  {z v : ℂ} {r : ℝ} {a : ℝ → ℝ}

def fringeFloor (G : AngularGeometry P) (s : Bool) (j q : Fin m) (t : ℝ) :=
  2 * (G.room s j).good t - (G.room s q).lower t

theorem fringeFloor_continuous (G : AngularGeometry P) (s : Bool) (j q : Fin m) :
    Continuous (fringeFloor G s j q) :=
  (continuous_const.mul (G.room s j).continuous_good).sub (G.room s q).continuous_lower

theorem fringeFloor_eq (G : AngularGeometry P) (s : Bool) (next : j.val + 1 = q.val)
    {t : ℝ} (past : G.commonStart < t) :
    fringeFloor G s j q t = (G.room s j).good t + (G.room s j).collarWidth t := by
  have pos : 0 < q.val := by omega
  have earlier : (⟨q.val - 1, by omega⟩ : Fin m) = j := Fin.ext (by simp only; omega)
  rw [fringeFloor, G.entering_boundary s q pos t past, earlier]
  ring

def fringeDisc (s : Bool) (z : ℂ) (r : ℝ) (a : ℝ → ℝ) :=
  Metric.ball z r ∩ {v : ℂ | a v.re < signedHeight s v}

theorem fringeDisc_open (s : Bool) (z : ℂ) (r : ℝ) (cont : Continuous a) :
    IsOpen (fringeDisc s z r a) :=
  Metric.isOpen_ball.inter (isOpen_lt (cont.comp Complex.continuous_re)
    (continuous_const.mul Complex.continuous_im))

theorem fringeDisc_closed (cont : Continuous a) (hv : v ∈ closure (fringeDisc s z r a)) :
    ‖v - z‖ ≤ r ∧ a v.re ≤ signedHeight s v :=
  ⟨by
    rw [← dist_eq_norm, ← Metric.mem_closedBall]
    exact Metric.closure_ball_subset_closedBall (closure_mono inter_subset_left hv),
    closure_lt_subset_le (cont.comp Complex.continuous_re) (continuous_const.mul Complex.continuous_im)
      (closure_mono inter_subset_right hv)⟩

theorem fringeDisc_frontier (cont : Continuous a) (hv : v ∈ frontier (fringeDisc s z r a)) :
    signedHeight s v = a v.re ∨ ‖v - z‖ = r := by
  obtain ⟨near, above⟩ := fringeDisc_closed cont (frontier_subset_closure hv)
  rcases above.eq_or_lt with same|high
  · exact Or.inl same.symm
  right
  refine near.eq_or_lt.resolve_right fun inside => ?_
  rw [(fringeDisc_open _ _ _ cont).frontier_eq] at hv
  exact hv.2 ⟨by rwa [Metric.mem_ball, dist_eq_norm], high⟩

theorem fringeDisc_shape (cont : Continuous a)
    (low : ∀ t, |t - z.re| ≤ r → signedHeight s z ≤ a t + r / 8)
    (hv : v ∈ closure (fringeDisc s z r a)) :
    ‖v - z‖ ≤ r ∧ -(r / 8) ≤ signedHeight s (v - z) := by
  obtain ⟨near, above⟩ := fringeDisc_closed cont hv
  have cut := low v.re ((Complex.abs_re_le_norm (v - z)).trans near)
  refine ⟨near, ?_⟩
  rw [signedHeight, Complex.sub_im, mul_sub]
  unfold signedHeight at above cut
  linarith

#print axioms fringeFloor_eq
#print axioms fringeDisc_frontier
#print axioms fringeDisc_shape

end Hilbert16.CleanRoom.Route
