import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-! # Taylor centres of two real curves with one complex value

Two real curves that take the same complex value at the height `v` differ by a multiple of
`w ^ 2 + v ^ 2`. The Taylor polynomial of a product with this factor vanishes at `i v` up to
its two highest coefficients. Consequently the Taylor centres of a function along the two
curves differ by the full power of the height, with a coefficient that is small when the
curves move slowly.
Source: `04-calculus.tex:664–669,825–855,927–939`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

/-- For a function smooth in two real variables, a time jet at the origin is differentiated in
the parameter under the jet. -/
theorem hasDerivAt_parameter_jet (a : ℕ) {g : ℝ × ℝ → ℂ} {l : ℝ} (smooth : ContDiffAt ℝ ∞ g (l, 0)) :
    HasDerivAt (fun s => iteratedDeriv a (fun w => g (s, w)) 0)
      (iteratedDeriv a (fun w => deriv (fun s => g (s, w)) l) 0) l := by
  induction a generalizing g with
  | zero =>
    simp only [iteratedDeriv_zero]
    have inner : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) (1, 0) l := (hasDerivAt_id l).prodMk (hasDerivAt_const _ _)
    exact ((smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt l inner).differentiableAt.hasDerivAt
  | succ a ih =>
    let g' : ℝ × ℝ → ℂ := fun p => deriv (fun w => g (p.1, w)) p.2
    have near : ∀ᶠ p in 𝓝 (l, (0 : ℝ)), ContDiffAt ℝ 2 g p :=
      (show ContDiffAt ℝ 2 g (l, 0) from by exact_mod_cast contDiffAt_infty.mp smooth 2).eventually (by simp)
    have space (p : ℝ × ℝ) (hp : ContDiffAt ℝ 2 g p) :
        HasDerivAt (fun w => g (p.1, w)) (fderiv ℝ g p (0, 1)) p.2 := by
      have inner : HasDerivAt (fun w : ℝ => (p.1, w)) (0, 1) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      exact (hp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2 inner
    have time (p : ℝ × ℝ) (hp : ContDiffAt ℝ 2 g p) :
        HasDerivAt (fun s => g (s, p.2)) (fderiv ℝ g p (1, 0)) p.1 := by
      have inner : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
      exact (hp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1 inner
    have first : g' =ᶠ[𝓝 (l, 0)] fun p => fderiv ℝ g p (0, 1) := near.mono fun p hp => (space p hp).deriv
    have smooth' : ContDiffAt ℝ ∞ g' (l, 0) :=
      (((smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)).congr_of_eventuallyEq first
    have step := ih smooth'
    have left (s : ℝ) : iteratedDeriv (a + 1) (fun w => g (s, w)) 0 = iteratedDeriv a (fun w => g' (s, w)) 0 := by
      rw [iteratedDeriv_succ']
    have mixed : ∀ᶠ p in 𝓝 (l, (0 : ℝ)),
        deriv (fun w => deriv (fun s => g (s, w)) p.1) p.2 = deriv (fun s => g' (s, p.2)) p.1 := by
      have twice : ∀ᶠ p in 𝓝 (l, (0 : ℝ)), ∀ᶠ r in 𝓝 p, ContDiffAt ℝ 2 g r := eventually_eventually_nhds.mpr near
      filter_upwards [near, twice] with p hp around
      have second : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) p :=
        ((hp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have vertical : HasDerivAt (fun w : ℝ => (p.1, w)) (0, 1) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      have horizontal : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
      have alongTime : (fun w => deriv (fun s => g (s, w)) p.1) =ᶠ[𝓝 p.2] fun w => fderiv ℝ g (p.1, w) (1, 0) :=
        (vertical.continuousAt.eventually around).mono fun w hw => (time (p.1, w) hw).deriv
      have alongSpace : (fun s => g' (s, p.2)) =ᶠ[𝓝 p.1] fun s => fderiv ℝ g (s, p.2) (0, 1) :=
        (horizontal.continuousAt.eventually around).mono fun s hs => (space (s, p.2) hs).deriv
      rw [alongTime.deriv_eq, alongSpace.deriv_eq]
      have h₁ : HasDerivAt (fun w => fderiv ℝ g (p.1, w) (1, 0)) (fderiv ℝ (fderiv ℝ g) p (0, 1) (1, 0)) p.2 := by
        have h := second.comp_hasDerivAt p.2 vertical
        simpa using h.clm_apply (hasDerivAt_const p.2 ((1, 0) : ℝ × ℝ))
      have h₂ : HasDerivAt (fun s => fderiv ℝ g (s, p.2) (0, 1)) (fderiv ℝ (fderiv ℝ g) p (1, 0) (0, 1)) p.1 := by
        have h := second.comp_hasDerivAt p.1 horizontal
        simpa using h.clm_apply (hasDerivAt_const p.1 ((0, 1) : ℝ × ℝ))
      rw [h₁.deriv, h₂.deriv]
      exact (hp.isSymmSndFDerivAt (by simp)) (0, 1) (1, 0)
    have slice : ContinuousAt (fun w : ℝ => (l, w)) 0 := by fun_prop
    have right : iteratedDeriv (a + 1) (fun w => deriv (fun s => g (s, w)) l) 0 =
        iteratedDeriv a (fun w => deriv (fun s => g' (s, w)) l) 0 := by
      rw [iteratedDeriv_succ']
      exact Filter.EventuallyEq.iteratedDeriv_eq a (slice.eventually mixed)
    rw [right]
    exact step.congr_of_eventuallyEq (Eventually.of_forall left)

end Hilbert16.CleanRoom
