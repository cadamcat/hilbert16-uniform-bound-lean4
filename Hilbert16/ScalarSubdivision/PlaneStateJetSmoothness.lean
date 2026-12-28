import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.ScalarStateJets
/-! # Joint smoothness of iterated state derivatives -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open scoped Topology ContDiff

def planeStateJet (f : Plane → ℝ) (k : ℕ) (q : Plane) : ℝ :=
  iteratedDeriv k (fun t : ℝ => f (q.1, t)) q.2

/-- State derivatives of a smooth scalar field are jointly smooth on
its open coordinate domain. Source: 09-subdivision.tex:355–363. -/
theorem planeStateJet_contDiffOn {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) : ContDiffOn ℝ ∞ (planeStateJet f k) U := by
  induction k with
  | zero =>
    have heq : planeStateJet f 0 = f := by funext q; rfl
    rw [heq]
    exact hf
  | succ k ih =>
    intro q hq
    have hjet : ContDiffAt ℝ ∞ (planeStateJet f k) q :=
      (ih q hq).contDiffAt (hU.mem_nhds hq)
    have hfun : ContDiffAt ℝ ∞
        (fun w : Plane × ℝ => planeStateJet f k (w.1.1, w.2)) (q, q.2) :=
      hjet.comp (q, q.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hder := (hfun.fderiv (n := ∞) (m := ∞)
      (f := fun w : Plane => fun t : ℝ => planeStateJet f k (w.1, t))
      (contDiffAt_snd : ContDiffAt ℝ ∞ (fun w : Plane => w.2) q) (by simp)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))
    have heq : (fun w : Plane =>
        fderiv ℝ (fun t : ℝ => planeStateJet f k (w.1, t)) w.2 1) = planeStateJet f (k + 1) := by
      funext w
      simp only [planeStateJet, iteratedDeriv_succ, deriv]
    rw [heq] at hder
    exact hder.contDiffWithinAt

#print axioms planeStateJet_contDiffOn

end Hilbert16.ScalarSubdivision
