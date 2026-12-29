import Hilbert16.CleanRoom.Calculus.JetStrips
import Hilbert16.CleanRoom.Calculus.CorrectedStrips
/-! # Strip tests through targets with a prescribed vertical jet

A strip test through a complex target follows, along the vertical line through the target, the Taylor polynomial of
its real reference. A vertical first and second derivative close to those of the Taylor polynomial is reached by
adding the jet correction at the height of the target: it is small, it keeps the target, the low real jets and the
slowness of the tests, and it moves the values by little.
Source: `04-calculus.tex:46–57,695–786`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology ContDiff

variable {r : ℕ}

/-- The Taylor polynomial of order `J` with the real jets `w` at the height `y`. -/
def jetLine (J : ℕ) (w : ℕ → Space r) (j : Fin r) (y : ℝ) : ℂ :=
  ∑ l ∈ Finset.range (J + 1), (Complex.I * (y : ℂ)) ^ l / (l.factorial : ℂ) * (w l j : ℂ)

/-- A reference with the real jets `w` up to the order `J` has the Taylor polynomial `jetLine J w`. -/
theorem realTaylor_eq_jetLine {J : ℕ} {w : ℕ → Space r} {j : Fin r} {f : ℝ → ℂ} {u : ℝ}
    (jets : ∀ e, e ≤ J → realJet e f u = (w e j : ℂ)) : realTaylor J f u = jetLine J w j := by
  funext y
  unfold realTaylor jetLine
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [jets l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]

/-- The real jets of a sum of functions which are smooth at the point. -/
theorem realJet_add_of_contDiffAt {f g : ℝ → ℂ} {t : ℝ} {k : ℕ} (hf : ContDiffAt ℝ k f t)
    (hg : ContDiffAt ℝ k g t) : realJet k (fun s => f s + g s) t = realJet k f t + realJet k g t := by
  unfold realJet
  rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
  exact iteratedDeriv_fun_add hf hg

/-- The vertical line through a real point. -/
theorem contDiff_verticalLine (u : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (fun w : ℝ => (u : ℂ) + Complex.I * w) :=
  contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- A holomorphic function along a vertical line is smooth. -/
theorem contDiffAt_vertical_of_analyticAt {g : ℂ → ℂ} (u : ℝ) {t : ℝ}
    (hg : AnalyticAt ℂ g ((u : ℂ) + Complex.I * t)) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (fun w : ℝ => g ((u : ℂ) + Complex.I * w)) t :=
  (hg.contDiffAt.restrict_scalars ℝ).comp t (contDiff_verticalLine u).contDiffAt

end Hilbert16.CleanRoom
