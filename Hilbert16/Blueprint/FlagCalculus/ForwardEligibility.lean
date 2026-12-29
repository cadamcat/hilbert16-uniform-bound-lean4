import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
/-! # Eligible backstep windows on the same independent path -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b}

/-- A backstep window has its rooms begin before the working anchor and a spare ready interval
before its left endpoint. This is an anchor condition, separate from
pointwise readiness. Source: 03-separation.tex:91–112,321–433,1378–1392. -/
def PacketTest.BackstepEligible (T : PacketTest F n b R) (H : RateThreshold m) : Prop :=
  T.geometry.commonStart < T.workingAnchor ∧
    ∀ u, T.workingAnchor - R.backstep - 1 ≤ u → H.Ready T.path u

/-- Finitely many divergent actual comparisons are ready on a whole ray. -/
theorem RateThreshold.eventually_ready {P : FreePath F} (H : RateThreshold m)
    (hdiv : ∀ e ∈ H.comparisons, Tendsto (e.1.eval P) atTop atTop) :
    ∀ᶠ u in atTop, H.Ready P u := by
  apply (eventually_all_finite (List.finite_toSet H.comparisons)).mpr
  intro e he
  exact (hdiv e he).eventually (eventually_ge_atTop e.2)

/-- The coupled domain admits every real point after its actual common
start, at every coupling depth. -/
theorem real_mem_coupled_domain {P : FreePath F} (G : AngularGeometry P)
    (sign : Bool) (p : Fin m) (u : ℝ) (hu : G.commonStart < u) :
    (u : ℂ) ∈ coupledDomain G sign p := by
  let root : Fin m := ⟨0, by have h := p.isLt; omega⟩
  have hstart : (G.room sign root).start < u := by rw [G.common_start]; exact hu
  have hr := G.root_ray root rfl sign u hstart
  have hgood := (G.room sign root).collar_small u hstart
  have hwidth := (G.room sign root).collar_positive u hstart
  have hordered := (G.room sign root).ordered u hstart
  have hside := (G.room sign root).side_positive u hstart
  have hrootle : root ≤ p := by change 0 ≤ p.val; omega
  refine ⟨root, hrootle, hr, ?_⟩
  by_cases h : root < p
  · simp only [if_pos h, signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re]
    linarith
  · have heq : root = p := le_antisymm hrootle (le_of_not_gt h)
    have hpositive : (0 : ℝ) < (G.room sign root).side u := by
      linarith [hordered.2.1, hgood.1]
    have hpSide : (0 : ℝ) < (G.room sign p).side u := by simpa only [heq] using hpositive
    simpa only [if_neg h, signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re] using hpSide

end Hilbert16.Blueprint
