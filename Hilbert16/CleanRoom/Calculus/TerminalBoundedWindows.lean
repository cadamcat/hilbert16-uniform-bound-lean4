import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.Separation.FirstLeafFamiliesPackage
import Hilbert16.Separation.Pending.TerminalDomainBounds
/-! # Local ordinary windows from bounded terminal derivatives -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Separation

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

/-- Bounded derivatives and shrinking heights suffice for the local
ordinary windows about the real columns. -/
theorem terminalLocalOrdinaryWindow_of_boundedStrip (A : ControlledTerminalFamily V p ell a last)
    (t : Space n) (room : (fun l => (t l : ℂ)) ∈ A.ordinaryCompact)
    (anchorLimit : Tendsto (fun q => (A.isolated q).next.test.ordinary.value (A.anchor q : ℂ))
      atTop (𝓝 ((fun l => (t l : ℂ)))))
    {width M : ℝ} (width0 : 0 < width) (M0 : 0 ≤ M)
    (bounded : ∀ᶠ q in atTop, ∀ z : ℂ, A.anchor q - A.backstep ≤ z.re → |z.im| < width →
      DifferentiableAt ℂ (A.isolated q).next.test.ordinary.value z ∧
        ‖deriv (A.isolated q).next.test.ordinary.value z‖ ≤ M) :
    TerminalLocalOrdinaryWindow A t := by
  refine ⟨room, fun ε ε0 => ?_⟩
  let r := min 1 (ε / (4 * (M + 1)))
  have denom0 : 0 < 4 * (M + 1) := by positivity
  have r0 : 0 < r := lt_min one_pos (div_pos ε0 denom0)
  have size : M * (r + r) ≤ ε / 2 := by
    have hr := (le_div_iff₀ denom0).mp (min_le_right 1 (ε / (4 * (M + 1))))
    change r * (4 * (M + 1)) ≤ ε at hr
    nlinarith
  refine ⟨r, r0, min_le_left _ _, ?_⟩
  have far : Tendsto (fun q => A.anchor q - r) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-r) A.anchors_far
  have heightLimit : Tendsto (fun q => A.bound ^ 2 * Real.exp (-(A.anchor q - r))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp far).const_mul (A.bound ^ 2)
  have atLimit := (tendsto_iff_norm_sub_tendsto_zero.mp anchorLimit).eventually
    (eventually_lt_nhds (half_pos ε0))
  filter_upwards [heightLimit.eventually (eventually_lt_nhds (lt_min width0 r0)), atLimit, bounded]
    with q height anchor onStrip z hz hzNear
  have reLower : A.anchor q - r ≤ z.re := by
    have := (abs_le.mp hzNear).1
    linarith
  have hzLeft : A.left q ≤ z.re :=
    closure_minimal (fun _ hw => hw.2.le) (isClosed_le continuous_const Complex.continuous_re) hz
  have hzBack := (A.left_backstep q).trans hzLeft
  have hzThin : |z.im| < min width r := (terminal_domain_closure_bounds A q hz).trans_lt
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg reLower)) (sq_nonneg _)).trans_lt height)
  let U := {w : ℂ | A.anchor q - A.backstep ≤ w.re ∧ |w.im| < width}
  have convexU : Convex ℝ U := by
    have eq : U = {w : ℂ | A.anchor q - A.backstep ≤ w.re} ∩
        ({w : ℂ | -width < w.im} ∩ {w : ℂ | w.im < width}) := by
      ext w
      exact and_congr_right (fun _ => abs_lt)
    rw [eq]
    exact (convex_halfSpace_re_ge _).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  have inAnchor : (A.anchor q : ℂ) ∈ U := by
    exact ⟨by simpa using sub_le_self (A.anchor q) A.backstep_positive.le, by simpa using width0⟩
  have inStrip : z ∈ U := ⟨hzBack, hzThin.trans_le (min_le_left _ _)⟩
  let f := (A.isolated q).next.test.ordinary.value
  have derivDiff : ‖f z - f (A.anchor q : ℂ)‖ ≤ M * ‖z - (A.anchor q : ℂ)‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (onStrip w hw.1 hw.2).1) (fun w hw => (onStrip w hw.1 hw.2).2) convexU inAnchor inStrip
  have geo : ‖z - (A.anchor q : ℂ)‖ ≤ r + r := by
    have split := Complex.norm_le_abs_re_add_abs_im (z - (A.anchor q : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at split
    exact split.trans (add_le_add hzNear (hzThin.le.trans (min_le_right _ _)))
  calc
    ‖f z - (fun l => (t l : ℂ))‖ ≤ ‖f z - f (A.anchor q : ℂ)‖ + ‖f (A.anchor q : ℂ) - (fun l => (t l : ℂ))‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (f z - f (A.anchor q : ℂ)) (f (A.anchor q : ℂ) - (fun l => (t l : ℂ)))
    _ ≤ ε / 2 + ‖f (A.anchor q : ℂ) - (fun l => (t l : ℂ))‖ :=
      add_le_add ((derivDiff.trans (mul_le_mul_of_nonneg_left geo M0)).trans size) le_rfl
    _ < ε := by linarith

/-- The anchor limit holds on each sequence of points on the anchor's
vertical, including the boundary of the terminal domain. -/
theorem TerminalLocalOrdinaryWindow.tendsto_at_column {A : ControlledTerminalFamily V p ell a last} {t : Space n}
    (window : TerminalLocalOrdinaryWindow A t) (z : ℕ → ℂ)
    (inClosure : ∀ q, z q ∈ closure (A.domain q)) (column : ∀ q, (z q).re = A.anchor q) :
    Tendsto (fun q => (A.isolated q).next.test.ordinary.value (z q)) atTop (𝓝 ((fun l => (t l : ℂ)))) := by
  apply Metric.tendsto_atTop.mpr
  intro ε ε0
  obtain ⟨r, r0, _, slow⟩ := window.local_window ε ε0
  exact eventually_atTop.mp (slow.mono fun q close => by
    rw [dist_eq_norm]
    exact close (z q) (inClosure q) (by simp [column q, r0.le]))

#print axioms terminalLocalOrdinaryWindow_of_boundedStrip
#print axioms TerminalLocalOrdinaryWindow.tendsto_at_column

end Hilbert16.Separation
