import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.TerminalBoundedWindows
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.Pending.TerminalValueLocal
import Hilbert16.Separation.TerminalComparisonPackage
/-! # Lateral terminal estimates on local ordinary windows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Separation

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

private theorem terminal_lateral_mem (A : ControlledTerminalFamily V p ell a last)
    (q : ℕ) (sign : Bool) (u : ℝ) (left : (A.isolated q).left < u) :
    atHeight sign u (((A.isolated q).narrowing.geometry.room sign p).good u) ∈
      terminalCoupledDomain (A.isolated q).narrowing.geometry sign p := by
  let I := A.isolated q
  let G := I.narrowing.geometry
  let room := G.room sign p
  let w := atHeight sign u (room.good u)
  obtain ⟨j, _, hj, _⟩ := (I.ray_covered sign u left).1
  have start : (G.room sign j).start < u := by simpa only [Complex.ofReal_re] using hj.1
  rw [G.common_start] at start
  have roomStart : room.start < u := by simpa only [room, G.common_start] using start
  have side : room.good u < room.side u := by
    have := (room.ordered u roomStart).2.1
    have := room.collar_positive u roomStart
    have := room.side_positive u roomStart
    linarith
  change w ∈ terminalCoupledDomain G sign p
  refine ⟨⟨p, le_rfl, good_height_mem_band room roomStart, ?_⟩, ?_⟩
  · simpa [w, signedHeight_atHeight, atHeight_re] using side
  · change signedHeight sign w < room.good w.re + room.collarWidth w.re
    rw [show w.re = u from atHeight_re _ _ _, show signedHeight sign w = room.good u from signedHeight_atHeight _ _ _]
    exact lt_add_of_pos_right _ (room.collar_positive u roomStart)

private theorem terminal_joinCost_eq (A : ControlledTerminalFamily V p ell a last)
    (q : ℕ) (u : ℝ) (after : (A.isolated q).next.test.path.start < u) :
    (A.isolated q).next.test.path.joinCost p u = Real.exp (Real.exp u) / Real.exp u := by
  let P := (A.isolated q).next.test.path
  have node : P.smallestNode = p := by
    apply Fin.ext
    have := P.smallest_last
    omega
  have near : P.referenceLog p =ᶠ[𝓝 u] Real.exp := by
    rw [← node]
    exact Filter.eventually_of_mem (Ioi_mem_nhds after) fun v hv => P.smallest_log v hv
  have rate : P.rate p u = Real.exp u := by
    simpa only [FreePath.rate, Real.deriv_exp] using near.deriv_eq
  change Real.exp (P.referenceLog p u) / P.rate p u = _
  rw [near.eq_of_nhds, rate]

/-- At each accuracy, one short window suffices to approximate both
corrected lateral boundary values by their coefficients at the anchor limit.
Source: `03-separation.tex:1136–1171,1198–1209`. -/
theorem terminalLocal_lateral_limits (A : ControlledTerminalFamily V p ell a last)
    (B : TerminalCauchyWindows A) (t : Space n) (window : TerminalLocalOrdinaryWindow A t)
    {η : ℝ} (η0 : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ᶠ q in atTop, ∀ sign u, |u - A.anchor q| ≤ r →
      ‖A.corrected q (atHeight sign u (((A.isolated q).narrowing.geometry.room sign p).good u)) -
        A.coefficient sign t‖ ≤ η := by
  let c (sign : Bool) := C.coefficient sign (Function.update ell p a)
  let t' : ComplexSpace n := fun l => (t l : ℂ)
  have continuity (sign : Bool) : ContinuousAt (c sign).value t' :=
    ((c sign).analytic t' (A.coefficient_room sign window.target_room)).continuousAt
  have chooseRadius (sign : Bool) := Metric.continuousAt_iff.mp (continuity sign) (η / 3) (by linarith)
  obtain ⟨ρp, ρp0, bp⟩ := chooseRadius true
  obtain ⟨ρm, ρm0, bm⟩ := chooseRadius false
  let ρ := min ρp ρm
  obtain ⟨r, r0, r1, near⟩ := window.local_window ρ (lt_min ρp0 ρm0)
  refine ⟨r, r0, r1, ?_⟩
  have farLeft : Tendsto A.left atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [A.anchors_far.eventually_ge_atTop (x + A.backstep)] with q anchor
    exact (by linarith : x ≤ A.anchor q - A.backstep).trans (A.left_backstep q)
  have correctionSmall : ∀ᶠ q in atTop, B.correctionConstant * Real.exp (-A.left q) < η / 3 := by
    have lim : Tendsto (fun q => B.correctionConstant * Real.exp (-A.left q)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp farLeft).const_mul B.correctionConstant
    exact lim.eventually (eventually_lt_nhds (by linarith : 0 < η / 3))
  have costFar : Tendsto (fun u : ℝ => Real.exp (Real.exp u) / Real.exp u) atTop atTop := by
    simpa only [Function.comp_def, pow_one] using (Real.tendsto_exp_div_pow_atTop 1).comp Real.tendsto_exp_atTop
  have errorLimit : Tendsto (fun u : ℝ => A.bound * Real.exp
      (-(A.precision * (Real.exp (Real.exp u) / Real.exp u)))) atTop (𝓝 0) := by
    have cost := costFar.const_mul_atTop A.precision_positive
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp cost).const_mul A.bound
  obtain ⟨U, small⟩ := eventually_atTop.mp (errorLimit.eventually (eventually_lt_nhds (by linarith : 0 < η / 3)))
  filter_upwards [near, B.lateral_covered, correctionSmall, A.anchors_far.eventually_ge_atTop (U + 1)]
    with q close lateral correction anchor sign u hu
  let I := A.isolated q
  let w := atHeight sign u ((I.narrowing.geometry.room sign p).good u)
  have hu1 := hu.trans r1
  have reLower : A.anchor q - 1 ≤ u := by
    have := (abs_le.mp hu1).1
    linarith
  have left : I.left < u := by linarith [A.left_after q, A.window_room q]
  have join := terminal_joinCost_eq A q u (I.left_after_start.trans left)
  have cost0 : 0 ≤ I.next.test.path.joinCost p u := by rw [join]; positivity
  have value := (terminalFamily_value_local A q sign w (terminal_lateral_mem A q sign u left)).eq_of_nhds
  have lateralError : ‖A.value q w - (c sign).value (I.next.test.ordinary.value w)‖ ≤ η / 3 := by
    rw [value]
    refine (I.boundary_error sign u left).trans ?_
    have scale := mul_le_mul_of_nonneg_right (A.precision_bound q) cost0
    have expLe := Real.exp_le_exp.mpr (neg_le_neg scale)
    have bound := mul_le_mul (A.constant_bound q) expLe (Real.exp_pos _).le A.bound_positive.le
    rw [join] at bound
    simpa only [I, join, neg_mul] using bound.trans (small u (by linarith)).le
  have closeW := close w (closure_mono inter_subset_left (lateral sign u hu1)) (by simpa [w, atHeight] using hu)
  have ordinary : ‖(c sign).value (I.next.test.ordinary.value w) - (c sign).value t'‖ < η / 3 := by
    rw [← dist_eq_norm]
    have distSmall : dist (I.next.test.ordinary.value w) t' < ρ := by simpa [dist_eq_norm, t'] using closeW
    cases sign
    · exact bm (distSmall.trans_le (min_le_right _ _))
    · exact bp (distSmall.trans_le (min_le_left _ _))
  have first := (B.correction_bound q w).trans_lt correction
  have triangle := norm_add_le (A.corrected q w - A.value q w)
    ((A.value q w - (c sign).value (I.next.test.ordinary.value w)) +
      ((c sign).value (I.next.test.ordinary.value w) - (c sign).value t'))
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at triangle
  have triangle' := norm_add_le (A.value q w - (c sign).value (I.next.test.ordinary.value w))
    ((c sign).value (I.next.test.ordinary.value w) - (c sign).value t')
  rw [sub_add_sub_cancel] at triangle'
  change ‖A.corrected q w - (c sign).value t'‖ ≤ η
  linarith

#print axioms terminalLocal_lateral_limits

end Hilbert16.Separation
