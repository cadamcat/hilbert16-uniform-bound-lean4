import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.TerminalAnnuli.MixedDomain
/-! # Compact mixed clock boxes with closed affine rate constraints -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

def mixedFiniteRateConstraints (S : MixedSpec) (R : MixedRateList) : Set (MixedFiniteParameters S) :=
  {p | ∀ j, 0 ≤ (R.intercept j : ℝ) * p.1 + (R.slope j : ℝ) * p.2.1}

theorem mixedFiniteRateConstraints_closed (S : MixedSpec) (R : MixedRateList) :
    IsClosed (mixedFiniteRateConstraints S R) := by
  simp only [mixedFiniteRateConstraints, Set.setOf_forall]
  exact isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)

theorem mixedFiniteRateConstraints_convex (S : MixedSpec) (R : MixedRateList) :
    Convex ℝ (mixedFiniteRateConstraints S R) := by
  intro p hp q hq a b ha hb hab j
  change 0 ≤ (R.intercept j : ℝ) * (a * p.1 + b * q.1) +
    (R.slope j : ℝ) * (a * p.2.1 + b * q.2.1)
  nlinarith only [mul_nonneg ha (hp j), mul_nonneg hb (hq j)]

def mixedFiniteParameterBox (S : MixedSpec) (M N α β σ : ℝ) : Set (MixedFiniteParameters S) :=
  (Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) N ×ˢ closedBall 0 α ×ˢ closedBall 0 α ×ˢ
    closedBall S.stateCenter β ×ˢ closedBall S.parameterCenter σ) ∩
      (mixedFiniteRateConstraints S S.left ∩ mixedFiniteRateConstraints S S.right)

theorem mixedFiniteParameterBox_compact (S : MixedSpec) (M N α β σ : ℝ) :
    IsCompact (mixedFiniteParameterBox S M N α β σ) := by
  have hc : IsCompact (Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) N ×ˢ
      closedBall (0 : Space S.left.count) α ×ˢ closedBall (0 : Space S.right.count) α ×ˢ
      closedBall S.stateCenter β ×ˢ closedBall S.parameterCenter σ) :=
    isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))))
  exact hc.inter_right ((mixedFiniteRateConstraints_closed S S.left).inter
    (mixedFiniteRateConstraints_closed S S.right))

theorem mixedFiniteParameterBox_convex (S : MixedSpec) (M N α β σ : ℝ) :
    Convex ℝ (mixedFiniteParameterBox S M N α β σ) :=
  ((convex_Icc (0 : ℝ) M).prod ((convex_Icc (0 : ℝ) N).prod
    ((convex_closedBall (0 : Space S.left.count) α).prod
      ((convex_closedBall (0 : Space S.right.count) α).prod
        ((convex_closedBall S.stateCenter β).prod (convex_closedBall S.parameterCenter σ)))))).inter
    ((mixedFiniteRateConstraints_convex S S.left).inter (mixedFiniteRateConstraints_convex S S.right))

theorem mixedFiniteBox_subset (S : MixedSpec) (M N α β σ R : ℝ)
    (hα : α < S.profileRadius) (hσ : σ < S.parameterRadius) (hR : R < S.stateRadius) :
    mixedFiniteParameterBox S M N α β σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R ⊆ mixedFiniteDomain S := by
  intro w hw
  obtain ⟨hbox, hleft, hright⟩ := hw.1
  apply mixedFiniteField_room S w.1 w.2.1 w.2.2 hleft hright
  · exact (show ‖w.1.2.2.1‖ ≤ α by
      simpa only [mem_closedBall, dist_zero_right] using hbox.2.2.1).trans_lt hα
  · exact (show ‖w.1.2.2.2.1‖ ≤ α by
      simpa only [mem_closedBall, dist_zero_right] using hbox.2.2.2.1).trans_lt hα
  · exact (show ‖w.1.2.2.2.2.2 - S.parameterCenter‖ ≤ σ by
      simpa only [mem_closedBall, dist_eq_norm] using hbox.2.2.2.2.2).trans_lt hσ
  · exact hw.2.1
  · exact (abs_le.mpr hw.2.2).trans_lt hR

/-- Closed finite-clock rate faces have joint numerical and Lipschitz
control inside the original analytic field room, including zero length.
Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789. -/
theorem mixedFiniteField_bounds (S : MixedSpec) (M N α β σ R : ℝ)
    (hα : α < S.profileRadius) (hσ : σ < S.parameterRadius) (hR : R < S.stateRadius) :
    ∃ L B, 0 ≤ B ∧
      LipschitzOnWith L (mixedFiniteField S)
        (mixedFiniteParameterBox S M N α β σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) ∧
      ∀ w ∈ mixedFiniteParameterBox S M N α β σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R,
        |mixedFiniteField S w| ≤ B := by
  have ha := (mixedFiniteField_analytic S).mono (mixedFiniteBox_subset S M N α β σ R hα hσ hR)
  have hc : IsCompact (mixedFiniteParameterBox S M N α β σ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) :=
    (mixedFiniteParameterBox_compact S M N α β σ).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨L, hL⟩ := (show ContDiffOn ℝ 1 (mixedFiniteField S) _ from
    fun w hw => (ha w hw).contDiffAt.contDiffWithinAt).exists_lipschitzOnWith (by norm_num)
    ((mixedFiniteParameterBox_convex S M N α β σ).prod
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-R) R))) hc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn ha.continuousOn
  exact ⟨L, max B 0, le_max_right _ _, hL,
    fun w hw => (show |mixedFiniteField S w| ≤ B from by
      simpa only [Real.norm_eq_abs] using hB w hw).trans (le_max_left _ _)⟩

/-- Actual original admission implies all the closed rate constraints;
only the two finite clock upper bounds remain to choose.
Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029. -/
theorem mixedFiniteParameterBox_original_mem {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) (hx : x ∈ K.domain) (M N : ℝ)
    (hLbound : (C.layout x).1 ≤ M) (hWbound : (C.layout x).2.1 ≤ N) :
    C.layout x ∈ mixedFiniteParameterBox S M N C.amplitude C.inputRadius C.parameterSlack := by
  obtain ⟨hL, hW, hslope, hleft, hright, hfastL, hfastR, he, hd, hz, hη⟩ := (C.admitted x).mp hx
  refine ⟨⟨⟨hL.le, hLbound⟩, ⟨hW.le, hWbound⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa [mem_closedBall, dist_zero_right] using he.le
  · simpa [mem_closedBall, dist_zero_right] using hd.le
  · simpa [mem_closedBall, Real.dist_eq] using hz.le
  · simpa [mem_closedBall, dist_eq_norm] using hη.le
  · intro j
    change 0 ≤ (S.left.intercept j : ℝ) * (C.layout x).1 +
      (S.left.slope j : ℝ) * (C.layout x).2.1
    have hLne : (C.layout x).1 ≠ 0 := ne_of_gt hL
    rw [mixed_linear_rate_eq S.left (C.layout x).1 (C.layout x).2.1 hLne j]
    simpa using mul_nonneg hL.le (hleft j).le
  · intro j
    change 0 ≤ (S.right.intercept j : ℝ) * (C.layout x).1 +
      (S.right.slope j : ℝ) * (C.layout x).2.1
    have hLne : (C.layout x).1 ≠ 0 := ne_of_gt hL
    rw [mixed_linear_rate_eq S.right (C.layout x).1 (C.layout x).2.1 hLne j]
    simpa using mul_nonneg hL.le (hright j).le

end Hilbert16.RawPackets
