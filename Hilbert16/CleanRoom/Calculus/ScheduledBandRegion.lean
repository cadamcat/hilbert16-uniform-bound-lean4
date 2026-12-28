import Mathlib.Analysis.Complex.AbsMax
import Hilbert16.Blueprint.FlagGeometry
/-! # The part of a band on which an estimate is still needed

The lower edge belongs to the preceding band. A local bound from
that band and the gap ensures that the closure of the open region
of large values stays in the current room.
Source: `03-separation.tex:115–147,435–499,1199–1209`,
`04-calculus.tex:561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Bornology Hilbert16.Blueprint
open scoped Topology

structure BandSlab where
  sign : Bool
  left : ℝ
  right : ℝ
  lower : ℝ → ℝ
  upper : ℝ → ℝ
  low : Continuous lower
  high : Continuous upper

namespace BandSlab

variable (B : BandSlab) {f : ℂ → ℂ} {η : ℝ}

def points : Set ℂ := {w | w.re ∈ Icc B.left B.right ∧
  B.lower w.re < signedHeight B.sign w ∧ signedHeight B.sign w ≤ B.upper w.re}

def large (f : ℂ → ℂ) (η : ℝ) : Set ℂ := {w | w.re ∈ Ioo B.left B.right ∧
  B.lower w.re < signedHeight B.sign w ∧ signedHeight B.sign w < B.upper w.re ∧ η < ‖f w‖}

theorem large_subset : B.large f η ⊆ B.points :=
  fun _ h => ⟨Ioo_subset_Icc_self h.1, h.2.1, h.2.2.1.le⟩

theorem bounded (strip : ∀ w ∈ B.points, |w.im| ≤ 1) : IsBounded (B.large f η) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨max |B.left| |B.right| + 1, fun w hw => ?_⟩
  have re : |w.re| ≤ max |B.left| |B.right| := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact (neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))).trans hw.1.1.le
    · exact hw.1.2.le.trans ((le_abs_self _).trans (le_max_right _ _))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add re (strip w (B.large_subset hw)))

theorem open_large (cont : ∀ w ∈ B.points, ContinuousAt f w) : IsOpen (B.large f η) := by
  have height : Continuous (signedHeight B.sign) := continuous_const.mul Complex.continuous_im
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have lt := (B.low.comp Complex.continuous_re).continuousAt.eventually_lt height.continuousAt hw.2.1
  have gt := height.continuousAt.eventually_lt (B.high.comp Complex.continuous_re).continuousAt hw.2.2.1
  filter_upwards [Complex.continuous_re.continuousAt.eventually (isOpen_Ioo.eventually_mem hw.1),
    lt, gt, (cont w (B.large_subset hw)).norm.eventually (lt_mem_nhds hw.2.2.2)] with z re low high h
  exact ⟨re, low, high, h⟩

def LowerEstimate (f : ℂ → ℂ) (η : ℝ) : Prop :=
  ∀ w : ℂ, w.re ∈ Icc B.left B.right → signedHeight B.sign w = B.lower w.re →
    ∀ᶠ z in 𝓝 w, z ∈ B.points → ‖f z‖ ≤ η

theorem closure_large (bottom : B.LowerEstimate f η) : closure (B.large f η) ⊆ B.points := by
  have height : Continuous (signedHeight B.sign) := continuous_const.mul Complex.continuous_im
  intro w hw
  have interval : B.large f η ⊆ Complex.re ⁻¹' Icc B.left B.right :=
    fun _ h => Ioo_subset_Icc_self h.1
  have re : w.re ∈ Icc B.left B.right :=
    closure_minimal interval (isClosed_Icc.preimage Complex.continuous_re) hw
  have low : B.lower w.re ≤ signedHeight B.sign w :=
    closure_minimal (fun _ h => h.2.1.le) (isClosed_le (B.low.comp Complex.continuous_re) height) hw
  have high : signedHeight B.sign w ≤ B.upper w.re :=
    closure_minimal (fun _ h => h.2.2.1.le) (isClosed_le height (B.high.comp Complex.continuous_re)) hw
  refine ⟨re, low.lt_of_ne ?_, high⟩
  intro eq
  obtain ⟨z, bound, large⟩ := mem_closure_iff_nhds.mp hw _ (bottom w re eq.symm)
  exact large.2.2.2.not_ge (bound (B.large_subset large))

theorem boundary (cont : ∀ w ∈ B.points, ContinuousAt f w) (bottom : B.LowerEstimate f η)
    (top : ∀ w ∈ B.points, signedHeight B.sign w = B.upper w.re → ‖f w‖ ≤ η)
    (w : ℂ) (front : w ∈ frontier (B.large f η)) :
    ‖f w‖ ≤ η ∨ w.re = B.left ∨ w.re = B.right := by
  obtain ⟨⟨left, right⟩, low, high⟩ := B.closure_large bottom (frontier_subset_closure front)
  by_cases small : ‖f w‖ ≤ η
  · exact Or.inl small
  rcases high.eq_or_lt with same | below
  · exact Or.inl (top w ⟨⟨left, right⟩, low, high⟩ same)
  rcases left.eq_or_lt with eq | inner
  · exact Or.inr (Or.inl eq.symm)
  rcases right.eq_or_lt with eq | inner'
  · exact Or.inr (Or.inr eq)
  exact (front.2 ((B.open_large cont).interior_eq.symm ▸
    (show w ∈ B.large f η from ⟨⟨inner, inner'⟩, low, below, lt_of_not_ge small⟩))).elim

end BandSlab

#print axioms BandSlab.closure_large
#print axioms BandSlab.boundary

end Hilbert16.CleanRoom.Route
