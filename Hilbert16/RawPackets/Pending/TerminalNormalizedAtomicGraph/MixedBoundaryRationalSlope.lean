import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeBoundaryAlternative
/-! # Rational boundary slopes and the actual side of a vanishing mixed rate -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A vanishing limiting affine rate is a rational resonance. Its slope
is nonzero because the same independent rate is strictly positive at an
actual admitted point. Source: 08-mixed.tex:18–39; 10-terminal.tex:890–945. -/
theorem mixed_rate_zero_rational (R : MixedRateList) (j : Fin R.count)
    (c r : ℝ) (hc : 0 < R.rate c j) (hr : R.rate r j = 0) :
    R.slope j ≠ 0 ∧ ∃ q : ℚ, (q : ℝ) = r := by
  have hb : R.slope j ≠ 0 := by
    intro hz
    have ha : (R.intercept j : ℝ) = 0 := by simpa [MixedRateList.rate,hz] using hr
    simp [MixedRateList.rate,hz,ha] at hc
  refine ⟨hb,-R.intercept j/R.slope j,?_⟩
  rw [Rat.cast_div,Rat.cast_neg]
  apply (div_eq_iff (Rat.cast_ne_zero.mpr hb)).mpr
  dsimp only [MixedRateList.rate] at hr
  nlinarith

/-- The same nonzero rate determines one side of the rational resonance
on the entire original independent admitted domain, not only on anchors.
Source: 08-mixed.tex:18–39; 10-terminal.tex:890–945. -/
theorem mixed_rate_positive_oriented_side (R : MixedRateList) (j : Fin R.count)
    (q : ℚ) (hroot : R.rate (q : ℝ) j = 0) (hb : R.slope j ≠ 0) :
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ ∀ c : ℝ, 0 < R.rate c j → 0 < (ε : ℝ)*(c-(q : ℝ)) := by
  have hcast : (R.slope j : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
  have heq (c : ℝ) : R.rate c j = (R.slope j : ℝ)*(c-(q : ℝ)) := by
    dsimp only [MixedRateList.rate] at hroot ⊢
    nlinarith
  rcases lt_or_gt_of_ne hcast with hn | hp
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro c hc
    rw [heq] at hc
    have hside : c-(q : ℝ) < 0 := (mul_pos_iff.mp hc).resolve_left (fun h => (not_lt_of_ge hn.le) h.1) |>.2
    norm_num
    linarith
  · refine ⟨1,Or.inl rfl,?_⟩
    intro c hc
    rw [heq] at hc
    have hside : 0 < c-(q : ℝ) := (mul_pos_iff.mp hc).resolve_right (fun h => (not_lt_of_ge hp.le) h.1) |>.2
    simpa using hside

/-- The actual positive boundary constructs a rational root, its global
admitted side, and the original undamped field classification.
Source: 08-mixed.tex:18–39; 10-terminal.tex:890–945,973–1029. -/
theorem mixed_boundary_rational_side {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) {sequence : ℕ → Space a}
    (admitted : ∀ n, sequence n ∈ K.domain)
    (boundary : MixedUndampedPositiveBoundaryData C sequence) :
    ∃ q ε : ℚ, 0 < q ∧ (ε = 1 ∨ ε = -1) ∧ S.damped = false ∧
      Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 (q : ℝ)) ∧
      ∀ x ∈ K.domain, 0 < (ε : ℝ)*((C.layout x).2.1/(C.layout x).1-(q : ℝ)) := by
  obtain ⟨r,hr,ratio,hzero⟩ := boundary
  have solve (R : MixedRateList) (hpos : ∀ x ∈ K.domain,
      ∀ j, 0 < R.rate ((C.layout x).2.1/(C.layout x).1) j)
      (hzero : ∃ j, R.rate r j = 0)
      (hdamped : S.damped = true → ∀ j, R.slope j = 0 ∧ 0 < R.intercept j) :
      ∃ q ε : ℚ, 0 < q ∧ (ε = 1 ∨ ε = -1) ∧ S.damped = false ∧
        Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 (q : ℝ)) ∧
        ∀ x ∈ K.domain, 0 < (ε : ℝ)*((C.layout x).2.1/(C.layout x).1-(q : ℝ)) := by
    obtain ⟨j,hj⟩ := hzero
    obtain ⟨hb,q,hq⟩ := mixed_rate_zero_rational R j _ r (hpos _ (admitted 0) j) hj
    have hdamp : S.damped = false := by
      cases h : S.damped
      · rfl
      · exact (hb (hdamped h j).1).elim
    obtain ⟨ε,hε,hside⟩ := mixed_rate_positive_oriented_side R j q (by rwa [hq]) hb
    exact ⟨q,ε,by exact_mod_cast (hq.symm ▸ hr),hε,hdamp,by rwa [hq],
      fun x hx => hside _ (hpos x hx j)⟩
  rcases hzero with hl | hr
  · exact solve S.left (fun x hx => ((C.admitted x).mp hx).2.2.2.1) hl
      (fun h j => ⟨((S.damped_rates h).1 j).1,((S.damped_rates h).1 j).2.1⟩)
  · exact solve S.right (fun x hx => ((C.admitted x).mp hx).2.2.2.2.1) hr
      (fun h j => ⟨((S.damped_rates h).2 j).1,((S.damped_rates h).2 j).2.1⟩)

end Hilbert16.RawPackets
