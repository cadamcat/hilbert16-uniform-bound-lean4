import Hilbert16.TerminalModels.AnalyticParameterRoot
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.ComplexActionUniqueness
/-! # The canonical holomorphic bounded-action coordinate -/

noncomputable section

namespace Hilbert16.TerminalModels

open Filter Set
open scoped Topology

def complexActionDomain : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ < 1 / 4 ∧ ∃ y : ℂ, (1 / 2 : ℝ) < y.re ∧ complexLogAction p.1 y = p.2}

def complexActionCoordinate (p : ℂ × ℂ) : ℂ := by
  classical
  exact if h : p ∈ complexActionDomain then Classical.choose h.2 else 1

theorem complexActionCoordinate_spec (p : ℂ × ℂ) (hp : p ∈ complexActionDomain) :
    (1 / 2 : ℝ) < (complexActionCoordinate p).re ∧
      complexLogAction p.1 (complexActionCoordinate p) = p.2 := by
  rw [complexActionCoordinate, dite_eq_left hp]
  exact Classical.choose_spec hp.2

theorem complex_action_local_root (p : ℂ × ℂ) (y : ℂ)
    (hd : ‖p.1‖ < 1 / 4) (hy : (1 / 2 : ℝ) < y.re)
    (heq : complexLogAction p.1 y = p.2) :
    ∃ τ : (ℂ × ℂ) → ℂ, AnalyticAt ℂ τ p ∧ τ p = y ∧
      ∀ᶠ q in 𝓝 p, ‖q.1‖ < 1 / 4 ∧ (1 / 2 : ℝ) < (τ q).re ∧
        complexLogAction q.1 (τ q) = q.2 := by
  let f : (ℂ × ℂ) × ℂ → ℂ := fun w => complexLogAction w.1.1 w.2 - w.1.2
  have hslit : y ∈ Complex.slitPlane := Or.inl (lt_trans (by norm_num) hy)
  have hδ : AnalyticAt ℂ (fun w : (ℂ × ℂ) × ℂ => w.1.1) (p, y) :=
    analyticAt_fst.comp analyticAt_fst
  have hu : AnalyticAt ℂ (fun w : (ℂ × ℂ) × ℂ => w.1.2) (p, y) :=
    analyticAt_snd.comp analyticAt_fst
  have hf : AnalyticAt ℂ f (p, y) :=
    (analyticAt_snd.add (hδ.mul (analyticAt_snd.clog hslit))).sub hu
  let L := fderiv ℂ f (p, y) ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ
  have hline : HasDerivAt (fun z => f (p, z)) (1 + p.1 * y⁻¹) y := by
    exact ((hasDerivAt_id y).add ((Complex.hasDerivAt_log hslit).const_mul p.1)).sub_const p.2
  have hL : L 1 = 1 + p.1 * y⁻¹ := by
    have hcomp : HasFDerivAt (fun z => f (p, z)) L y := by
      simpa only [L, Function.comp_def] using
        hf.differentiableAt.hasFDerivAt.comp y (hasFDerivAt_prodMk_right p y)
    exact hcomp.hasDerivAt.unique hline
  have hinv : L.IsInvertible := scalar_map_invertible
    (by rw [hL]; exact complexLogAction_derivative_unit p.1 y hd hy)
  have hzero : f (p, y) = 0 := sub_eq_zero.mpr heq
  obtain ⟨τ, hτ, hτp, hroot⟩ := analytic_parameter_root hf hinv hzero
  have hsmall : ∀ᶠ q : ℂ × ℂ in 𝓝 p, ‖q.1‖ < 1 / 4 :=
    (continuous_fst.norm.continuousAt.tendsto).eventually (Iio_mem_nhds hd)
  have hhalf : ∀ᶠ q in 𝓝 p, (1 / 2 : ℝ) < (τ q).re := by
    apply (Complex.continuous_re.continuousAt.comp hτ.continuousAt).tendsto.eventually
    apply Ioi_mem_nhds
    simpa only [Function.comp_def, hτp] using hy
  refine ⟨τ, hτ, hτp, ?_⟩
  filter_upwards [hsmall, hhalf, hroot] with q hq hhalf hroot
  exact ⟨hq, hhalf, sub_eq_zero.mp hroot⟩

theorem complexActionDomain_open : IsOpen complexActionDomain := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨τ, _, _, hnear⟩ := complex_action_local_root p
    (complexActionCoordinate p) hp.1 (complexActionCoordinate_spec p hp).1
      (complexActionCoordinate_spec p hp).2
  filter_upwards [hnear] with q hq
  exact ⟨hq.1, τ q, hq.2⟩

/-- Local implicit inverses agree on overlap by half-plane uniqueness, so
the same selected coordinate is holomorphic throughout its open domain.
Source: 10-terminal.tex:333–347. -/
theorem analyticOnNhd_complexActionCoordinate :
    AnalyticOnNhd ℂ complexActionCoordinate complexActionDomain := by
  intro p hp
  obtain ⟨τ, hτ, _, hnear⟩ := complex_action_local_root p
    (complexActionCoordinate p) hp.1 (complexActionCoordinate_spec p hp).1
      (complexActionCoordinate_spec p hp).2
  apply hτ.congr
  filter_upwards [hnear] with q hq
  have hdom : q ∈ complexActionDomain := ⟨hq.1, τ q, hq.2⟩
  have hs := complexActionCoordinate_spec q hdom
  exact complexLogAction_injective q.1 hq.1 hq.2.1 hs.1 (hq.2.2.trans hs.2.symm)

theorem complexActionDomain_real (p : ℝ × ℝ) (hp : p ∈ boundedActionDomain) :
    ((p.1 : ℂ), (p.2 : ℂ)) ∈ complexActionDomain := by
  have hs := boundedActionCoordinate_spec p hp
  refine ⟨by simpa only [Complex.norm_real, Real.norm_eq_abs] using hp.1,
    (boundedActionCoordinate p : ℂ), by simpa only [Complex.ofReal_re] using hs.1, ?_⟩
  rw [complexLogAction_real _ _ (lt_trans (by norm_num) hs.1), hs.2.1]

/-- The complex coordinate restricts to the original canonical positive
real branch; it introduces no new real inverse choices. -/
theorem complexActionCoordinate_real (p : ℝ × ℝ) (hp : p ∈ boundedActionDomain) :
    complexActionCoordinate ((p.1 : ℂ), (p.2 : ℂ)) = (boundedActionCoordinate p : ℂ) := by
  have hdom := complexActionDomain_real p hp
  have hs := complexActionCoordinate_spec _ hdom
  have hr := boundedActionCoordinate_spec p hp
  apply complexLogAction_injective (p.1 : ℂ) hdom.1 hs.1
    (by simpa only [Set.mem_setOf_eq, Complex.ofReal_re] using hr.1)
  rw [hs.2, complexLogAction_real _ _ (lt_trans (by norm_num) hr.1), hr.2.1]

#print axioms complex_action_local_root
#print axioms analyticOnNhd_complexActionCoordinate
#print axioms complexActionCoordinate_real

end Hilbert16.TerminalModels
