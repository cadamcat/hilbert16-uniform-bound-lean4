import Mathlib.Analysis.Calculus.ContDiff.Comp
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
/-! # Uniform smallness of normalized analytic profile corrections -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {n r : ℕ}

def analyticProfileCorrection (F : Space n → Space r → ℝ) (s : Fin r → ℝ)
    (q : Space n × Space r) : ℝ :=
  |F q.1 q.2 - 1| + |∑ j, s j * q.2 j * fderiv ℝ (F q.1) q.2 (Pi.single j 1)|

theorem analyticProfileCorrection_continuousAt (F : Space n → Space r → ℝ)
    (s : Fin r → ℝ) (q : Space n × Space r)
    (hF : AnalyticAt ℝ (Function.uncurry F) q) :
    ContinuousAt (analyticProfileCorrection F s) q := by
  have hF1 : ContDiffAt ℝ 1 (Function.uncurry F) q := hF.contDiffAt
  have hfun : ContDiffAt ℝ 1
      (fun v : (Space n × Space r) × Space r => F v.1.1 v.2) (q, q.2) :=
    hF1.comp (q, q.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hd : ContinuousAt (fun v : Space n × Space r => fderiv ℝ (F v.1) v.2) q :=
    (hfun.fderiv (contDiffAt_snd : ContDiffAt ℝ 0 (fun v : Space n × Space r => v.2) q)
      (by norm_num)).continuousAt
  have hterm (j : Fin r) : ContinuousAt
      (fun v : Space n × Space r => s j * v.2 j * fderiv ℝ (F v.1) v.2 (Pi.single j 1)) q :=
    (continuousAt_const.mul ((continuous_apply j).continuousAt.comp continuousAt_snd)).mul
      (hd.clm_apply continuousAt_const)
  have hsum_set (t : Finset (Fin r)) : ContinuousAt
      (fun v : Space n × Space r => ∑ j ∈ t, s j * v.2 j *
        fderiv ℝ (F v.1) v.2 (Pi.single j 1)) q := by
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (continuousAt_const : ContinuousAt (fun _ : Space n × Space r => (0 : ℝ)) q)
    | @insert j t hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hterm j).add ih
  have hsum := hsum_set Finset.univ
  exact (hF.continuousAt.sub continuousAt_const).abs.add hsum.abs

/-- A normalized analytic factor has arbitrarily small correction and
weighted logarithmic profile derivative uniformly along a compact set
of ordinary parameters. Source: 09-subdivision.tex:243–261. -/
theorem analytic_profile_correction_small (F : Space n → Space r → ℝ)
    (s : Fin r → ℝ) {S : Set (Space n)} {W : Set (Space n × Space r)}
    (hS : IsCompact S) (hW : IsOpen W) (hF : AnalyticOnNhd ℝ (Function.uncurry F) W)
    (hSW : ∀ y ∈ S, (y, 0) ∈ W) (hzero : ∀ y ∈ S, F y 0 = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ y ∈ S, ∀ X : Space r, ‖X‖ < δ →
      (y, X) ∈ W ∧ analyticProfileCorrection F s (y, X) < ε := by
  have hc : ContinuousOn (analyticProfileCorrection F s) W :=
    fun q hq => (analyticProfileCorrection_continuousAt F s q (hF q hq)).continuousWithinAt
  have hopen : IsOpen (W ∩ (analyticProfileCorrection F s) ⁻¹' Iio ε) :=
    hc.isOpen_inter_preimage hW isOpen_Iio
  have hslice : S ×ˢ ({0} : Set (Space r)) ⊆
      W ∩ (analyticProfileCorrection F s) ⁻¹' Iio ε := by
    rintro ⟨y, X⟩ ⟨hy, hX⟩
    have hX0 : X = 0 := mem_singleton_iff.mp hX
    subst X
    refine ⟨hSW y hy, ?_⟩
    simpa only [mem_preimage, mem_Iio, analyticProfileCorrection, hzero y hy,
      sub_self, abs_zero, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero] using hε
  obtain ⟨U, V, _, hV, hSU, h0V, hUV⟩ := generalized_tube_lemma hS isCompact_singleton hopen hslice
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hV 0 (h0V (mem_singleton 0))
  refine ⟨min η ε, lt_min hη hε, min_le_right _ _, fun y hy X hX => ?_⟩
  exact hUV ⟨hSU hy, hball (by
    rw [Metric.mem_ball, dist_zero_right]
    exact hX.trans_le (min_le_left _ _))⟩

#print axioms analyticProfileCorrection_continuousAt
#print axioms analytic_profile_correction_small

end Hilbert16.ScalarSubdivision
