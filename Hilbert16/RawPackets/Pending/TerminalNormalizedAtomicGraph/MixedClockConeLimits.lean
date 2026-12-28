import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLargeClockAlternatives
/-! # Clock cones and limiting rates of original mixed arguments -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- An extreme positive ratio has a divergent reciprocal on the same
sequence; the smaller primary clock remains an independent argument.
Source: 08-mixed.tex:41–65; 11-counting.tex:742–750. -/
theorem mixed_zero_ratio_reciprocal (L W : ℕ → ℝ)
    (positive : ∀ n, 0 < L n ∧ 0 < W n)
    (ratio : Tendsto (fun n => W n / L n) atTop (𝓝 0)) :
    Tendsto (fun n => L n / W n) atTop atTop := by
  have hp : ∀ᶠ n in atTop, W n / L n ∈ Ioi (0 : ℝ) :=
    Eventually.of_forall fun n => div_pos (positive n).2 (positive n).1
  simpa only [Function.comp_def,inv_div] using
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨ratio, hp⟩)

/-- A positive finite limiting slope supplies two strict affine clock
margins growing without bound. The cone depends on the actual limit.
Source: 08-mixed.tex:41–65; 10-terminal.tex:973–1029. -/
theorem mixed_positive_ratio_cone (L W : ℕ → ℝ)
    (positive : ∀ n, 0 < L n) (large : Tendsto L atTop atTop)
    (r : ℝ) (hr : 0 < r) (ratio : Tendsto (fun n => W n / L n) atTop (𝓝 r)) :
    Tendsto (fun n => W n - (r / 2) * L n) atTop atTop ∧
      Tendsto (fun n => (r + 1) * L n - W n) atTop atTop := by
  constructor
  · have he : ∀ᶠ n in atTop, (r / 4) * L n ≤ W n - (r / 2) * L n := by
      filter_upwards [ratio.eventually (lt_mem_nhds (show 3 * r / 4 < r by linarith))] with n hn
      have hh := (lt_div_iff₀ (positive n)).mp hn
      linarith
    exact tendsto_atTop_mono' atTop he (large.const_mul_atTop (by linarith : 0 < r / 4))
  · have he : ∀ᶠ n in atTop, (1 / 2 : ℝ) * L n ≤ (r + 1) * L n - W n := by
      filter_upwards [ratio.eventually (gt_mem_nhds (show r < r + 1 / 2 by linarith))] with n hn
      have hh := (div_lt_iff₀ (positive n)).mp hn
      linarith
    exact tendsto_atTop_mono' atTop he (large.const_mul_atTop (by norm_num : 0 < (1 / 2 : ℝ)))

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

/-- Original admission gives closed limiting rate bounds, including a
positive lower bound for every designated fast layer. No strict bound is
inferred for a different layer whose rate can vanish at the limit.
Source: 08-mixed.tex:3–39; 10-terminal.tex:1032–1047. -/
theorem mixed_original_finite_ratio_rates (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (r : ℝ)
    (ratio : Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 r)) :
    (S.damped = false → r ≤ C.maxSlope) ∧
    (∀ j, 0 ≤ S.left.rate r j) ∧ (∀ j, 0 ≤ S.right.rate r j) ∧
    (∀ j ∈ S.left.fast, S.fastLower / 2 ≤ S.left.rate r j) ∧
    (∀ j ∈ S.right.fast, S.fastLower / 2 ≤ S.right.rate r j) := by
  have rateLimit (R : MixedRateList) (j : Fin R.count) :
      Tendsto (fun n => R.rate ((C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) j)
        atTop (𝓝 (R.rate r j)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul ratio)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hd
    exact le_of_tendsto ratio (Eventually.of_forall fun n =>
      (((C.admitted _).mp (admitted n)).2.2.1 hd).le)
  · intro j
    exact ge_of_tendsto (rateLimit S.left j) (Eventually.of_forall fun n =>
      (((C.admitted _).mp (admitted n)).2.2.2.1 j).le)
  · intro j
    exact ge_of_tendsto (rateLimit S.right j) (Eventually.of_forall fun n =>
      (((C.admitted _).mp (admitted n)).2.2.2.2.1 j).le)
  · intro j hj
    exact ge_of_tendsto (rateLimit S.left j) (Eventually.of_forall fun n =>
      (((C.admitted _).mp (admitted n)).2.2.2.2.2.1 j hj).le)
  · intro j hj
    exact ge_of_tendsto (rateLimit S.right j) (Eventually.of_forall fun n =>
      (((C.admitted _).mp (admitted n)).2.2.2.2.2.2.1 j hj).le)

/-- An original mixed ratio can diverge only in the damped model.
Source: 08-mixed.tex:3–39,41–65. -/
theorem mixed_original_infinite_ratio_damped (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (ratio : Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop atTop) :
    S.damped = true := by
  cases hd : S.damped with
  | true => rfl
  | false =>
      obtain ⟨n, hn⟩ := (ratio.eventually_gt_atTop C.maxSlope).exists
      exact (not_lt_of_gt hn (((C.admitted _).mp (admitted n)).2.2.1 hd)).elim

end Hilbert16.RawPackets
