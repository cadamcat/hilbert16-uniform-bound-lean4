import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MultiplicativeProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Vanishing fast amplitudes at the multiplicative cuts

The original amplitudes need only be bounded. Every positive integer charge
has a divergent exponential action gap, and fixed signed powers of the
chosen scale remain constants.
Source: 06-additive.tex:146–168; 10-terminal.tex:540–555; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

private theorem bounded_weighted_decay (P : ChargeList) (f : Space P.count) (A : ℝ)
    (e : ℕ → Space P.count) (he : ∀ n, ‖e n‖ ≤ A)
    (u : ℕ → ℝ) (hu : Tendsto u atTop atTop) :
    Tendsto (fun n i => e n i * f i * Real.exp (-(P.weight i : ℝ) * u n))
      atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hw : 0 < (P.weight i : ℝ) := by exact_mod_cast P.positive i
  have hexp : Tendsto (fun n => Real.exp (-(P.weight i : ℝ) * u n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hu.const_mul_atTop hw)
  apply squeeze_zero_norm (a := fun n => (A * |f i|) * Real.exp (-(P.weight i : ℝ) * u n))
  · intro n
    have hi : |e n i| ≤ A := by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (e n) i).trans (he n)
    simp only [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hi (abs_nonneg _)) (Real.exp_pos _).le
  · simpa only [mul_zero] using hexp.const_mul (A * |f i|)

/-- Both new fast amplitude vectors tend to zero on the same original
admitted sequence, with one fixed scale and the original signed powers.
Source: 10-terminal.tex:540–555,973–1029; 11-counting.tex:734–778. -/
theorem multiplicative_fast_amplitudes_tendsto
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (hratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1)
      atTop atTop) (c : ℝ) (hc : 1 < c) :
    Tendsto (fun n => multiplicativeLeft S.left S.leftPower (C.layout (x n)).1
      (C.layout (x n)).2.2.1 c (C.layout (x n)).2.2.2.2.1) atTop (𝓝 0) ∧
      Tendsto (fun n => multiplicativeRight S.right S.rightPower (C.layout (x n)).1
        (C.layout (x n)).2.1 (C.layout (x n)).2.2.1 c (C.layout (x n)).2.2.2.2.2.1)
        atTop (𝓝 0) := by
  have hcuts := multiplicative_cut_distances_large C x hx hq hratio c hc
  constructor
  · convert bounded_weighted_decay S.left (fun i => c ^ (S.leftPower i : ℝ)) C.amplitude
        (fun n => (C.layout (x n)).2.2.2.2.1)
        (fun n => ((C.admitted _).mp (hx n)).2.2.2.2.1.le)
        (fun n => multiplicativeLeftCut (C.layout (x n)).1 (C.layout (x n)).2.2.1 c) hcuts.1 using 1
    rfl
  · have hh := bounded_weighted_decay S.right (fun i => c ^ (-(S.rightPower i : ℝ))) C.amplitude
      (fun n => (C.layout (x n)).2.2.2.2.2.1)
      (fun n => ((C.admitted _).mp (hx n)).2.2.2.2.2.1.le)
      (fun n => additiveBActionLength C (x n) - multiplicativeRightCut (C.layout (x n)).1
        (C.layout (x n)).2.1 (C.layout (x n)).2.2.1 c) hcuts.2.2.2
    convert hh using 1
    funext n i
    dsimp only [multiplicativeRight, multiplicativeRightCut, additiveBActionLength]
    congr 2
    ring

end Hilbert16.RawPackets.AdditiveBActionNormalization
