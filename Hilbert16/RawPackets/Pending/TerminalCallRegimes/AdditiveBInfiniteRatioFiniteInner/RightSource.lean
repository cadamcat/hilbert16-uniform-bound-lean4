import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightSlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentLimits
/-! # An actual right one-rate source before the terminal cut

The same original reference and limiting ordinary parameters determine a
source-backed kernel on independent arguments. Its scalar and signed slow
limits do not depend on the fixed terminal cut chosen later.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–778.
-/

noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def rightParameters (x : Space a) (k : ℕ) (T : ℝ) : Space (parameterCount S) :=
  normalCenter S (rightSlow C x k T) (C.layout x).2.2.2.2.2.2.2
    (stripDelta C x (rightStart C x k))
    (rightActionLength C x k T / additiveBActionPoint C x (rightStart C x k))

theorem right_segment_parameters (x : Space a) (reference : ℝ) (k : ℕ) (T : ℝ) :
    (segmentLayout C x reference (rightStart C x k) (rightActionLength C x k T)).2.2.2.2 =
      rightParameters C x k T := rfl

theorem rightParameters_tendsto (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hL : Tendsto (fun n => additiveBActionLength C (x n)) atTop atTop)
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop)
    {χ₀ χ₁ : Space S.slow.count} {η : Space S.ordinaryDimension} {δ M : ℝ}
    (hχ₀ : Tendsto (fun n => (C.layout (x n)).2.2.2.1) atTop (𝓝 χ₀))
    (hχ₁ : Tendsto (fun n => endpointSlow C (x n)) atTop (𝓝 χ₁))
    (hη : Tendsto (fun n => (C.layout (x n)).2.2.2.2.2.2.2) atTop (𝓝 η))
    (hδ : Tendsto (fun n => (C.layout (x n)).2.2.1) atTop (𝓝 δ))
    (k : ℕ) (hk : 0 < k)
    (hM : ∀ T : ℝ, Tendsto (fun n => rightActionLength C (x n) k T /
      additiveBActionPoint C (x n) (rightStart C (x n) k)) atTop (𝓝 M))
    (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n => rightParameters C (x n) k T) atTop
      (𝓝 (normalCenter S (positiveSlow S.slow χ₁) η 0 M)) := by
  have hd : Tendsto (fun n => stripDelta C (x n) (rightStart C (x n) k)) atTop (𝓝 (0 : ℝ)) :=
    hδ.div_atTop (right_physical_ratio_large C x hx hr k hk)
  exact normalCenter_tendsto (rightSlow_tendsto C x hx hL hr hχ₀ hχ₁ k hk T hT) hη hd (hM T)

variable {C}

end Hilbert16.RawPackets.AdditiveBActionNormalization
