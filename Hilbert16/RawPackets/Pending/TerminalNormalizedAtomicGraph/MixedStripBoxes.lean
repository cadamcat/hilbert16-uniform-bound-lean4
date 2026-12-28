import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripProfiles
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedField
/-! # Original endpoint strips in compact finite mixed field boxes -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-- Original profile/rate guards place both endpoint strips in one finite
mixed box. The input state uses its OLD working radius, including the
terminal strip, rather than a new small numerical source radius.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixedStripParameters_mem {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (A : ℝ) (left : Bool)
    (hA : 0 < A) (x : Space a) (hx : x ∈ K.domain) (hcut : A ≤ N.clock (C.layout x).1)
    (M r : ℝ) (hW : (A/N.clock (C.layout x).1)*(C.layout x).2.1 ≤ M)
    (working : ∀ t ∈ Icc (0 : ℝ) 1, |K.solution x t-S.stateCenter| ≤ r) :
    mixedStripParameters C N A left x ∈
      mixedFiniteParameterBox S (A*(N.scale : ℝ)) M C.amplitude r C.parameterSlack := by
  obtain ⟨hL,hWpos,_,hleft,hright,_,_,he,hd,_,hη⟩ := (C.admitted x).mp hx
  have hq := N.clock_positive hL
  have hscalePos : 0 ≤ A/N.clock (C.layout x).1 := div_nonneg hA.le hq.le
  have htail : 0 ≤ 1-A/N.clock (C.layout x).1 := sub_nonneg.mpr ((div_le_one hq).mpr hcut)
  have hscale := N.strip_length A (C.layout x).1 hL.ne'
  have hE : ‖(mixedStripParameters C N A left x).2.2.1‖ ≤ C.amplitude := by
    cases left
    · exact (mixedProfiles_norm_le _ _ _ _ _ htail hL hleft).trans he.le
    · exact he.le
  have hH : ‖(mixedStripParameters C N A left x).2.2.2.1‖ ≤ C.amplitude := by
    cases left
    · exact hd.le
    · exact (mixedProfiles_norm_le _ _ _ _ _ htail hL hright).trans hd.le
  have hi := working _ (mixedStripTime_original_mem C N A left hA x hx hcut 0 (by norm_num))
  refine ⟨⟨⟨mul_nonneg hA.le (Nat.cast_nonneg _), le_rfl⟩,
    ⟨mul_nonneg hscalePos hWpos.le,hW⟩, ?_,?_,?_,?_⟩,?_,?_⟩
  · simpa only [mem_closedBall, dist_zero_right] using hE
  · simpa only [mem_closedBall, dist_zero_right] using hH
  · simpa only [mem_closedBall, Real.dist_eq, mixedStripParameters] using! hi
  · simpa only [mem_closedBall, dist_eq_norm, mixedStripParameters] using! hη.le
  all_goals
    intro j
    have hpos := mul_nonneg hscalePos (mul_nonneg hL.le (by first | exact (hleft j).le | exact (hright j).le))
    first
    | rw [← mixed_linear_rate_eq S.left _ _ hL.ne' j] at hpos
      change 0 ≤ (S.left.intercept j : ℝ)*(A*(N.scale : ℝ)) +
        (S.left.slope j : ℝ)*((A/N.clock (C.layout x).1)*(C.layout x).2.1)
      have hid : (S.left.intercept j : ℝ)*(A*(N.scale : ℝ)) +
          (S.left.slope j : ℝ)*((A/N.clock (C.layout x).1)*(C.layout x).2.1) =
          (A/N.clock (C.layout x).1)*((S.left.intercept j : ℝ)*(C.layout x).1+
            (S.left.slope j : ℝ)*(C.layout x).2.1) := by
        linear_combination -(S.left.intercept j : ℝ)*hscale
      rw [hid]
      exact hpos
    | rw [← mixed_linear_rate_eq S.right _ _ hL.ne' j] at hpos
      change 0 ≤ (S.right.intercept j : ℝ)*(A*(N.scale : ℝ)) +
        (S.right.slope j : ℝ)*((A/N.clock (C.layout x).1)*(C.layout x).2.1)
      have hid : (S.right.intercept j : ℝ)*(A*(N.scale : ℝ)) +
          (S.right.slope j : ℝ)*((A/N.clock (C.layout x).1)*(C.layout x).2.1) =
          (A/N.clock (C.layout x).1)*((S.right.intercept j : ℝ)*(C.layout x).1+
            (S.right.slope j : ℝ)*(C.layout x).2.1) := by
        linear_combination -(S.right.intercept j : ℝ)*hscale
      rw [hid]
      exact hpos

end Hilbert16.RawPackets
