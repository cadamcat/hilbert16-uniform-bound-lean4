import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRoomRestriction
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralRestriction
/-! # Original infinite-ratio sequences in the finite action cut graph

The same fixed cuts and original subsequence eventually belong to the
open graph base, and the retained outer logarithm diverges there.
Source: 10-terminal.tex:890–958; 11-counting.tex:724–778.
-/

noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

/-- No additional clock or graph admission premise is needed for a
fixed positive cut and fixed fraction of the original action interval. -/
theorem cutLogGraph_eventually (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop)
    (k : ℕ) (hk : 2 ≤ k) (T : ℝ) (hT : 0 < T) :
    ∀ᶠ n in atTop, x n ∈ (cutLogGraph C k T hT).base := by
  have hL : Tendsto (fun n => additiveBActionLength C (x n)) atTop atTop :=
    (additive_infinite_ratio_clock_margins
    (fun n => (C.layout (x n)).1) (fun n => (C.layout (x n)).2.1)
    C.threshold C.threshold_large (fun n => ((C.admitted _).mp (hx n)).1) hr).2.1
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hB := (hL.atTop_div_const hkp).eventually_gt_atTop T
  filter_upwards [hB, hL.eventually_gt_atTop (2 * T)] with n hn hLn
  have hLn₀ : 0 ≤ additiveBActionLength C (x n) := by linarith only [hLn, hT]
  have hhalf : additiveBActionLength C (x n) / k ≤ additiveBActionLength C (x n) / 2 := by
    apply (div_le_iff₀ hkp).mpr
    nlinarith only [hLn₀, hkr]
  exact ⟨hx n, hn, by linarith only [hhalf, hLn]⟩

/-- The outer action logarithm is explicitly retained as an enlarged
coordinate. Its divergence supplies a later unbounded graph corner. -/
theorem cutLogGraph_outer_diverges (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop)
    (k : ℕ) (T : ℝ) (hT : 0 < T) :
    Tendsto (fun n => |Fin.append (x n) ((cutLogGraph C k T hT).branch (x n))
      ((1 : Fin 7).natAdd a)|) atTop atTop := by
  have hQ := (additive_infinite_ratio_clock_margins
    (fun n => (C.layout (x n)).1) (fun n => (C.layout (x n)).2.1)
    C.threshold C.threshold_large (fun n => ((C.admitted _).mp (hx n)).1) hr).1
  have hl := Real.tendsto_log_atTop.comp hQ
  simp only [Fin.append_right]
  change Tendsto (fun n => |Real.log (C.layout (x n)).2.1|) atTop atTop
  exact tendsto_atTop_mono (fun n => le_abs_self _) hl

end Hilbert16.RawPackets.AdditiveBActionNormalization
