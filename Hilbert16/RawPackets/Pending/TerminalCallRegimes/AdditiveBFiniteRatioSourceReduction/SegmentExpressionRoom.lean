import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlFunctions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.CutExponentials
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ScalarExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Actual regular room for the finite segment expression arrays

Only the finitely requested signed powers are intersected. Their full
independent scalar control arguments converge strictly inside each ball.
Source: 10-terminal.tex:973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M)

theorem segmentRateExpression_regular (T : ℝ) (j : Fin 3) (x : Space a) :
    (segmentRateExpression C T j).RegularAt x := by
  fin_cases j
  · trivial
  · exact ⟨terminalLinearExpression_regular _ _, trivial⟩
  · trivial

theorem segmentFreeExpressions_eventually_regular (T reference : ℝ) (j : Fin 3)
    (v : CallFreeTerminalExpression a) (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hc : Tendsto (fun n => controlArguments C (x n) T) atTop (𝓝 (controlCenter δ M)))
    (hv : ∀ᶠ n in atTop, v.RegularAt (x n)) :
    ∀ᶠ n in atTop, ∀ k,
      (segmentFreeExpressions C δ M hδ hM T reference j v k).RegularAt (x n) := by
  have hleft : ∀ᶠ n in atTop, ∀ i,
      (segmentLeftExpression C δ M hδ hM T j i).RegularAt (x n) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [powerExpression_eventually_regular C δ M hδ hM T
      j.castSucc.castSucc 0 (S.leftPower i) x hx hc] with n hn
    exact ⟨⟨linearCoordinate_regular _ _ _, hn⟩, trivial⟩
  have hright : ∀ᶠ n in atTop, ∀ i,
      (segmentRightExpression C δ M hδ hM T j i).RegularAt (x n) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [powerExpression_eventually_regular C δ M hδ hM T
      j.succ.castSucc 4 (S.rightPower i) x hx hc] with n hn
    exact ⟨⟨linearCoordinate_regular _ _ _, hn⟩, trivial⟩
  have hslow : ∀ᶠ n in atTop, ∀ i,
      (segmentSlowExpression C δ M hδ hM T j i).RegularAt (x n) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [powerExpression_eventually_regular C δ M hδ hM T
      (if S.slow.exponent i < 0 then j.castSucc.castSucc else j.succ.castSucc)
      (if S.slow.exponent i < 0 then 0 else 4) (S.slow.exponent i) x hx hc] with n hn
    exact ⟨linearCoordinate_regular _ _ _, hn⟩
  have hd := quotientExpression_eventually_regular C δ M hδ hM T 0 j.castSucc.castSucc x hx hc
  have hmu := quotientExpression_eventually_regular C δ M hδ hM T
    (if j = 1 then 2 else 1) j.castSucc.castSucc x hx hc
  filter_upwards [hleft, hright, hslow, hd, hmu, hv] with n hl hr hs hd hm hv
  have hp : ∀ k, (segmentParameterExpressions C δ M hδ hM T j k).RegularAt (x n) := by
    intro k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simpa only [segmentParameterExpressions, Fin.append_left] using hs i
      · simpa only [segmentParameterExpressions, Fin.append_left, Fin.append_right] using
          linearCoordinate_regular (parameterMap C) i (x n)
    · simp only [segmentParameterExpressions, Fin.append_right]
      fin_cases k
      · exact hd
      · exact hm
  intro k
  refine Fin.addCases (fun i => ?_) (fun k => ?_) k
  · simpa only [segmentFreeExpressions, Fin.append_left] using segmentRateExpression_regular C T j (x n)
  · refine Fin.addCases (fun i => ?_) (fun k => ?_) k
    · simpa only [segmentFreeExpressions, Fin.append_left, Fin.append_right] using hl i
    · refine Fin.addCases (fun i => ?_) (fun k => ?_) k
      · simpa only [segmentFreeExpressions, Fin.append_left, Fin.append_right] using hr i
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
        · simp only [segmentFreeExpressions, Fin.append_left, Fin.append_right]
          exact ⟨hv, trivial⟩
        · simpa only [segmentFreeExpressions, Fin.append_right] using hp i

end Hilbert16.RawPackets.AdditiveBActionNormalization
