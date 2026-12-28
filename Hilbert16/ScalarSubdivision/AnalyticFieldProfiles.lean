import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticProfileSmallness
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.StateIndependentFactor
/-! # Real profile calculus for bounded holomorphic fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem complexify_real_analytic (n : ℕ) (x : Space n) : AnalyticAt ℝ (@complexify n) x := by
  apply AnalyticAt.pi
  intro k
  exact (Complex.ofRealCLM.analyticAt _).comp
    ((ContinuousLinearMap.proj (R := ℝ) k).analyticAt x)

theorem boundedField_realValue_analytic {n : ℕ} (E : BoundedAnalyticField n)
    (x : Space n) (hx : complexify x ∈ E.domain) : AnalyticAt ℝ E.realValue x :=
  (Complex.reCLM.analyticAt _).comp
    ((E.analytic _ hx).restrictScalars.comp (complexify_real_analytic n x))

theorem appendPair_real_analytic (n r : ℕ) (q : Space n × Space r) :
    AnalyticAt ℝ (fun v : Space n × Space r => Fin.append v.1 v.2) q := by
  apply AnalyticAt.pi
  intro k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [Fin.append_left]
    exact ((ContinuousLinearMap.proj (R := ℝ) k).analyticAt q.1).comp analyticAt_fst
  · simp only [Fin.append_right]
    exact ((ContinuousLinearMap.proj (R := ℝ) k).analyticAt q.2).comp analyticAt_snd

def fieldProfileValue {n r : ℕ} (E : BoundedAnalyticField (n + r))
    (y : Space n) (X : Space r) : ℝ := E.realValue (Fin.append y X)

/-- A bounded holomorphic field normalized along a compact real zero
slice has uniform profile correction and logarithmic derivative control.
Source: 09-subdivision.tex:243–261. -/
theorem boundedField_profile_smallness {n r : ℕ} (E : BoundedAnalyticField (n + r))
    (s : Fin r → ℝ) {S : Set (Space n)} (hS : IsCompact S)
    (hSD : ∀ y ∈ S, complexify (Fin.append y (0 : Space r)) ∈ E.domain)
    (hzero : ∀ y ∈ S, fieldProfileValue E y 0 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ y ∈ S, ∀ X : Space r, ‖X‖ < δ →
      complexify (Fin.append y X) ∈ E.domain ∧
      analyticProfileCorrection (fieldProfileValue E) s (y, X) < ε := by
  let W : Set (Space n × Space r) :=
    {q | complexify (Fin.append q.1 q.2) ∈ E.domain}
  have happend : Continuous (fun q : Space n × Space r => Fin.append q.1 q.2) :=
    continuous_iff_continuousAt.mpr (fun q => (appendPair_real_analytic n r q).continuousAt)
  have hW : IsOpen W := E.domain_open.preimage ((complexify_continuous _).comp happend)
  have hF : AnalyticOnNhd ℝ (Function.uncurry (fieldProfileValue E)) W := by
    intro q hq
    change AnalyticAt ℝ (fun v : Space n × Space r => E.realValue (Fin.append v.1 v.2)) q
    exact AnalyticAt.comp (f := fun v : Space n × Space r => Fin.append v.1 v.2) (x := q)
      (boundedField_realValue_analytic E _ hq) (appendPair_real_analytic n r q)
  exact analytic_profile_correction_small (fieldProfileValue E) s hS hW hF hSD hzero hε

#print axioms boundedField_realValue_analytic
#print axioms boundedField_profile_smallness

end Hilbert16.ScalarSubdivision
