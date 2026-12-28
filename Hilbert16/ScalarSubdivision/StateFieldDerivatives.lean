import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Joint continuity of the state derivative of an analytic field -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def stateFieldDerivative {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (v : (Space n × Space r) × ℝ) : ℝ := deriv (stateFieldValue E v.1.1 v.1.2) v.2

theorem stateFieldDerivative_continuousAt {n r : ℕ}
    (E : BoundedAnalyticField (n + r + 1)) (v : (Space n × Space r) × ℝ)
    (hv : complexify (stateProfileArguments v.1.1 v.1.2 v.2) ∈ E.domain) :
    ContinuousAt (stateFieldDerivative E) v := by
  have hF : ContDiffAt ℝ 1
      (fun q : (Space n × Space r) × ℝ => stateFieldValue E q.1.1 q.1.2 q.2) v :=
    (stateFieldValue_analytic E v hv).contDiffAt
  have hfun : ContDiffAt ℝ 1
      (fun q : ((Space n × Space r) × ℝ) × ℝ => stateFieldValue E q.1.1.1 q.1.1.2 q.2)
      (v, v.2) := by
    have hmap : ContDiffAt ℝ 1
        (fun q : ((Space n × Space r) × ℝ) × ℝ => (q.1.1, q.2)) (v, v.2) :=
      contDiffAt_fst.fst.prodMk contDiffAt_snd
    exact hF.comp (f := fun q : ((Space n × Space r) × ℝ) × ℝ => (q.1.1, q.2)) (v, v.2) hmap
  have hd : ContinuousAt
      (fun q : (Space n × Space r) × ℝ => fderiv ℝ (stateFieldValue E q.1.1 q.1.2) q.2) v :=
    (hfun.fderiv (contDiffAt_snd : ContDiffAt ℝ 0
      (fun q : (Space n × Space r) × ℝ => q.2) v) (by norm_num)).continuousAt
  exact hd.clm_apply continuousAt_const

theorem stateFieldValue_hasDerivAt {n r : ℕ}
    (E : BoundedAnalyticField (n + r + 1)) (y : Space n) (X : Space r) (z : ℝ)
    (hz : complexify (stateProfileArguments y X z) ∈ E.domain) :
    HasDerivAt (stateFieldValue E y X) (stateFieldDerivative E ((y, X), z)) z := by
  have hmap : AnalyticAt ℝ (fun t : ℝ => ((y, X), t)) z :=
    AnalyticAt.prod (analyticAt_const) analyticAt_id
  have h : AnalyticAt ℝ (stateFieldValue E y X) z :=
    (stateFieldValue_analytic E ((y, X), z) hz).comp (f := fun t : ℝ => ((y, X), t)) hmap
  exact h.differentiableAt.hasDerivAt

#print axioms stateFieldDerivative_continuousAt
#print axioms stateFieldValue_hasDerivAt

end Hilbert16.ScalarSubdivision
