import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
/-! # Joint ordinary, profile and state arguments for terminal fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def stateProfileArguments {n r : ℕ} (y : Space n) (X : Space r) (z : ℝ) :
    Space (n + r + 1) := Fin.append (Fin.append y X) (fun _ : Fin 1 => z)

theorem stateProfileArguments_analytic (n r : ℕ) (q : (Space n × Space r) × ℝ) :
    AnalyticAt ℝ (fun v : (Space n × Space r) × ℝ => stateProfileArguments v.1.1 v.1.2 v.2) q := by
  apply AnalyticAt.pi
  intro k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [stateProfileArguments, Fin.append_left]
      let L : ((Space n × Space r) × ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) k).comp
          ((ContinuousLinearMap.fst ℝ (Space n) (Space r)).comp
            (ContinuousLinearMap.fst ℝ (Space n × Space r) ℝ))
      exact L.analyticAt q
    · simp only [stateProfileArguments, Fin.append_left, Fin.append_right]
      let L : ((Space n × Space r) × ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) k).comp
          ((ContinuousLinearMap.snd ℝ (Space n) (Space r)).comp
            (ContinuousLinearMap.fst ℝ (Space n × Space r) ℝ))
      exact L.analyticAt q
  · simp only [stateProfileArguments, Fin.append_right]
    exact analyticAt_snd

theorem stateProfileArguments_continuous (n r : ℕ) :
    Continuous (fun q : (Space n × Space r) × ℝ => stateProfileArguments q.1.1 q.1.2 q.2) :=
  continuous_iff_continuousAt.mpr (fun q => (stateProfileArguments_analytic n r q).continuousAt)

theorem zeroStateProfileArguments_continuous (n r : ℕ) :
    Continuous (fun q : Space n × ℝ => stateProfileArguments q.1 (0 : Space r) q.2) :=
  (stateProfileArguments_continuous n r).comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)

theorem stateProfileArguments_profile_distance {n r : ℕ}
    (y : Space n) (X : Space r) (z : ℝ) :
    dist (complexify (stateProfileArguments y X z))
      (complexify (stateProfileArguments y (0 : Space r) z)) ≤ ‖X‖ := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg X)).mpr
  intro k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [Pi.sub_apply, complexify, stateProfileArguments, Fin.append_left,
        sub_self, norm_zero]
      exact norm_nonneg X
    · simpa only [Pi.sub_apply, complexify, stateProfileArguments, Fin.append_left,
        Fin.append_right, Pi.zero_apply, Complex.ofReal_zero, sub_zero,
        Complex.norm_real] using norm_le_pi_norm X k
  · simp only [Pi.sub_apply, complexify, stateProfileArguments, Fin.append_right,
      sub_self, norm_zero]
    exact norm_nonneg X

def stateFieldValue {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (y : Space n) (X : Space r) (z : ℝ) : ℝ := E.realValue (stateProfileArguments y X z)

theorem stateFieldValue_analytic {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (q : (Space n × Space r) × ℝ)
    (hq : complexify (stateProfileArguments q.1.1 q.1.2 q.2) ∈ E.domain) :
    AnalyticAt ℝ (fun v : (Space n × Space r) × ℝ => stateFieldValue E v.1.1 v.1.2 v.2) q := by
  exact AnalyticAt.comp (f := fun v : (Space n × Space r) × ℝ =>
    stateProfileArguments v.1.1 v.1.2 v.2) (x := q)
    (boundedField_realValue_analytic E _ hq) (stateProfileArguments_analytic n r q)

#print axioms stateProfileArguments_analytic
#print axioms stateProfileArguments_profile_distance
#print axioms stateFieldValue_analytic

end Hilbert16.ScalarSubdivision
