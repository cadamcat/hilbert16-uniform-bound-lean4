import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.RealProfileNormalization
import Hilbert16.ScalarSubdivision.StateContactArguments
import Hilbert16.ScalarSubdivision.StateContactFields
import Hilbert16.ScalarSubdivision.StateFieldDerivatives
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # First jets with independent ordinary and state arguments -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def pairedStateValue {n : ℕ} (E : BoundedAnalyticField (n + 1))
    (y : Space n) (s : ℝ) : ℝ := E.realValue (Fin.append y (fun _ : Fin 1 => s))

def pairedStateFirstJet {n : ℕ} (E : BoundedAnalyticField (n + 1))
    (v : Space n × ℝ) : ℝ := |pairedStateValue E v.1 v.2| + |deriv (pairedStateValue E v.1) v.2|

theorem pairedStateValue_eq {n : ℕ} (E : BoundedAnalyticField (n + 1))
    (y : Space n) (s : ℝ) :
    pairedStateValue E y s = stateFieldValue (r := 0) E y 0 s := by
  simp only [pairedStateValue, stateFieldValue, stateProfileArguments,
    Fin.append_right_nil _ _ rfl, Fin.cast_refl, Function.comp_id]

theorem pairedStateFirstJet_continuousAt {n : ℕ} (E : BoundedAnalyticField (n + 1))
    (v : Space n × ℝ)
    (hv : complexify (Fin.append v.1 (fun _ : Fin 1 => v.2)) ∈ E.domain) :
    ContinuousAt (pairedStateFirstJet E) v := by
  let J : Space n × ℝ → (Space n × Space 0) × ℝ := fun q => ((q.1, 0), q.2)
  have hJ : Continuous J := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have hdom : complexify (stateProfileArguments v.1 (0 : Space 0) v.2) ∈ E.domain := by
    simpa only [stateProfileArguments, Fin.append_right_nil _ _ rfl, Fin.cast_refl,
      Function.comp_id] using hv
  have hvalue := ((stateFieldValue_analytic (r := 0) E (J v) hdom).continuousAt.comp
    hJ.continuousAt).abs
  have hderiv := ((stateFieldDerivative_continuousAt (r := 0) E (J v) hdom).comp
    hJ.continuousAt).abs
  have heq (y : Space n) : stateFieldValue (r := 0) E y 0 = pairedStateValue E y :=
    funext (fun s => (pairedStateValue_eq E y s).symm)
  simp only [Function.comp_def, J] at hvalue hderiv
  simp_rw [stateFieldDerivative, heq] at hderiv
  simp_rw [heq] at hvalue
  exact hvalue.add hderiv

/-- Contact at zero preserves every state derivative because the state
remains independent of the contact argument. Source: 09-subdivision.tex:138–146. -/
theorem stateContactLeadingFunction_state_jet_zero {n : ℕ}
    (E : BoundedAnalyticField (n + 1)) (power : ℝ) (r : Fin n → ℝ)
    (y : Space n) (s : ℝ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ =>
      (stateContactLeadingFunction E power r (complexify (stateContactArguments y 0 t))).re) s =
        iteratedDeriv k (pairedStateValue E y) s := by
  have hfun : (fun t : ℝ =>
      (stateContactLeadingFunction E power r (complexify (stateContactArguments y 0 t))).re) =
      pairedStateValue E y := by
    funext t
    rw [stateContactArguments_complexify, Complex.ofReal_zero,
      stateContactLeadingFunction_zero]
    change (E.value (Fin.append (complexify y) (complexify (fun _ : Fin 1 => t)))).re = _
    rw [← complexify_append]
    rfl
  rw [hfun]

theorem stateContactField_firstJet_zero {n : ℕ}
    (E : BoundedAnalyticField (n + 1)) (power : ℝ) (r : Fin n → ℝ)
    (G : BoundedAnalyticField (n + 1 + 1))
    (hG : G.value = stateContactLeadingFunction E power r) (v : Space n × ℝ) :
    |stateFieldValue G v.1 0 v.2| + |stateFieldDerivative G ((v.1, 0), v.2)| =
      pairedStateFirstJet E v := by
  have hfun : stateFieldValue G v.1 (0 : Space 1) = pairedStateValue E v.1 := by
    funext t
    change (G.value (complexify (stateContactArguments v.1 0 t))).re = _
    rw [hG]
    exact stateContactLeadingFunction_state_jet_zero E power r v.1 t 0
  simp only [pairedStateFirstJet, stateFieldDerivative, hfun]

#print axioms pairedStateFirstJet_continuousAt
#print axioms stateContactLeadingFunction_state_jet_zero
#print axioms stateContactField_firstJet_zero

end Hilbert16.ScalarSubdivision
