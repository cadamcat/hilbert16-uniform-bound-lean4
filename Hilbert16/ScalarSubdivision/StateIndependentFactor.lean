import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ProfileNormalization
/-! # Scalar factors independent of the spare state coordinate -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem complexInit_analytic (n : ℕ) (z : ComplexSpace (n + 1)) :
    AnalyticAt ℂ (@Fin.init n (fun _ => ℂ)) z := by
  apply AnalyticAt.pi
  intro k
  exact (ContinuousLinearMap.proj (R := ℂ) k.castSucc).analyticAt z

def stateIndependentField {n : ℕ} (E : BoundedAnalyticField n) :
    BoundedAnalyticField (n + 1) where
  domain := Fin.init ⁻¹' E.domain
  domain_open := E.domain_open.preimage (continuous_pi (fun k => continuous_apply k.castSucc))
  value := fun z => E.value (Fin.init z)
  analytic := fun z hz => (E.analytic _ hz).comp (complexInit_analytic n z)
  bound := E.bound
  bound_positive := E.bound_positive
  bounded := fun z hz => E.bounded _ hz
  real_values := fun x hx => E.real_values (Fin.init x) hx

theorem complexInit_dist_le {n : ℕ} (z : ComplexSpace (n + 1)) (c : ComplexSpace n) :
    dist (Fin.init z) c ≤ dist z (Fin.append c (0 : ComplexSpace 1)) := by
  simp only [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro k
  have heq : k.castSucc = Fin.castAdd 1 k := by apply Fin.ext; rfl
  simpa only [Pi.sub_apply, Fin.init, heq, Fin.append_left] using
    norm_le_pi_norm (z - Fin.append c (0 : ComplexSpace 1)) (Fin.castAdd 1 k)

/-- Adding an unused state coordinate gives the exact ScalarFactor
interface while retaining the original larger analytic room.
Source: 09-subdivision.tex:233–261. -/
def stateIndependentFactor {a n r : ℕ} (E : BoundedAnalyticField (n + r))
    (ordinary : Space a → Space n) (center : ComplexSpace (n + r))
    (radius : ℝ) (hradius : 0 < radius)
    (hroom : Metric.ball center (2 * radius) ⊆ E.domain) : ScalarFactor a r where
  ordinaryCount := n
  ordinary := ordinary
  center := Fin.append center (0 : ComplexSpace 1)
  radius := radius
  radius_positive := hradius
  field := stateIndependentField E
  larger_room := fun z hz => hroom
    ((complexInit_dist_le z center).trans_lt hz)

theorem stateIndependentFactor_value {a n r : ℕ} (E : BoundedAnalyticField (n + r))
    (ordinary : Space a → Space n) (center : ComplexSpace (n + r))
    (radius : ℝ) (hradius : 0 < radius)
    (hroom : Metric.ball center (2 * radius) ⊆ E.domain)
    (p : Space a) (X : Space r) (z : ℝ) :
    (stateIndependentFactor E ordinary center radius hradius hroom).value p X z =
      E.realValue (Fin.append (ordinary p) X) := by
  change (E.value (Fin.init (complexify
    (Fin.append (Fin.append (ordinary p) X) (fun _ : Fin 1 => z))))).re = _
  have heq : Fin.init (complexify
      (Fin.append (Fin.append (ordinary p) X) (fun _ : Fin 1 => z))) =
      complexify (Fin.append (ordinary p) X) := by
    ext k
    have heq : k.castSucc = Fin.castAdd 1 k := by apply Fin.ext; rfl
    simp only [Fin.init, complexify, heq, Fin.append_left]
  rw [heq]
  rfl

theorem stateIndependentFactor_profile_only {a n r : ℕ} (E : BoundedAnalyticField (n + r))
    (ordinary : Space a → Space n) (center : ComplexSpace (n + r))
    (radius : ℝ) (hradius : 0 < radius)
    (hroom : Metric.ball center (2 * radius) ⊆ E.domain)
    (p : Space a) (X : Space r) (z : ℝ) :
    (stateIndependentFactor E ordinary center radius hradius hroom).value p X z =
      (stateIndependentFactor E ordinary center radius hradius hroom).value p X 0 := by
  rw [stateIndependentFactor_value, stateIndependentFactor_value]

theorem stateIndependentFactor_normalized {a n r : ℕ}
    (E G : BoundedAnalyticField (n + r)) (hG : G.value = normalizedProfileValue E)
    (ordinary : Space a → Space n) (center : ComplexSpace (n + r))
    (radius : ℝ) (hradius : 0 < radius)
    (hroom : Metric.ball center (2 * radius) ⊆ G.domain) (p : Space a) :
    (stateIndependentFactor G ordinary center radius hradius hroom).value p 0 0 = 1 := by
  rw [stateIndependentFactor_value]
  change (G.value (complexify (Fin.append (ordinary p) (0 : Space r)))).re = 1
  have heq : complexify (Fin.append (ordinary p) (0 : Space r)) =
      Fin.append (complexify (ordinary p)) (0 : ComplexSpace r) := by
    ext k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      simp only [complexify, Fin.append_left, Fin.append_right, Pi.zero_apply, Complex.ofReal_zero]
  rw [hG, heq, normalizedProfileValue_zero]
  rfl

#print axioms stateIndependentField
#print axioms stateIndependentFactor
#print axioms stateIndependentFactor_value
#print axioms stateIndependentFactor_normalized

end Hilbert16.ScalarSubdivision
