import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.ReflectedUniformBoxes
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.ScalarJetBounds
import Hilbert16.ScalarSubdivision.ScalarStateJets
import Hilbert16.ScalarSubdivision.StateReflection
/-! # Actual scalar coordinate domains and jets under state reflection -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem scalarCoordinateValue_snoc (P : ScalarIdentityPiece A) (q : Space (a + 1)) (t : ℝ) :
    scalarCoordinateValue P (Fin.snoc q t) = P.scalar (Fin.init q) (q (Fin.last a), t) := by
  have htuple : Fin.snoc q t = Fin.append (Fin.init q) (planeCoordinates (q (Fin.last a), t)) := by
    rw [scalarStateTuple_eq, Fin.snoc_init_self]
  rw [htuple]
  simp [scalarCoordinateValue, planeCoordinates]

theorem scalarStateJet_reflection (P : ScalarIdentityPiece A) (k : ℕ)
    (q : Space (a + 1)) (t : ℝ) :
    scalarStateJet (stateReflectionPiece P) k (Fin.snoc q t) =
      -((-1 : ℝ) ^ k * scalarStateJet P k (Fin.snoc q (-t))) := by
  have hfun : (fun u => scalarCoordinateValue (stateReflectionPiece P) (Fin.snoc q u)) =
      (fun u => -scalarCoordinateValue P (Fin.snoc q (-u))) := by
    funext u
    rw [scalarCoordinateValue_snoc, stateReflectionPiece_scalar, scalarCoordinateValue_snoc]
  simp only [scalarStateJet, lastCoordinateJet, Fin.init_snoc, Fin.snoc_last]
  rw [hfun, iteratedDeriv_fun_neg]
  exact congrArg Neg.neg (iteratedDeriv_comp_neg k
    (fun u => scalarCoordinateValue P (Fin.snoc q u)) t)

theorem scalarStateJet_reflection_abs (P : ScalarIdentityPiece A) (k : ℕ)
    (q : Space (a + 1)) (t : ℝ) :
    |scalarStateJet (stateReflectionPiece P) k (Fin.snoc q t)| =
      |scalarStateJet P k (Fin.snoc q (-t))| := by
  rw [scalarStateJet_reflection]
  simp only [abs_neg, abs_mul, abs_pow, abs_one, one_pow, one_mul]

theorem scalarJetSum_reflection (P : ScalarIdentityPiece A) (k : ℕ)
    (q : Space (a + 1)) (t : ℝ) :
    scalarJetSum (stateReflectionPiece P) k (Fin.snoc q t) =
      scalarJetSum P k (Fin.snoc q (-t)) := by
  unfold scalarJetSum
  apply Finset.sum_congr rfl
  intro j _
  exact scalarStateJet_reflection_abs P j q t

/-- Reflection identifies the whole actual coordinate image, including
points on either side of each selected center.
Source: 09-subdivision.tex:403–419. -/
theorem scalarCoordinateDomain_reflection (P : ScalarIdentityPiece A)
    (q : Space (a + 1)) (t : ℝ) :
    Fin.snoc q t ∈ scalarCoordinateDomain (stateReflectionPiece P) ↔
      Fin.snoc q (-t) ∈ scalarCoordinateDomain P := by
  have htuple (u : ℝ) : Fin.snoc q u = Fin.append (Fin.init q)
      (planeCoordinates (q (Fin.last a), u)) := by
    rw [scalarStateTuple_eq, Fin.snoc_init_self]
  rw [htuple, htuple, scalarCoordinateDomain_mem_iff, scalarCoordinateDomain_mem_iff]
  constructor
  · rintro ⟨z, hz, heq⟩
    refine ⟨z, hz, ?_⟩
    change stateReflection (P.coordinate (Fin.append (Fin.init q) (planeCoordinates z))) = _ at heq
    have h := congrArg stateReflection heq
    rw [stateReflection_stateReflection] at h
    exact h
  · rintro ⟨z, hz, heq⟩
    refine ⟨z, hz, ?_⟩
    change stateReflection (P.coordinate (Fin.append (Fin.init q) (planeCoordinates z))) = _
    rw [heq]
    simp only [stateReflection, neg_neg]

#print axioms scalarStateJet_reflection
#print axioms scalarStateJet_reflection_abs
#print axioms scalarJetSum_reflection
#print axioms scalarCoordinateDomain_reflection

end Hilbert16.ScalarSubdivision
