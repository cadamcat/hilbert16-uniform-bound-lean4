import Hilbert16.ScalarSubdivision.PreparedClockContinuity
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
/-! # Definable continuous leading factors in a prepared Euler clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily parameterBase)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}
  {C : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}

def preparedScaleValue (P : ScalarIdentityPiece A) (Q : PreparedFamily C f)
    (i : Fin N) (x : Space (a + 2)) : ℝ :=
  PreparedFamily.clockScale Q i (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1

def preparedEulerMultiplier (P : ScalarIdentityPiece A) (Q : PreparedFamily C f)
    (x : Space (a + 2)) : ℝ :=
  ((P.coordinate x).1 - Q.center (fun j => x (Fin.castAdd 2 j))) / (P.coordinate x).1

def preparedEulerLeading (P : ScalarIdentityPiece A) (Q : PreparedFamily C f)
    (i k : Fin N) (n : ℕ) (x : Space (a + 2)) : ℝ :=
  preparedEulerMultiplier P Q x * f k (clockBasePoint P x) * preparedScaleValue P Q i x ^ n

theorem preparedEulerLeading_definable (P : ScalarIdentityPiece A)
    (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) (i k : Fin N) (n : ℕ)
    (hne : ∀ p ∈ parameterBase C, Q.coefficient i p ≠ 0)
    (hf : GloballySubanalyticOn C (f k)) :
    GloballySubanalyticOn (preparedClockRegion P C) (preparedEulerLeading P Q i k n) := by
  let E := preparedClockDomain P hC hopen Q
  have ht : GloballySubanalyticOn E.region (fun x => (P.coordinate x).1) := by
    simpa using globallySubanalyticOn_mono (P.coordinate_definable 0) E.definable E.subset
  have hdiff : GloballySubanalyticOn E.region
      (fun x => (P.coordinate x).1 - Q.center (fun j => x (Fin.castAdd 2 j))) := by
    simpa only [one_mul] using globallySubanalyticOn_signed_sub ht E.center_definable 1
  have hdatum := globallySubanalyticOn_comp_tuple P.region_definable
    (clockInput P) (clockInput_definable P) hf
  exact globallySubanalyticOn_mul
    (globallySubanalyticOn_mul (globallySubanalyticOn_div hdiff ht) hdatum)
    (globallySubanalyticOn_pow (preparedStateScalingDomain P hC hopen Q i hne).scale_definable n)

theorem preparedEulerLeading_nonzero (P : ScalarIdentityPiece A)
    (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) (i k : Fin N) (n : ℕ)
    (hne : ∀ p ∈ parameterBase C, Q.coefficient i p ≠ 0)
    (hk : ∀ q ∈ C, f k q ≠ 0)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    preparedEulerLeading P Q i k n x ≠ 0 := by
  have hgap : (P.coordinate x).1 - Q.center (fun j => x (Fin.castAdd 2 j)) ≠ 0 := by
    intro hzero
    have hpos := (preparedClockDomain P hC hopen Q).positive_clock x hx
    rw [hzero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact mul_ne_zero
    (mul_ne_zero (div_ne_zero hgap (ne_of_gt (P.positive_clock x hx.1))) (hk _ hx.2))
    (pow_ne_zero n ((preparedStateScalingDomain P hC hopen Q i hne).scale_nonzero x hx))

theorem preparedEulerLeading_continuous (P : ScalarIdentityPiece A)
    (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C f) (i k : Fin N) (n : ℕ) (p : Space a) :
    ContinuousOn (fun z : Plane => preparedEulerLeading P Q i k n
      (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ preparedClockRegion P C} := by
  have ht : ContinuousOn (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).1)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ preparedClockRegion P C} :=
    fun z hz => (P.coordinate_analytic p z hz.1).continuousAt.fst.continuousWithinAt
  have hc : ContinuousOn (fun _ : Plane => Q.center p)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ preparedClockRegion P C} := continuousOn_const
  have hh := (ht.sub hc).div ht
    (fun z hz => ne_of_gt (P.positive_clock _ hz.1))
  have h := (hh.mul (preparedClockDatum_continuous P hC hopen Q k p)).mul
    ((preparedClockScale_continuous P hC hopen Q i p).pow n)
  apply h.congr
  intro z _
  simp only [preparedEulerLeading, preparedEulerMultiplier, preparedScaleValue,
    Fin.append_left, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply]

end Hilbert16.ScalarSubdivision
