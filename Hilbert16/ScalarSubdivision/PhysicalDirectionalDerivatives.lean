import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FiberInteriors
/-! # Definable physical derivatives along a polynomial field -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} (A : PolynomialFieldFamily d a)

def physicalAffineLine (x : Space (a + 2)) (t : ℝ) : Space (a + 2) :=
  Fin.append (fun j => x (Fin.castAdd 2 j))
    ![x (Fin.natAdd a 0) + t * MvPolynomial.eval x A.first,
      x (Fin.natAdd a 1) + t * MvPolynomial.eval x A.second]

def physicalLinePolynomials : Fin (a + 2) → MvPolynomial (Fin (a + 2 + 1)) ℝ :=
  Fin.append (fun j => MvPolynomial.X (Fin.castAdd 2 j).castSucc)
    ![MvPolynomial.X (Fin.natAdd a 0).castSucc +
        MvPolynomial.X (Fin.last (a + 2)) * MvPolynomial.rename Fin.castSucc A.first,
      MvPolynomial.X (Fin.natAdd a 1).castSucc +
        MvPolynomial.X (Fin.last (a + 2)) * MvPolynomial.rename Fin.castSucc A.second]

theorem physicalLinePolynomials_eval (x : Space (a + 2)) (t : ℝ) :
    (fun j => MvPolynomial.eval (Fin.snoc x t) (physicalLinePolynomials A j)) =
      physicalAffineLine A x t := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [physicalLinePolynomials, physicalAffineLine]
  · fin_cases k
    · simp [physicalLinePolynomials, physicalAffineLine, MvPolynomial.eval_rename, Function.comp_def]
      simp [Fin.snoc, Fin.natAdd]
    · simp [physicalLinePolynomials, physicalAffineLine, MvPolynomial.eval_rename, Function.comp_def]
      simp [Fin.snoc, Fin.natAdd]

theorem physicalAffineLine_append (p : Space a) (z : Plane) (t : ℝ) :
    physicalAffineLine A (Fin.append p (planeCoordinates z)) t =
      Fin.append p (planeCoordinates (z + t • (A.field p).toFun z)) := by
  rw [A.evaluation p z]
  simp [physicalAffineLine, planeCoordinates, smul_eq_mul]

theorem physicalAffineLine_zero (x : Space (a + 2)) : physicalAffineLine A x 0 = x := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let z : Plane := (x (Fin.natAdd a 0), x (Fin.natAdd a 1))
  have heq : Fin.append p (planeCoordinates z) = x := physicalTuple_reconstruction x
  conv_lhs => rw [← heq, physicalAffineLine_append]
  simpa only [zero_smul, add_zero] using heq

variable {A} (P : ScalarIdentityPiece A)

theorem physicalAffineLine_preimage_open (x : Space (a + 2)) :
    IsOpen {t : ℝ | physicalAffineLine A x t ∈ P.region} := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let z : Plane := (x (Fin.natAdd a 0), x (Fin.natAdd a 1))
  have heq : Fin.append p (planeCoordinates z) = x := physicalTuple_reconstruction x
  have hcont : Continuous (fun t : ℝ => z + t • (A.field p).toFun z) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h := (P.region_fiber_open p).preimage hcont
  change IsOpen {t : ℝ | Fin.append p (planeCoordinates (z + t • (A.field p).toFun z)) ∈
    P.region} at h
  simpa only [← heq, physicalAffineLine_append] using h

theorem physicalAffineLine_analyticAt (f : Space (a + 2) → ℝ)
    (hf : ∀ p, AnalyticOnNhd ℝ (fun z => f (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region})
    (x : Space (a + 2)) (t : ℝ) (ht : physicalAffineLine A x t ∈ P.region) :
    AnalyticAt ℝ (fun s => f (physicalAffineLine A x s)) t := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let z : Plane := (x (Fin.natAdd a 0), x (Fin.natAdd a 1))
  have heq : Fin.append p (planeCoordinates z) = x := physicalTuple_reconstruction x
  have hmem : Fin.append p (planeCoordinates (z + t • (A.field p).toFun z)) ∈ P.region := by
    simpa only [← heq, physicalAffineLine_append] using ht
  have hline : AnalyticAt ℝ (fun s : ℝ => z + s • (A.field p).toFun z) t :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h : AnalyticAt ℝ
      ((fun w : Plane => f (Fin.append p (planeCoordinates w))) ∘
        (fun s : ℝ => z + s • (A.field p).toFun z)) t :=
    AnalyticAt.comp (f := fun s : ℝ => z + s • (A.field p).toFun z)
      (g := fun w : Plane => f (Fin.append p (planeCoordinates w))) (hf p _ hmem) hline
  have hfun : (fun s => f (physicalAffineLine A x s)) =
      (fun s => f (Fin.append p (planeCoordinates (z + s • (A.field p).toFun z)))) := by
    funext s
    rw [← heq, physicalAffineLine_append]
  rw [hfun]
  exact h

def physicalFieldDerivative (f : Space (a + 2) → ℝ) (x : Space (a + 2)) : ℝ :=
  deriv (fun t => f (physicalAffineLine A x t)) 0

/-- Physical directional derivatives remain definable on fibers with open
physical domains, including lower-dimensional parameter bases.
Source: 09-subdivision.tex:407–419,454–460. -/
theorem physicalFieldDerivative_definable (f : Space (a + 2) → ℝ)
    (hdef : GloballySubanalyticOn P.region f)
    (hf : ∀ p, AnalyticOnNhd ℝ (fun z => f (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region}) :
    GloballySubanalyticOn P.region (physicalFieldDerivative (A := A) f) := by
  change GloballySubanalyticOn P.region
    (fun x => deriv (fun t => f (physicalAffineLine A x t)) 0)
  let D : Set (Space (a + 2 + 1)) :=
    {q | physicalAffineLine A (Fin.init q) (q (Fin.last (a + 2))) ∈ P.region}
  let g : Space (a + 2 + 1) → ℝ := fun q =>
    f (physicalAffineLine A (Fin.init q) (q (Fin.last (a + 2))))
  have hg : GloballySubanalyticOn D g := by
    have h := globallySubanalyticOn_polynomial_preimage hdef (physicalLinePolynomials A)
    have heval (q : Space (a + 2 + 1)) :
        (fun j => MvPolynomial.eval q (physicalLinePolynomials A j)) =
          physicalAffineLine A (Fin.init q) (q (Fin.last (a + 2))) := by
      simpa only [Fin.snoc_init_self] using
        physicalLinePolynomials_eval A (Fin.init q) (q (Fin.last (a + 2)))
    simpa only [heval] using h
  have hder := globallySubanalyticOn_clockDerivative hg
    (fun x => by simpa only [D, mem_setOf_eq, Fin.init_snoc, Fin.snoc_last] using
      physicalAffineLine_preimage_open P x)
    (fun q hq => by
      simpa only [g, Fin.init_snoc, Fin.snoc_last] using
        (physicalAffineLine_analyticAt P f hf (Fin.init q) (q (Fin.last (a + 2))) hq).differentiableAt)
  let zeroSection : Fin (a + 2 + 1) → MvPolynomial (Fin (a + 2)) ℝ :=
    Fin.snoc (fun j : Fin (a + 2) => MvPolynomial.X j) (MvPolynomial.C 0)
  have heval0 (x : Space (a + 2)) :
      (fun i => MvPolynomial.eval x (zeroSection i)) = Fin.snoc x 0 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [zeroSection]
  have h := globallySubanalyticOn_polynomial_preimage hder zeroSection
  simpa only [heval0, D, g, mem_setOf_eq, Fin.init_snoc, Fin.snoc_last,
    physicalAffineLine_zero, clockDerivative, physicalFieldDerivative, Set.setOf_mem_eq,
    zeroSection, Fin.snoc_last, MvPolynomial.eval_C] using h

#print axioms physicalAffineLine_analyticAt
#print axioms physicalFieldDerivative_definable

end Hilbert16.ScalarSubdivision
