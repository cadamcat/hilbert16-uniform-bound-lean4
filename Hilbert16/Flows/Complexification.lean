import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import OAI.Geometry.SplitTangent.TensorVanishing
import Hilbert16.Challenge
/-!
# Complexification of polynomial maps

Real multivariate polynomials extend to complex analytic maps by extending their coefficients.
-/

noncomputable section

open Filter
open scoped Topology

namespace Hilbert16.Flows

universe u

variable {σ : Type u}

/-- Extend the coefficients of a real multivariate polynomial to the complex numbers. -/
def complexifyPolynomial (p : MvPolynomial σ ℝ) : MvPolynomial σ ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) p

/-- The complexified polynomial agrees with the original polynomial on real inputs. -/
theorem complexifyPolynomial_eval (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    MvPolynomial.eval (fun i => (x i : ℂ)) (complexifyPolynomial p) =
      (MvPolynomial.eval x p : ℂ) := by
  rw [complexifyPolynomial, MvPolynomial.eval_map]
  change MvPolynomial.eval₂ (algebraMap ℝ ℂ)
      ((algebraMap ℝ ℂ) ∘ x) p =
    algebraMap ℝ ℂ (MvPolynomial.eval x p)
  exact (MvPolynomial.eval₂_comp (algebraMap ℝ ℂ) x p).symm

/-- A complexified real polynomial is analytic at every complex point. -/
theorem complexifyPolynomial_analyticAt [Fintype σ] (p : MvPolynomial σ ℝ) (z : σ → ℂ) :
    AnalyticAt ℂ (fun x => MvPolynomial.eval x (complexifyPolynomial p)) z := by
  exact (AnalyticOnNhd.eval_mvPolynomial (p := complexifyPolynomial p)) z
    (Set.mem_univ z)

/-- Extend each coordinate of a real polynomial vector field to the complex numbers. -/
def complexifyPolynomialVector (p : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun i => MvPolynomial.eval z (complexifyPolynomial (p i))

/-- The complexified polynomial vector agrees with the real polynomial vector on real inputs. -/
theorem complexifyPolynomialVector_eval (p : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (x : Fin 2 → ℝ) :
    complexifyPolynomialVector p (fun i => (x i : ℂ)) =
      fun i => (MvPolynomial.eval x (p i) : ℂ) := by
  funext i
  exact complexifyPolynomial_eval (p i) x

/-- The complexification of a polynomial vector field is analytic in every coordinate. -/
theorem complexifyPolynomialVector_analyticAt
    (p : Fin 2 → MvPolynomial (Fin 2) ℝ) (z : Fin 2 → ℂ) :
    AnalyticAt ℂ (complexifyPolynomialVector p) z := by
  apply AnalyticAt.pi
  intro i
  exact complexifyPolynomial_analyticAt (p i) z

/-- The complex coordinate family associated to a point of the complex plane. -/
def complexPlaneCoordinates (z : ℂ × ℂ) : Fin 2 → ℂ :=
  fun i => if i = 0 then z.1 else z.2

/-- The real coordinate family used by the planar polynomial vector field. -/
def realPlaneCoordinates (z : _root_.Hilbert16.Plane) : Fin 2 → ℝ :=
  fun i => if i = 0 then z.1 else z.2

/-- Embed a real point of the plane into the complex plane. -/
def complexifyPlanePoint (z : _root_.Hilbert16.Plane) : ℂ × ℂ :=
  ((z.1 : ℂ), (z.2 : ℂ))

/-- Project a complex pair to its pair of real parts. -/
def complexPlaneToRealCLM : (ℂ × ℂ) →L[ℝ] _root_.Hilbert16.Plane :=
  Complex.reCLM.prodMap Complex.reCLM

/-- The complex time and initial displacement associated to a real time and initial point. -/
def complexFlowInput (x₀ : _root_.Hilbert16.Plane) (p : ℝ × _root_.Hilbert16.Plane) :
    ℂ × (ℂ × ℂ) :=
  ((p.1 : ℂ), complexifyPlanePoint p.2 - complexifyPlanePoint x₀)

/-- The real-coordinate projection of a complex local flow is analytic at its real base point. -/
theorem analyticAt_realPartOfComplexFlow
    (F : ℂ × (ℂ × ℂ) → ℂ × ℂ) (x₀ : _root_.Hilbert16.Plane)
    (hF : AnalyticAt ℂ F 0) :
    AnalyticAt ℝ (fun p : ℝ × _root_.Hilbert16.Plane =>
      complexPlaneToRealCLM (F (complexFlowInput x₀ p))) (0, x₀) := by
  have hfst : AnalyticAt ℝ (fun p : ℝ × _root_.Hilbert16.Plane => p.1) (0, x₀) :=
    analyticAt_fst
  have htime : AnalyticAt ℝ (fun p : ℝ × _root_.Hilbert16.Plane => (p.1 : ℂ)) (0, x₀) := by
    have hcast : AnalyticAt ℝ (fun t : ℝ => (t : ℂ)) 0 := by
      change AnalyticAt ℝ (fun t : ℝ => Complex.ofRealCLM t) 0
      exact Complex.ofRealCLM.analyticAt 0
    exact AnalyticAt.comp (g := fun t : ℝ => (t : ℂ))
      (f := fun p : ℝ × _root_.Hilbert16.Plane => p.1) (x := (0, x₀)) hcast hfst
  have hEmbed1 : AnalyticAt ℝ (fun z : _root_.Hilbert16.Plane => (z.1 : ℂ)) x₀ := by
    have hcast : AnalyticAt ℝ (fun t : ℝ => (t : ℂ)) x₀.1 := by
      change AnalyticAt ℝ (fun t : ℝ => Complex.ofRealCLM t) x₀.1
      exact Complex.ofRealCLM.analyticAt x₀.1
    exact AnalyticAt.comp (g := fun t : ℝ => (t : ℂ))
      (f := fun z : _root_.Hilbert16.Plane => z.1) (x := x₀) hcast analyticAt_fst
  have hEmbed2 : AnalyticAt ℝ (fun z : _root_.Hilbert16.Plane => (z.2 : ℂ)) x₀ := by
    have hcast : AnalyticAt ℝ (fun t : ℝ => (t : ℂ)) x₀.2 := by
      change AnalyticAt ℝ (fun t : ℝ => Complex.ofRealCLM t) x₀.2
      exact Complex.ofRealCLM.analyticAt x₀.2
    exact AnalyticAt.comp (g := fun t : ℝ => (t : ℂ))
      (f := fun z : _root_.Hilbert16.Plane => z.2) (x := x₀) hcast analyticAt_snd
  have hEmbed : AnalyticAt ℝ complexifyPlanePoint x₀ := by
    change AnalyticAt ℝ (fun z : _root_.Hilbert16.Plane =>
      ((z.1 : ℂ), (z.2 : ℂ))) x₀
    exact hEmbed1.prod hEmbed2
  have hdelta : AnalyticAt ℝ
      (fun z : _root_.Hilbert16.Plane => complexifyPlanePoint z - complexifyPlanePoint x₀)
      x₀ := by
    exact hEmbed.sub analyticAt_const
  have hdelta' : AnalyticAt ℝ
      (fun p : ℝ × _root_.Hilbert16.Plane =>
        complexifyPlanePoint p.2 - complexifyPlanePoint x₀) (0, x₀) :=
    AnalyticAt.comp (g := fun z : _root_.Hilbert16.Plane =>
      complexifyPlanePoint z - complexifyPlanePoint x₀)
      (f := fun p : ℝ × _root_.Hilbert16.Plane => p.2) (x := (0, x₀)) hdelta analyticAt_snd
  have hinput : AnalyticAt ℝ (complexFlowInput x₀) (0, x₀) := by
    change AnalyticAt ℝ
      (fun p : ℝ × _root_.Hilbert16.Plane =>
        ((p.1 : ℂ), complexifyPlanePoint p.2 - complexifyPlanePoint x₀)) (0, x₀)
    exact htime.prod hdelta'
  have hF0 : AnalyticAt ℝ F 0 := hF.restrictScalars
  have hinput0 : complexFlowInput x₀ (0, x₀) = (0 : ℂ × (ℂ × ℂ)) := by
    simp [complexFlowInput, complexifyPlanePoint]
  have hF' : AnalyticAt ℝ F (complexFlowInput x₀ (0, x₀)) := by
    rw [hinput0]
    exact hF0
  have hcomp : AnalyticAt ℝ
      (fun p : ℝ × _root_.Hilbert16.Plane => F (complexFlowInput x₀ p)) (0, x₀) :=
    AnalyticAt.comp (g := F) (f := complexFlowInput x₀) (x := (0, x₀)) hF' hinput
  exact AnalyticAt.comp (g := complexPlaneToRealCLM)
    (f := fun p : ℝ × _root_.Hilbert16.Plane => F (complexFlowInput x₀ p))
    (x := (0, x₀)) (complexPlaneToRealCLM.analyticAt _) hcomp

/-- A planar polynomial vector field extended to complex coordinates. -/
def complexifyPolynomialVectorField
    (V : _root_.Hilbert16.PolynomialVectorField) (z : ℂ × ℂ) : ℂ × ℂ :=
  (MvPolynomial.eval (complexPlaneCoordinates z) (complexifyPolynomial V.P),
    MvPolynomial.eval (complexPlaneCoordinates z) (complexifyPolynomial V.Q))

/-- The complex extension agrees with the real polynomial field on real points. -/
theorem complexifyPolynomialVectorField_real
    (V : _root_.Hilbert16.PolynomialVectorField) (z : _root_.Hilbert16.Plane) :
    complexifyPolynomialVectorField V ((z.1 : ℂ), (z.2 : ℂ)) =
      (((V.toFun z).1 : ℂ), ((V.toFun z).2 : ℂ)) := by
  have hcoords : complexPlaneCoordinates ((z.1 : ℂ), (z.2 : ℂ)) =
      fun i => (realPlaneCoordinates z i : ℂ) := by
    funext i
    by_cases hi : i = 0 <;> simp [complexPlaneCoordinates, realPlaneCoordinates, hi]
  change
    (MvPolynomial.eval (complexPlaneCoordinates ((z.1 : ℂ), (z.2 : ℂ)))
        (complexifyPolynomial V.P),
      MvPolynomial.eval (complexPlaneCoordinates ((z.1 : ℂ), (z.2 : ℂ)))
        (complexifyPolynomial V.Q)) =
      (((MvPolynomial.eval (realPlaneCoordinates z) V.P : ℝ) : ℂ),
        ((MvPolynomial.eval (realPlaneCoordinates z) V.Q : ℝ) : ℂ))
  rw [hcoords, complexifyPolynomial_eval, complexifyPolynomial_eval]

/-- The complexified planar polynomial vector field is analytic at every point. -/
theorem complexifyPolynomialVectorField_analyticAt
    (V : _root_.Hilbert16.PolynomialVectorField) (z : ℂ × ℂ) :
    AnalyticAt ℂ (complexifyPolynomialVectorField V) z := by
  have hcoords : AnalyticAt ℂ complexPlaneCoordinates z := by
    apply AnalyticAt.pi
    intro i
    by_cases hi : i = 0
    · simp [complexPlaneCoordinates, hi]
      exact analyticAt_fst
    · simp [complexPlaneCoordinates, hi]
      exact analyticAt_snd
  have hP : AnalyticAt ℂ
      (fun y : Fin 2 → ℂ => MvPolynomial.eval y (complexifyPolynomial V.P))
      (complexPlaneCoordinates z) :=
    complexifyPolynomial_analyticAt V.P (complexPlaneCoordinates z)
  have hQ : AnalyticAt ℂ
      (fun y : Fin 2 → ℂ => MvPolynomial.eval y (complexifyPolynomial V.Q))
      (complexPlaneCoordinates z) :=
    complexifyPolynomial_analyticAt V.Q (complexPlaneCoordinates z)
  have hP' : AnalyticAt ℂ
      (fun w : ℂ × ℂ => MvPolynomial.eval (complexPlaneCoordinates w)
        (complexifyPolynomial V.P)) z :=
    AnalyticAt.comp (g := fun y : Fin 2 → ℂ =>
      MvPolynomial.eval y (complexifyPolynomial V.P))
      (f := complexPlaneCoordinates) (x := z) hP hcoords
  have hQ' : AnalyticAt ℂ
      (fun w : ℂ × ℂ => MvPolynomial.eval (complexPlaneCoordinates w)
        (complexifyPolynomial V.Q)) z :=
    AnalyticAt.comp (g := fun y : Fin 2 → ℂ =>
      MvPolynomial.eval y (complexifyPolynomial V.Q))
      (f := complexPlaneCoordinates) (x := z) hQ hcoords
  change AnalyticAt ℂ
    (fun w : ℂ × ℂ =>
      (MvPolynomial.eval (complexPlaneCoordinates w) (complexifyPolynomial V.P),
       MvPolynomial.eval (complexPlaneCoordinates w) (complexifyPolynomial V.Q))) z
  exact hP'.prod hQ'

private theorem complexifyPolynomial_eval_conj
    (p : MvPolynomial (Fin 2) ℝ) (z : Fin 2 → ℂ) :
    MvPolynomial.eval (fun i => star (z i)) (complexifyPolynomial p) =
      star (MvPolynomial.eval z (complexifyPolynomial p)) := by
  simp only [complexifyPolynomial, MvPolynomial.eval_map]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [MvPolynomial.eval₂_add, star_add, hp, hq]
  | mul_X p i hp =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, star_mul, hp]
      exact mul_comm _ _

/-- Complex conjugation of the input conjugates the value of the complexified real field. -/
theorem complexifyPolynomialVectorField_conj
    (V : _root_.Hilbert16.PolynomialVectorField) (z : ℂ × ℂ) :
    complexifyPolynomialVectorField V (star z.1, star z.2) =
      (star (complexifyPolynomialVectorField V z).1,
       star (complexifyPolynomialVectorField V z).2) := by
  have hcoords : complexPlaneCoordinates (star z.1, star z.2) =
      fun i => star (complexPlaneCoordinates z i) := by
    funext i
    by_cases hi : i = 0 <;> simp [complexPlaneCoordinates, hi]
  change
    (MvPolynomial.eval (complexPlaneCoordinates (star z.1, star z.2))
        (complexifyPolynomial V.P),
      MvPolynomial.eval (complexPlaneCoordinates (star z.1, star z.2))
        (complexifyPolynomial V.Q)) =
      (star (MvPolynomial.eval (complexPlaneCoordinates z) (complexifyPolynomial V.P)),
       star (MvPolynomial.eval (complexPlaneCoordinates z) (complexifyPolynomial V.Q)))
  rw [hcoords, complexifyPolynomial_eval_conj, complexifyPolynomial_eval_conj]

/-- A complex polynomial vector field has a jointly analytic local flow in time and initial
displacement near every base point. -/
theorem PolynomialVectorField.exists_analytic_complex_flow
    (V : _root_.Hilbert16.PolynomialVectorField) (x₀ : ℂ × ℂ) :
    ∃ F : ℂ × (ℂ × ℂ) → ℂ × ℂ, AnalyticAt ℂ F 0 ∧ F 0 = x₀ ∧
      (∀ᶠ x in 𝓝 (0 : ℂ × ℂ), F (0, x) = x₀ + x) ∧
      (∀ᶠ a in 𝓝 (0 : ℂ × (ℂ × ℂ)),
        HasDerivAt (fun t : ℂ => F (t, a.2))
          (complexifyPolynomialVectorField V (F a)) a.1) := by
  exact OAI.HolomorphicFlow.exists_analytic_flow
    (f := complexifyPolynomialVectorField V) (x₀ := x₀)
    (complexifyPolynomialVectorField_analyticAt V x₀)

end Hilbert16.Flows
