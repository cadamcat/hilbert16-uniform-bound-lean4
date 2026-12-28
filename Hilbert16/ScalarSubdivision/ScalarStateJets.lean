import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.RealHolomorphicJets
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
/-! # Definable state jets on actual scalar coordinate domains -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Filter Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)
open scoped Topology

def lastCoordinateJet {n : ℕ} (f : Space (n + 1) → ℝ) (k : ℕ)
    (x : Space (n + 1)) : ℝ :=
  iteratedDeriv k (fun t => f (Fin.snoc (Fin.init x) t)) (x (Fin.last n))

theorem lastCoordinateJet_succ {n : ℕ} (f : Space (n + 1) → ℝ) (k : ℕ) :
    lastCoordinateJet f (k + 1) = clockDerivative (lastCoordinateJet f k) := by
  funext x
  simp only [lastCoordinateJet, clockDerivative, Fin.init_snoc, Fin.snoc_last,
    iteratedDeriv_succ]

theorem globallySubanalyticOn_lastCoordinateJet {n : ℕ} {U : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (hf : GloballySubanalyticOn U f)
    (hopen : ∀ p : Space n, IsOpen {t : ℝ | Fin.snoc p t ∈ U})
    (hdiff : ∀ k : ℕ, ∀ x ∈ U, DifferentiableAt ℝ
      (fun t => lastCoordinateJet f k (Fin.snoc (Fin.init x) t)) (x (Fin.last n))) :
    ∀ k : ℕ, GloballySubanalyticOn U (lastCoordinateJet f k) := by
  intro k
  induction k with
  | zero =>
    have heq : lastCoordinateJet f 0 = f := by
      funext x
      simp only [lastCoordinateJet, iteratedDeriv_zero, Fin.snoc_init_self]
    rwa [heq]
  | succ k ih =>
    rw [lastCoordinateJet_succ]
    exact globallySubanalyticOn_clockDerivative ih hopen (hdiff k)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem scalarStateTuple_eq (p : Space a) (τ u : ℝ) :
    Fin.append p (planeCoordinates (τ, u)) = Fin.snoc (Fin.snoc p τ) u := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [Fin.snoc]
    exact congrArg p (Fin.ext rfl)
  · fin_cases k <;> simp [planeCoordinates, Fin.snoc]

theorem scalarCoordinateDomain_state_fiber_open (P : ScalarIdentityPiece A)
    (q : Space (a + 1)) :
    IsOpen {t : ℝ | Fin.snoc q t ∈ scalarCoordinateDomain P} := by
  have h := (scalarCoordinateDomain_fiber_open P (Fin.init q)).preimage
    (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ => (q (Fin.last a), t)))
  change IsOpen {t : ℝ | Fin.append (Fin.init q)
    (planeCoordinates (q (Fin.last a), t)) ∈ scalarCoordinateDomain P} at h
  simpa only [scalarStateTuple_eq, Fin.snoc_init_self] using h

theorem UniformBoxForm.extension_eq_coordinateValue (P : ScalarIdentityPiece A)
    (B : UniformBoxForm P) (p : Space a) (τ t : ℝ)
    (ht : Fin.snoc (Fin.snoc p τ) t ∈ scalarCoordinateDomain P) :
    (B.extension p τ (t : ℂ)).re =
      scalarCoordinateValue P (Fin.snoc (Fin.snoc p τ) t) := by
  have ht' : Fin.append p (planeCoordinates (τ, t)) ∈ scalarCoordinateDomain P := by
    rwa [scalarStateTuple_eq]
  obtain ⟨z, hz, hcoordinate⟩ := (scalarCoordinateDomain_mem_iff P p (τ, t)).mp ht'
  have hactual := B.actual (Fin.append p (planeCoordinates z)) hz
  simp only [Fin.append_left, hcoordinate] at hactual
  have hvalue : scalarCoordinateValue P (Fin.snoc (Fin.snoc p τ) t) = P.scalar p (τ, t) := by
    rw [← scalarStateTuple_eq]
    simp [scalarCoordinateValue, planeCoordinates]
  rw [hvalue, hactual]
  rfl

theorem UniformBoxForm.extension_eq_coordinateValue_near (P : ScalarIdentityPiece A)
    (B : UniformBoxForm P) {y : Space (a + 2)} (hy : y ∈ scalarCoordinateDomain P) :
    (fun t : ℝ => scalarCoordinateValue P (Fin.snoc (Fin.init y) t)) =ᶠ[
      𝓝 (y (Fin.last (a + 1)))]
      (fun t : ℝ => (B.extension (Fin.init (Fin.init y))
        ((Fin.init y) (Fin.last a)) (t : ℂ)).re) := by
  have hy' : Fin.snoc (Fin.init y) (y (Fin.last (a + 1))) ∈ scalarCoordinateDomain P := by
    simpa only [Fin.snoc_init_self] using hy
  filter_upwards [(scalarCoordinateDomain_state_fiber_open P (Fin.init y)).mem_nhds hy'] with t ht
  simpa only [Fin.snoc_init_self] using
    (UniformBoxForm.extension_eq_coordinateValue P B (Fin.init (Fin.init y))
      ((Fin.init y) (Fin.last a)) t (by simpa only [Fin.snoc_init_self] using ht)).symm

def scalarStateJet (P : ScalarIdentityPiece A) (k : ℕ) : Space (a + 2) → ℝ :=
  lastCoordinateJet (scalarCoordinateValue P) k

/-- All state jets of an arbitrary actual box are definable on the original
coordinate image. Source: 09-subdivision.tex:355–363,407–419. -/
theorem scalarStateJet_definable (P : ScalarIdentityPiece A) (B : UniformBoxForm P) (k : ℕ) :
    GloballySubanalyticOn (scalarCoordinateDomain P) (scalarStateJet P k) := by
  apply globallySubanalyticOn_lastCoordinateJet (scalarCoordinateValue_definable P)
    (scalarCoordinateDomain_state_fiber_open P)
  intro j y hy
  have heq := UniformBoxForm.extension_eq_coordinateValue_near P B hy
  have hbound : |y (Fin.last (a + 1))| < 2 * B.radius := by
    obtain ⟨x, hx, rfl⟩ := hy
    have hstate : scalarCoordinateTuple P x (Fin.last (a + 1)) = (P.coordinate x).2 := by
      change Fin.append _ (planeCoordinates (P.coordinate x)) (Fin.natAdd a 1) = _
      simp only [Fin.append_right, planeCoordinates]
      rfl
    rw [hstate]
    linarith [(B.estimates x hx).1, B.radius_positive]
  have hd := (holomorphic_jet_hasDerivAt
    (B.analytic (Fin.init (Fin.init y)) ((Fin.init y) (Fin.last a))) j
    (show (y (Fin.last (a + 1)) : ℂ) ∈ Metric.ball 0 (2 * B.radius) by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hbound)).real_of_complex
  have hreal : iteratedDeriv j
      (fun t : ℝ => (B.extension (Fin.init (Fin.init y))
        ((Fin.init y) (Fin.last a)) (t : ℂ)).re) =ᶠ[𝓝 (y (Fin.last (a + 1)))]
      (fun t : ℝ => (iteratedDeriv j (B.extension (Fin.init (Fin.init y))
        ((Fin.init y) (Fin.last a))) (t : ℂ)).re) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hbound)] with t ht
    exact real_iteratedDeriv_eq_complex_re (B.analytic _ _) j t (abs_lt.mpr ht)
  have hlocal := (heq.iteratedDeriv j).trans hreal
  simpa only [lastCoordinateJet, Fin.init_snoc, Fin.snoc_last] using
    hd.differentiableAt.congr_of_eventuallyEq hlocal

#print axioms globallySubanalyticOn_lastCoordinateJet
#print axioms scalarCoordinateDomain_state_fiber_open
#print axioms UniformBoxForm.extension_eq_coordinateValue_near
#print axioms scalarStateJet_definable

end Hilbert16.ScalarSubdivision
