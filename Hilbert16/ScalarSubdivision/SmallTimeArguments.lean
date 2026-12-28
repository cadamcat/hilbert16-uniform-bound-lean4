import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Open physical pieces where all pure-time arguments are small -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}

def timeArgumentWeight (P : ScalarIdentityPiece A) (b : Space a → ℝ) (r : ℚ)
    (x : Space (a + 2)) : ℝ :=
  |b (fun k => x (Fin.castAdd 2 k))| * Real.rpow (P.coordinate x).1 (r : ℝ)

theorem timeArgumentWeight_definable (P : ScalarIdentityPiece A)
    {B : Set (Space a)} {b : Space a → ℝ} (hb : GloballySubanalyticOn B b)
    (hbase : ∀ x ∈ P.region, (fun k => x (Fin.castAdd 2 k)) ∈ B) (r : ℚ) :
    GloballySubanalyticOn P.region (timeArgumentWeight P b r) := by
  have hb' := globallySubanalyticOn_polynomial_preimage hb
    (fun k => MvPolynomial.X (Fin.castAdd 2 k))
  simp only [MvPolynomial.eval_X] at hb'
  have hcoeff := globallySubanalyticOn_mono hb' P.region_definable hbase
  have ht : GloballySubanalyticOn P.region (fun x => (P.coordinate x).1) := by
    simpa using P.coordinate_definable 0
  exact globallySubanalyticOn_mul (globallySubanalyticOn_abs hcoeff)
    (globallySubanalyticOn_rpow_rat ht (fun x hx => (P.positive_clock x hx).le) r)

theorem timeArgumentWeight_continuous (P : ScalarIdentityPiece A)
    (b : Space a → ℝ) (r : ℚ) (p : Space a) :
    ContinuousOn (fun z : Plane => timeArgumentWeight P b r (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
  have ht : ContinuousOn
      (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).1)
      {z | Fin.append p (planeCoordinates z) ∈ P.region} :=
    fun z hz => (P.coordinate_analytic p z hz).continuousAt.fst.continuousWithinAt
  have hr := ht.rpow_const (p := (r : ℝ))
    (fun z hz => Or.inl (ne_of_gt (P.positive_clock _ hz)))
  simp only [timeArgumentWeight, Fin.append_left, Real.rpow_eq_pow]
  exact continuousOn_const.mul hr

def smallTimeArgumentsRegion (P : ScalarIdentityPiece A) (b : Fin N → Space a → ℝ)
    (r : Fin N → ℚ) (δ : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ ∀ j, timeArgumentWeight P (b j) (r j) x < δ}

theorem smallTimeArgumentsRegion_definable (P : ScalarIdentityPiece A)
    {B : Set (Space a)} {b : Fin N → Space a → ℝ} (hb : ∀ j, GloballySubanalyticOn B (b j))
    (hbase : ∀ x ∈ P.region, (fun k => x (Fin.castAdd 2 k)) ∈ B)
    (r : Fin N → ℚ) (δ : ℝ) : GloballySubanalytic (smallTimeArgumentsRegion P b r δ) := by
  have hδ : GloballySubanalyticOn P.region (fun _ => δ) := by
    simpa only [MvPolynomial.eval_C] using
      globallySubanalytic_polynomialGraphOn P.region_definable (MvPolynomial.C δ)
  have h := P.region_definable.inter (globallySubanalytic_forall_fin
    (fun j => {x | x ∈ P.region ∧ timeArgumentWeight P (b j) (r j) x < δ})
    (fun j => globallySubanalytic_lt (timeArgumentWeight_definable P (hb j) hbase (r j)) hδ))
  convert h using 1
  ext x
  simp only [smallTimeArgumentsRegion, mem_setOf_eq, mem_inter_iff]
  constructor
  · rintro ⟨hx, hs⟩
    exact ⟨hx, fun j => ⟨hx, hs j⟩⟩
  · rintro ⟨hx, hs⟩
    exact ⟨hx, fun j => (hs j).2⟩

theorem smallTimeArgumentsRegion_fiber_open (P : ScalarIdentityPiece A)
    (b : Fin N → Space a → ℝ) (r : Fin N → ℚ) (δ : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ smallTimeArgumentsRegion P b r δ} := by
  have hopen (j : Fin N) : IsOpen {z : Plane |
      Fin.append p (planeCoordinates z) ∈ P.region ∧
        timeArgumentWeight P (b j) (r j) (Fin.append p (planeCoordinates z)) < δ} :=
    (timeArgumentWeight_continuous P (b j) (r j) p).isOpen_inter_preimage
      (P.region_fiber_open p) isOpen_Iio
  have h := (P.region_fiber_open p).inter (isOpen_iInter_of_finite hopen)
  convert h using 1
  ext z
  simp only [smallTimeArgumentsRegion, mem_setOf_eq, mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨hz, hs⟩
    exact ⟨hz, fun j => ⟨hz, hs j⟩⟩
  · rintro ⟨hz, hs⟩
    exact ⟨hz, fun j => (hs j).2⟩

def smallTimeArgumentsPiece (P : ScalarIdentityPiece A)
    {B : Set (Space a)} {b : Fin N → Space a → ℝ} (hb : ∀ j, GloballySubanalyticOn B (b j))
    (hbase : ∀ x ∈ P.region, (fun k => x (Fin.castAdd 2 k)) ∈ B)
    (r : Fin N → ℚ) (δ : ℝ) : ScalarIdentityPiece A :=
  restrictScalarPiece P (smallTimeArgumentsRegion P b r δ) (fun _ hx => hx.1)
    (smallTimeArgumentsRegion_fiber_open P b r δ)
    (smallTimeArgumentsRegion_definable P hb hbase r δ)

#print axioms timeArgumentWeight_definable
#print axioms smallTimeArgumentsRegion_fiber_open
#print axioms smallTimeArgumentsPiece

end Hilbert16.ScalarSubdivision
