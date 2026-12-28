import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ContactBins
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PreparedClock
/-! # Actual scalar charts on relative contact-clock bins -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def contactBinRegion (P : ScalarIdentityPiece A) (B : Set (Space a))
    (c : Space a → ℝ) (η : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ (fun i => x (Fin.castAdd 2 i)) ∈ B ∧
    c (fun i => x (Fin.castAdd 2 i)) < (P.coordinate x).1 ∧
      (P.coordinate x).1 < (1 + η) * c (fun i => x (Fin.castAdd 2 i))}

def contactClockDomain (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {c : Space a → ℝ} (hc : GloballySubanalyticOn B c) (η : ℝ) :
    ClockChangeDomain P c 1 := by
  let U : Set (Space (a + 2)) :=
    {x | x ∈ P.region ∧ (fun i => x (Fin.castAdd 2 i)) ∈ B}
  have hB := globallySubanalyticOn_domain hc
  have hbase := hB.polynomialPreimage (fun i => MvPolynomial.X (Fin.castAdd 2 i))
  simp only [MvPolynomial.eval_X] at hbase
  have hU : GloballySubanalytic U := P.region_definable.inter hbase
  have hc' := globallySubanalyticOn_polynomial_preimage hc
    (fun i => MvPolynomial.X (Fin.castAdd 2 i))
  simp only [MvPolynomial.eval_X] at hc'
  have hcenter : GloballySubanalyticOn U (fun x => c (fun i => x (Fin.castAdd 2 i))) :=
    globallySubanalyticOn_mono hc' hU (fun _ hx => hx.2)
  have ht : GloballySubanalyticOn U (fun x => (P.coordinate x).1) := by
    simpa using globallySubanalyticOn_mono (P.coordinate_definable 0) hU (fun _ hx => hx.1)
  have hcut := (GloballySubanalytic.polynomial
    (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)).inter
      (GloballySubanalytic.polynomial
        (MvPolynomial.C (1 + η) * MvPolynomial.X 1 - MvPolynomial.X 0))
  have hreg : GloballySubanalytic (contactBinRegion P B c η) := by
    have h := globallySubanalytic_definable_preimage hU
      ![(fun x => (P.coordinate x).1), (fun x => c (fun i => x (Fin.castAdd 2 i)))]
      (fun j => by fin_cases j <;> assumption) hcut
    convert h using 1
    ext x
    simp only [contactBinRegion, U, mem_setOf_eq, mem_inter_iff,
      map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      sub_pos, and_assoc]
  refine {
    region := contactBinRegion P B c η
    subset := fun _ hx => hx.1
    definable := hreg
    fiber_open := ?_
    center_definable := globallySubanalyticOn_mono hcenter hreg (fun _ hx => ⟨hx.1, hx.2.1⟩)
    positive_clock := fun x hx => by simpa only [one_mul, sub_pos] using hx.2.2.1 }
  intro p
  by_cases hp : p ∈ B
  · have hcont : ContinuousOn
        (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).1)
        {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} :=
      fun z hz => (P.coordinate_analytic p z hz).continuousAt.fst.continuousWithinAt
    have hopen := hcont.isOpen_inter_preimage (P.region_fiber_open p)
      (isOpen_Ioo : IsOpen (Ioo (c p) ((1 + η) * c p)))
    convert hopen using 1
    ext z
    simp only [contactBinRegion, mem_setOf_eq, Fin.append_left, hp, true_and,
      mem_inter_iff, mem_preimage, mem_Ioo, and_assoc]
  · convert (isOpen_empty : IsOpen (∅ : Set Plane)) using 1
    ext z
    simp only [contactBinRegion, mem_setOf_eq, Fin.append_left, hp, false_and, and_false,
      mem_empty_iff_false]

def contactClockPiece (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {c : Space a → ℝ} (hc : GloballySubanalyticOn B c) (η : ℝ) : ScalarIdentityPiece A :=
  clockChangePiece P c (Or.inl rfl) (contactClockDomain P hc η)

theorem contactClockPiece_small_argument (P : ScalarIdentityPiece A)
    {B : Set (Space a)} {c : Space a → ℝ} (hc : GloballySubanalyticOn B c)
    (hcpos : ∀ p ∈ B, 0 < c p) (η : ℝ) (x : Space (a + 2))
    (hx : x ∈ contactBinRegion P B c η) :
    0 < ((contactClockPiece P hc η).coordinate x).1 /
      c (fun i => x (Fin.castAdd 2 i)) ∧
      ((contactClockPiece P hc η).coordinate x).1 /
        c (fun i => x (Fin.castAdd 2 i)) < η := by
  have hp := hcpos _ hx.2.1
  simp only [contactClockPiece, clockChangePiece, clockChangeCoordinate, signedClock, one_mul]
  exact ⟨div_pos (sub_pos.mpr hx.2.2.1) hp, (div_lt_iff₀ hp).mpr (by
    have h := hx.2.2.2
    nlinarith)⟩

theorem contactClockPiece_power (P : ScalarIdentityPiece A)
    {B : Set (Space a)} {c : Space a → ℝ} (hc : GloballySubanalyticOn B c)
    (hcpos : ∀ p ∈ B, 0 < c p) (η : ℝ) (x : Space (a + 2))
    (hx : x ∈ contactBinRegion P B c η) (amplitude r : ℝ) :
    let baseline := c (fun i => x (Fin.castAdd 2 i))
    let θ := ((contactClockPiece P hc η).coordinate x).1
    θ / (P.coordinate x).1 * (amplitude * Real.rpow (P.coordinate x).1 r) =
      amplitude * Real.rpow baseline (r - 1) * θ * Real.rpow (1 + θ / baseline) (r - 1) := by
  let baseline := c (fun i => x (Fin.castAdd 2 i))
  have hbase : 0 < baseline := hcpos _ hx.2.1
  have hθ : 0 < (P.coordinate x).1 - baseline := sub_pos.mpr hx.2.2.1
  have h := contact_power_identity hbase hθ amplitude r
  simpa only [add_sub_cancel, contactClockPiece, clockChangePiece, clockChangeCoordinate,
    signedClock, one_mul] using h

#print axioms contactClockPiece
#print axioms contactClockPiece_small_argument
#print axioms contactClockPiece_power

end Hilbert16.ScalarSubdivision
