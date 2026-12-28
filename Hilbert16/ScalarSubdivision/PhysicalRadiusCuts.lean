import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Open far and comparable radius cuts in physical scalar charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a R : ℕ} {A : PolynomialFieldFamily d a}

structure PhysicalRadiusFamily (P : ScalarIdentityPiece A) (R : ℕ) where
  value : Fin R → Space (a + 2) → ℝ
  definable : ∀ r, GloballySubanalyticOn P.region (value r)
  continuous : ∀ r p, ContinuousOn (fun z : Plane => value r (Fin.append p (planeCoordinates z)))
    {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region}
  nonnegative : ∀ r x, x ∈ P.region → 0 ≤ value r x

theorem globallySubanalyticOn_const_mul {n : ℕ} {B : Set (Space n)}
    {f : Space n → ℝ} (hf : GloballySubanalyticOn B f) (c : ℝ) :
    GloballySubanalyticOn B (fun x => c * f x) := by
  have h := globallySubanalyticOn_polynomial_operation (globallySubanalyticOn_domain hf)
    (fun _ : Fin 1 => f) (fun _ => hf) (MvPolynomial.C c * MvPolynomial.X 0)
  simpa only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] using h

theorem scalarComparison_fiber_open (P : ScalarIdentityPiece A)
    (f g : Space (a + 2) → ℝ)
    (hf : ∀ p, ContinuousOn (fun z : Plane => f (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region})
    (hg : ∀ p, ContinuousOn (fun z : Plane => g (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region}) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region ∧
      f (Fin.append p (planeCoordinates z)) < g (Fin.append p (planeCoordinates z))} := by
  have h := ((hg p).sub (hf p)).isOpen_inter_preimage (P.region_fiber_open p)
    (isOpen_Ioi : IsOpen (Ioi (0 : ℝ)))
  convert h using 1
  ext z
  simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ioi, Pi.sub_apply, sub_pos]

def radiusFarCondition (H u s : ℝ) : Bool → Prop
  | false => H * u < s
  | true => H * s < u

def farRadiusRegion (P : ScalarIdentityPiece A) (s : PhysicalRadiusFamily P R)
    (H : ℝ) (b : Fin R → Bool) : Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ ∀ r, radiusFarCondition H (P.coordinate x).2 (s.value r x) (b r)}

def comparableRadiusRegion (P : ScalarIdentityPiece A) (s : PhysicalRadiusFamily P R)
    (H : ℝ) (r : Fin R) : Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ s.value r x < (2 * H) * (P.coordinate x).2 ∧
    (P.coordinate x).2 < (2 * H) * s.value r x}

theorem farRadiusRegion_definable (P : ScalarIdentityPiece A) (s : PhysicalRadiusFamily P R)
    (H : ℝ) (b : Fin R → Bool) : GloballySubanalytic (farRadiusRegion P s H b) := by
  have hstate : GloballySubanalyticOn P.region (fun x => (P.coordinate x).2) := by
    simpa using P.coordinate_definable 1
  let C (r : Fin R) : Set (Space (a + 2)) :=
    {x | x ∈ P.region ∧ radiusFarCondition H (P.coordinate x).2 (s.value r x) (b r)}
  have hC (r : Fin R) : GloballySubanalytic (C r) := by
    dsimp only [C]
    cases hb : b r
    · exact globallySubanalytic_lt (globallySubanalyticOn_const_mul hstate H) (s.definable r)
    · exact globallySubanalytic_lt (globallySubanalyticOn_const_mul (s.definable r) H) hstate
  have h := P.region_definable.inter (globallySubanalytic_forall_fin C hC)
  convert h using 1
  ext x
  change (x ∈ P.region ∧ ∀ r, radiusFarCondition H (P.coordinate x).2 (s.value r x) (b r)) ↔
    x ∈ P.region ∧ ∀ r, x ∈ P.region ∧
      radiusFarCondition H (P.coordinate x).2 (s.value r x) (b r)
  exact ⟨fun hx => ⟨hx.1, fun r => ⟨hx.1, hx.2 r⟩⟩,
    fun hx => ⟨hx.1, fun r => (hx.2 r).2⟩⟩

theorem farRadiusRegion_fiber_open (P : ScalarIdentityPiece A) (s : PhysicalRadiusFamily P R)
    (H : ℝ) (b : Fin R → Bool) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ farRadiusRegion P s H b} := by
  have hstate (p : Space a) : ContinuousOn
      (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).2)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} :=
    fun z hz => (P.coordinate_analytic p z hz).continuousAt.snd.continuousWithinAt
  let C (r : Fin R) : Set Plane := {z | Fin.append p (planeCoordinates z) ∈ P.region ∧
    radiusFarCondition H (P.coordinate (Fin.append p (planeCoordinates z))).2
      (s.value r (Fin.append p (planeCoordinates z))) (b r)}
  have hC (r : Fin R) : IsOpen (C r) := by
    dsimp only [C]
    cases hb : b r
    · exact scalarComparison_fiber_open P (fun x => H * (P.coordinate x).2) (s.value r)
        (fun p => continuousOn_const.mul (hstate p))
        (s.continuous r) p
    · exact scalarComparison_fiber_open P (fun x => H * s.value r x) (fun x => (P.coordinate x).2)
        (fun p => continuousOn_const.mul (s.continuous r p))
        hstate p
  have h := (P.region_fiber_open p).inter (isOpen_iInter_of_finite hC)
  convert h using 1
  ext z
  simp only [farRadiusRegion, mem_setOf_eq, mem_inter_iff, mem_iInter]
  exact ⟨fun hz => ⟨hz.1, fun r => ⟨hz.1, hz.2 r⟩⟩,
    fun hz => ⟨hz.1, fun r => (hz.2 r).2⟩⟩

theorem comparableRadiusRegion_definable (P : ScalarIdentityPiece A)
    (s : PhysicalRadiusFamily P R) (H : ℝ) (r : Fin R) :
    GloballySubanalytic (comparableRadiusRegion P s H r) := by
  have hstate : GloballySubanalyticOn P.region (fun x => (P.coordinate x).2) := by
    simpa using P.coordinate_definable 1
  have h := (globallySubanalytic_lt (s.definable r)
    (globallySubanalyticOn_const_mul hstate (2 * H))).inter
      (globallySubanalytic_lt hstate (globallySubanalyticOn_const_mul (s.definable r) (2 * H)))
  convert h using 1
  ext x
  simp only [comparableRadiusRegion, mem_setOf_eq, mem_inter_iff]
  tauto

theorem comparableRadiusRegion_fiber_open (P : ScalarIdentityPiece A)
    (s : PhysicalRadiusFamily P R) (H : ℝ) (r : Fin R) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ comparableRadiusRegion P s H r} := by
  have hstate (p : Space a) : ContinuousOn
      (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).2)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} :=
    fun z hz => (P.coordinate_analytic p z hz).continuousAt.snd.continuousWithinAt
  have hl := scalarComparison_fiber_open P (s.value r) (fun x => (2 * H) * (P.coordinate x).2)
    (s.continuous r)
    (fun p => continuousOn_const.mul (hstate p)) p
  have hu := scalarComparison_fiber_open P (fun x => (P.coordinate x).2)
    (fun x => (2 * H) * s.value r x) hstate
    (fun p => continuousOn_const.mul (s.continuous r p)) p
  have h := hl.inter hu
  convert h using 1
  ext z
  simp only [comparableRadiusRegion, mem_setOf_eq, mem_inter_iff]
  tauto

/-- Overlapping comparable cuts retain equality points in actual open
pieces while preserving the far alternatives for every radius.
Source: 09-subdivision.tex:213–280. -/
theorem radiusRegions_cover (P : ScalarIdentityPiece A) (s : PhysicalRadiusFamily P R)
    {H : ℝ} (hH : 0 < H) (x : Space (a + 2)) (hx : x ∈ P.region)
    (hu : 0 < (P.coordinate x).2) :
    (∃ b : Fin R → Bool, x ∈ farRadiusRegion P s H b) ∨
      ∃ r : Fin R, x ∈ comparableRadiusRegion P s H r := by
  classical
  by_cases hfar : ∀ r, H * s.value r x < (P.coordinate x).2 ∨
      H * (P.coordinate x).2 < s.value r x
  · left
    let b (r : Fin R) : Bool := decide (H * s.value r x < (P.coordinate x).2)
    refine ⟨b, hx, fun r => ?_⟩
    by_cases h : H * s.value r x < (P.coordinate x).2
    · simpa only [b, h, decide_true, radiusFarCondition] using h
    · simpa only [b, h, decide_false, radiusFarCondition] using (hfar r).resolve_left h
  · right
    push_neg at hfar
    obtain ⟨r, hr, hs⟩ := hfar
    have hHs : 0 < H * s.value r x := hu.trans_le hr
    have hHu : 0 < H * (P.coordinate x).2 := mul_pos hH hu
    exact ⟨r, hx, by nlinarith, by nlinarith⟩

theorem comparableRadiusRegion_ratio (P : ScalarIdentityPiece A) (s : PhysicalRadiusFamily P R)
    {H : ℝ} (hH : 0 < H) (r : Fin R) (x : Space (a + 2))
    (hx : x ∈ comparableRadiusRegion P s H r) (hu : 0 < (P.coordinate x).2) :
    0 < s.value r x ∧ (2 * H)⁻¹ < (P.coordinate x).2 / s.value r x ∧
      (P.coordinate x).2 / s.value r x < 2 * H := by
  have h2H : 0 < 2 * H := by positivity
  have hs : 0 < s.value r x := (mul_pos_iff_of_pos_left h2H).mp (hu.trans hx.2.2)
  refine ⟨hs, ?_, (div_lt_iff₀ hs).mpr hx.2.2⟩
  rw [← one_div]
  apply (div_lt_div_iff₀ h2H hs).mpr
  nlinarith [hx.2.1]

#print axioms farRadiusRegion_definable
#print axioms farRadiusRegion_fiber_open
#print axioms radiusRegions_cover
#print axioms comparableRadiusRegion_ratio

end Hilbert16.ScalarSubdivision
