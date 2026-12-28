import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FarNumerator
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Open physical pieces with a fixed dominant numerator term -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}

structure PhysicalNumeratorFamily (P : ScalarIdentityPiece A) (N : ℕ) where
  coefficient : Fin (N + 1) → Space (a + 2) → ℝ
  definable : ∀ l, GloballySubanalyticOn P.region (coefficient l)
  continuous : ∀ l p,
    ContinuousOn (fun z : Plane => coefficient l (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region}

def PhysicalNumeratorFamily.weight {P : ScalarIdentityPiece A}
    (c : PhysicalNumeratorFamily P N) (l : Fin (N + 1)) (x : Space (a + 2)) : ℝ :=
  numeratorTerm (fun k => c.coefficient k x) (P.coordinate x).2 l

theorem PhysicalNumeratorFamily.weight_definable {P : ScalarIdentityPiece A}
    (c : PhysicalNumeratorFamily P N) (l : Fin (N + 1)) :
    GloballySubanalyticOn P.region (c.weight l) := by
  have hs : GloballySubanalyticOn P.region (fun x => (P.coordinate x).2) := by
    simpa using P.coordinate_definable 1
  have hp := globallySubanalyticOn_polynomial_operation P.region_definable
    (fun _ : Fin 1 => fun x => (P.coordinate x).2) (fun _ => hs)
    (MvPolynomial.X 0 ^ l.val)
  simp only [map_pow, MvPolynomial.eval_X] at hp
  exact globallySubanalyticOn_mul (globallySubanalyticOn_abs (c.definable l)) hp

theorem PhysicalNumeratorFamily.weight_continuous {P : ScalarIdentityPiece A}
    (c : PhysicalNumeratorFamily P N) (l : Fin (N + 1)) (p : Space a) :
    ContinuousOn (fun z : Plane => c.weight l (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} := by
  have hs : ContinuousOn
      (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).2)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} :=
    fun z hz => (P.coordinate_analytic p z hz).continuousAt.snd.continuousWithinAt
  exact (c.continuous l p).abs.mul (hs.pow l.val)

def dominantNumeratorRegion (P : ScalarIdentityPiece A) (c : PhysicalNumeratorFamily P N)
    (δ : ℝ) (r : Fin (N + 1)) : Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ 0 < c.weight r x ∧
    ∀ l, l ≠ r → c.weight l x < δ * c.weight r x}

theorem dominantNumeratorRegion_definable (P : ScalarIdentityPiece A)
    (c : PhysicalNumeratorFamily P N) (δ : ℝ) (r : Fin (N + 1)) :
    GloballySubanalytic (dominantNumeratorRegion P c δ r) := by
  classical
  have hz : GloballySubanalyticOn P.region (fun _ => (0 : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn P.region_definable (MvPolynomial.C 0)
  let C (l : Fin (N + 1)) : Set (Space (a + 2)) :=
    if l = r then P.region else {x | x ∈ P.region ∧ c.weight l x < δ * c.weight r x}
  have hC (l : Fin (N + 1)) : GloballySubanalytic (C l) := by
    dsimp only [C]
    split
    · exact P.region_definable
    · exact globallySubanalytic_lt (c.weight_definable l)
        (globallySubanalyticOn_const_mul (c.weight_definable r) δ)
  have h := (globallySubanalytic_lt hz (c.weight_definable r)).inter
    (globallySubanalytic_forall_fin C hC)
  convert h using 1
  ext x
  simp only [dominantNumeratorRegion, mem_setOf_eq, mem_inter_iff, C]
  constructor
  · rintro ⟨hx, hr, hl⟩
    exact ⟨⟨hx, hr⟩, fun l => by by_cases h : l = r <;> simp [h, hx, hl]⟩
  · rintro ⟨⟨hx, hr⟩, hl⟩
    exact ⟨hx, hr, fun l h => (by simpa only [if_neg h, mem_setOf_eq] using hl l :
      x ∈ P.region ∧ c.weight l x < δ * c.weight r x).2⟩

theorem dominantNumeratorRegion_fiber_open (P : ScalarIdentityPiece A)
    (c : PhysicalNumeratorFamily P N) (δ : ℝ) (r : Fin (N + 1)) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ dominantNumeratorRegion P c δ r} := by
  classical
  let C (l : Fin (N + 1)) : Set Plane := if l = r then
    {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} else
    {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region ∧
      c.weight l (Fin.append p (planeCoordinates z)) <
        δ * c.weight r (Fin.append p (planeCoordinates z))}
  have hC (l : Fin (N + 1)) : IsOpen (C l) := by
    dsimp only [C]
    split
    · exact P.region_fiber_open p
    · exact scalarComparison_fiber_open P (c.weight l) (fun x => δ * c.weight r x)
        (c.weight_continuous l) (fun q => continuousOn_const.mul (c.weight_continuous r q)) p
  have h := (scalarComparison_fiber_open P (fun _ => 0) (c.weight r)
    (fun _ => continuousOn_const) (c.weight_continuous r) p).inter
      (isOpen_iInter_of_finite hC)
  convert h using 1
  ext z
  simp only [dominantNumeratorRegion, mem_setOf_eq, mem_inter_iff, mem_iInter, C]
  constructor
  · rintro ⟨hz, hr, hl⟩
    exact ⟨⟨hz, hr⟩, fun l => by by_cases h : l = r <;> simp [h, hz, hl]⟩
  · rintro ⟨⟨hz, hr⟩, hl⟩
    exact ⟨hz, hr, fun l h => (by simpa only [if_neg h, mem_setOf_eq] using hl l :
      Fin.append p (planeCoordinates z) ∈ P.region ∧
        c.weight l (Fin.append p (planeCoordinates z)) <
          δ * c.weight r (Fin.append p (planeCoordinates z))).2⟩

def dominantNumeratorPiece (P : ScalarIdentityPiece A) (c : PhysicalNumeratorFamily P N)
    (δ : ℝ) (r : Fin (N + 1)) : ScalarIdentityPiece A :=
  restrictScalarPiece P (dominantNumeratorRegion P c δ r) (fun _ hx => hx.1)
    (dominantNumeratorRegion_fiber_open P c δ r) (dominantNumeratorRegion_definable P c δ r)

theorem dominantNumeratorPiece_ratios (P : ScalarIdentityPiece A)
    (c : PhysicalNumeratorFamily P N) (δ : ℝ) (r : Fin (N + 1))
    (x : Space (a + 2)) (hx : x ∈ (dominantNumeratorPiece P c δ r).region) :
    c.coefficient r x ≠ 0 ∧ ∀ l, l ≠ r → c.weight l x / c.weight r x < δ := by
  refine ⟨?_, fun l hl => (div_lt_iff₀ hx.2.1).mpr (hx.2.2 l hl)⟩
  intro hz
  have h := hx.2.1
  simp only [PhysicalNumeratorFamily.weight, numeratorTerm, hz, abs_zero, zero_mul] at h
  exact lt_irrefl 0 h

theorem dominantNumeratorRegion_disjoint (P : ScalarIdentityPiece A)
    (c : PhysicalNumeratorFamily P N) {δ : ℝ} (hδ : δ < 1)
    {l r : Fin (N + 1)} (hlr : l ≠ r) :
    Disjoint (dominantNumeratorRegion P c δ l) (dominantNumeratorRegion P c δ r) := by
  apply disjoint_left.mpr
  intro x hx hy
  have h1 := hx.2.2 r (Ne.symm hlr)
  have h2 := hy.2.2 l hlr
  have hsmall1 : δ * c.weight l x < c.weight l x := mul_lt_of_lt_one_left hx.2.1 hδ
  have hsmall2 : δ * c.weight r x < c.weight r x := mul_lt_of_lt_one_left hy.2.1 hδ
  linarith

#print axioms dominantNumeratorRegion_definable
#print axioms dominantNumeratorRegion_fiber_open
#print axioms dominantNumeratorPiece_ratios
#print axioms dominantNumeratorRegion_disjoint

end Hilbert16.ScalarSubdivision
