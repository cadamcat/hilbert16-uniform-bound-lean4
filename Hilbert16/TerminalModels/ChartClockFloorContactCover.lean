import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ContactBins
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.ChartClockBounds
import Hilbert16.TerminalModels.ChartClockFloors
import Hilbert16.TerminalModels.ContactBoxForm
import Hilbert16.TerminalModels.RatioClockBands
/-! # Upper band and contact bins above a positive chart-clock floor

A realized chart clock on the positive-floor base is at least the floor.
From the floor through a fixed ratio, finitely many contact bins cover it,
including the floor itself. Above that ratio the point stays in the upper
band. The baselines are multiples of the floor, and only their count
depends on the ratio threshold.
Source: 09-subdivision.tex:113–146.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)
open Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Contact charts cover every ratio from the floor through `θ`, including
the floor. -/
theorem exists_floor_contact_cover_ge (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {f : Space a → ℝ} (hf : GloballySubanalyticOn B f)
    (hfp : ∀ p ∈ B, 0 < f p) {θ ρ : ℝ} (_hθ : 1 ≤ θ) (hρ : 0 < ρ) :
    ∃ q : ℕ, ∃ k : Fin q → ℝ, (∀ i, 0 < k i) ∧
      ∀ x ∈ P.region, (fun i => x (Fin.castAdd 2 i)) ∈ B →
        1 ≤ (P.coordinate x).1 / f (fun i => x (Fin.castAdd 2 i)) →
        (P.coordinate x).1 / f (fun i => x (Fin.castAdd 2 i)) ≤ θ →
        ∃ i, x ∈ (contactClockPiece P (scaledCeiling_definable hf (k i)) ρ).region := by
  obtain ⟨q, k, hk, hcover⟩ := exists_contact_baselines (lo := 1) (hi := θ) one_pos hρ
  refine ⟨q, k, hk, fun x hx hp hlo hhi => ?_⟩
  have hf0 := hfp _ hp
  obtain ⟨i, hi⟩ := hcover _
    (show (P.coordinate x).1 / f (fun j => x (Fin.castAdd 2 j)) ∈ Icc 1 θ from
      ⟨hlo, hhi⟩)
  refine ⟨i, hx, hp, ?_, ?_⟩
  · exact (lt_div_iff₀ hf0).mp hi.1
  · have hright : (P.coordinate x).1 < (1 + ρ) * k i * f (fun j => x (Fin.castAdd 2 j)) :=
      (div_lt_iff₀ hf0).mp hi.2
    simpa [mul_assoc] using hright

/-- The positive floor splits into the upper-ratio band and finitely many
contact bins. -/
theorem exists_positive_floor_clock_subdivision (P : ScalarIdentityPiece A)
    {θ ρ : ℝ} (hθ : 1 ≤ θ) (hρ : 0 < ρ) :
    ∃ (q : ℕ) (k : Fin q → ℝ)
      (D : ScalarPieceSubdivision
        (chartParameterPiece P (chartClockPositiveFloorBase_definable P))),
      (∀ i, 0 < k i) ∧
        ∃ (hcount : D.count = q + 1),
          D.piece (Fin.cast hcount.symm ⟨0, Nat.succ_pos q⟩) =
            upperClockPiece P (chartClockFloor_positive_definable P) θ ∧
          ∀ i, D.piece (Fin.cast hcount.symm i.succ) = contactClockPiece P
            (scaledCeiling_definable (chartClockFloor_positive_definable P) (k i)) ρ := by
  obtain ⟨q, k, hk, hcover⟩ := exists_floor_contact_cover_ge P
    (chartClockFloor_positive_definable P) (fun p hp => hp.2) hθ hρ
  let Q := chartParameterPiece P (chartClockPositiveFloorBase_definable P)
  let upperPiece := upperClockPiece P (chartClockFloor_positive_definable P) θ
  let contactPiece (i : Fin q) := contactClockPiece P
    (scaledCeiling_definable (chartClockFloor_positive_definable P) (k i)) ρ
  let piece (j : Fin (q + 1)) : ScalarIdentityPiece A :=
    Fin.cases (motive := fun _ => ScalarIdentityPiece A) upperPiece contactPiece j
  refine ⟨q, k, {
    count := q + 1
    piece := piece
    subset := fun j => by
      refine Fin.cases ?_ (fun i => ?_) j
      · intro x hx
        rw [show Q.region =
          chartParameterRegion P (chartClockPositiveFloorBase P) from rfl]
        refine ⟨hx.1, ?_⟩
        unfold chartParameters
        exact hx.2.1
      · intro x hx
        have hpiece : piece i.succ = contactPiece i := by
          simp [piece, contactPiece, Fin.cases_succ]
        rw [hpiece] at hx
        rw [contactClockPiece_region_eq
          (scaledCeiling_definable (chartClockFloor_positive_definable P) (k i)) ρ] at hx
        rw [show Q.region =
          chartParameterRegion P (chartClockPositiveFloorBase P) from rfl]
        refine ⟨hx.1, ?_⟩
        unfold chartParameters
        exact hx.2.1
    dense := fun p z hz => by
      let x := Fin.append p (planeCoordinates z)
      have hxP : x ∈ P.region := by
        rw [show Q.region =
          chartParameterRegion P (chartClockPositiveFloorBase P) from rfl] at hz
        exact hz.1
      have hp : chartParameters x ∈ chartClockPositiveFloorBase P := by
        rw [show Q.region =
          chartParameterRegion P (chartClockPositiveFloorBase P) from rfl] at hz
        exact hz.2
      have hfun : (fun i : Fin a => x (Fin.castAdd 2 i)) = p := by
        funext i
        simp [x, Fin.append_left]
      have hpp : p ∈ chartClockPositiveFloorBase P := by
        unfold chartParameters at hp
        simpa [hfun] using hp
      have hf0 : 0 < chartClockFloor P p := hpp.2
      have hge : chartClockFloor P p ≤ (P.coordinate x).1 := by
        have hfloor := chartClock_ge_floor P hxP hp.1
        unfold chartClock chartParameters at hfloor
        simpa [hfun] using hfloor
      have hratioGe : 1 ≤ (P.coordinate x).1 / chartClockFloor P p :=
        (le_div_iff₀ hf0).mpr (by simpa [one_mul] using hge)
      by_cases hlt : θ < (P.coordinate x).1 / chartClockFloor P p
      · refine mem_iUnion.mpr ⟨⟨0, Nat.succ_pos q⟩, subset_closure ?_⟩
        have hreg : x ∈ upperClockRegion P (chartClockPositiveFloorBase P)
            (chartClockFloor P) θ := by
          refine ⟨hxP, ?_, ?_⟩
          · unfold chartParameters at hp
            exact hp
          · rw [hfun]
            exact (lt_div_iff₀ hf0).mp hlt
        change x ∈ (piece ⟨0, Nat.succ_pos q⟩).region
        have hpiece : piece ⟨0, Nat.succ_pos q⟩ = upperPiece := by
          simp [piece, upperPiece, Fin.cases_zero]
        rw [hpiece]
        simpa [upperPiece, upperClockPiece, restrictScalarPiece] using hreg
      · have hhi : (P.coordinate x).1 / chartClockFloor P p ≤ θ := not_lt.mp hlt
        have hpfun : (fun i => x (Fin.castAdd 2 i)) ∈ chartClockPositiveFloorBase P := by
          unfold chartParameters at hp
          exact hp
        have hratioGe' :
            1 ≤ (P.coordinate x).1 / chartClockFloor P (fun i => x (Fin.castAdd 2 i)) := by
          simpa [hfun] using hratioGe
        have hhi' :
            (P.coordinate x).1 / chartClockFloor P (fun i => x (Fin.castAdd 2 i)) ≤ θ := by
          simpa [hfun] using hhi
        obtain ⟨i, hi⟩ := hcover x hxP hpfun hratioGe' hhi'
        refine mem_iUnion.mpr ⟨i.succ, subset_closure ?_⟩
        change x ∈ (piece i.succ).region
        have hpiece : piece i.succ = contactPiece i := by
          simp [piece, contactPiece, Fin.cases_succ]
        rw [hpiece]
        exact hi }, hk, ⟨rfl, ?_, ?_⟩⟩
  · simp [piece, upperPiece, Fin.cases_zero]
  · intro i
    simp [piece, contactPiece, Fin.cases_succ]

#print axioms exists_floor_contact_cover_ge
#print axioms exists_positive_floor_clock_subdivision

end Hilbert16.TerminalModels
