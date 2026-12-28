import Hilbert16.Blueprint.Interfaces.SimultaneousPreparation
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.RadiusFamily
/-! # Simultaneous radius preparation retaining earlier scalar data -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem preparation_with_comparisons_of_preparation (hPrep : SimultaneousPreparation)
    {n N : ℕ} {X : Set (Space (n + 1))} (hX : GloballySubanalytic X)
    (f : Fin N → Space (n + 1) → ℝ) (hf : ∀ i, GloballySubanalyticOn X (f i)) :
    ∃ D : AnalyticCellPartition {z ∈ X | z (Fin.last n) ≠ 0},
      ∃ P : ∀ c, PreparedFamily (D.cell c) f,
        ∃ K : ℝ, 1 ≤ K ∧ ∀ c i z, z ∈ D.cell c → 0 ≤ f i z →
          K⁻¹ * PreparedFamily.pureRepresentative (P c) i z ≤ f i z ∧
            f i z ≤ K * PreparedFamily.pureRepresentative (P c) i z := by
  classical
  obtain ⟨D, hD⟩ := hPrep n N X f hX hf
  let P : ∀ c, PreparedFamily (D.cell c) f := fun c => Classical.choice (hD c)
  choose K hK hbounds using (fun c => PreparedFamily.pure_comparison (P c))
  let M := 1 + ∑ c, K c
  have hnonneg (c : Fin D.count) : 0 ≤ K c := le_trans zero_le_one (hK c)
  have hsum : 0 ≤ ∑ c, K c := Finset.sum_nonneg (fun c _ => hnonneg c)
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hKM (c : Fin D.count) : K c ≤ M := by
    have h := Finset.single_le_sum (fun c _ => hnonneg c) (Finset.mem_univ c)
    dsimp [M]
    linarith
  refine ⟨D, P, M, hM, fun c i z hz hfz => ?_⟩
  have h := hbounds c i z hz hfz
  have hs : 0 ≤ PreparedFamily.pureRepresentative (P c) i z :=
    (mul_nonneg_iff_of_pos_left (lt_of_lt_of_le zero_lt_one (hK c))).mp (hfz.trans h.2)
  exact ⟨(mul_le_mul_of_nonneg_right
    (inv_anti₀ (lt_of_lt_of_le zero_lt_one (hK c)) (hKM c)) hs).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right (hKM c) hs)⟩

def radiusEnumeration (q N : ℕ) : RadiusIndex q N ≃ Fin (Fintype.card (RadiusIndex q N)) :=
  Fintype.equivFin _

/-- Earlier clock data, centers and their derivatives may all be retained
as the second block of the same prepared family. -/
def jointRadiusData {n q N m : ℕ} (pole : Fin q → Space n → ℂ)
    (coefficient : Fin (N + 1) → Space n → ℝ) (earlier : Fin m → Space n → ℝ) :
    Fin (Fintype.card (RadiusIndex q N) + m) → Space n → ℝ :=
  Fin.append (fun j => radiusFamily pole coefficient ((radiusEnumeration q N).symm j)) earlier

theorem jointRadiusData_definable {n q N m : ℕ} {X : Set (Space n)}
    (pole : Fin q → Space n → ℂ) (coefficient : Fin (N + 1) → Space n → ℝ)
    (earlier : Fin m → Space n → ℝ)
    (hre : ∀ j, GloballySubanalyticOn X (fun x => (pole j x).re))
    (him : ∀ j, GloballySubanalyticOn X (fun x => (pole j x).im))
    (hcoefficient : ∀ j, GloballySubanalyticOn X (coefficient j))
    (hearlier : ∀ j, GloballySubanalyticOn X (earlier j))
    (j : Fin (Fintype.card (RadiusIndex q N) + m)) :
    GloballySubanalyticOn X (jointRadiusData pole coefficient earlier j) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [jointRadiusData, Fin.append_left] using
      radiusFamily_definable pole coefficient hre him hcoefficient ((radiusEnumeration q N).symm i)
  · simpa only [jointRadiusData, Fin.append_right] using hearlier i

/-- All pole and balance radii have one common pure-representative
comparison constant after preparation, together with all earlier data.
Source: 09-subdivision.tex:180–204. -/
theorem prepareRadiusFamily {n q N m : ℕ} {X : Set (Space (n + 1))}
    (hX : GloballySubanalytic X) (pole : Fin q → Space (n + 1) → ℂ)
    (coefficient : Fin (N + 1) → Space (n + 1) → ℝ)
    (earlier : Fin m → Space (n + 1) → ℝ)
    (hre : ∀ j, GloballySubanalyticOn X (fun x => (pole j x).re))
    (him : ∀ j, GloballySubanalyticOn X (fun x => (pole j x).im))
    (hcoefficient : ∀ j, GloballySubanalyticOn X (coefficient j))
    (hearlier : ∀ j, GloballySubanalyticOn X (earlier j)) :
    ∃ D : AnalyticCellPartition {z ∈ X | z (Fin.last n) ≠ 0},
      ∃ P : ∀ c, PreparedFamily (D.cell c) (jointRadiusData pole coefficient earlier),
        ∃ K : ℝ, 1 ≤ K ∧ ∀ c (i : RadiusIndex q N) z, z ∈ D.cell c →
          K⁻¹ * PreparedFamily.pureRepresentative (P c)
            (Fin.castAdd m (radiusEnumeration q N i)) z ≤ radiusFamily pole coefficient i z ∧
          radiusFamily pole coefficient i z ≤ K * PreparedFamily.pureRepresentative (P c)
            (Fin.castAdd m (radiusEnumeration q N i)) z := by
  obtain ⟨D, P, K, hK, hb⟩ := preparation_with_comparisons_of_preparation
    Hilbert16.Blueprint.Packages.simultaneous_preparation hX
    (jointRadiusData pole coefficient earlier)
    (jointRadiusData_definable pole coefficient earlier hre him hcoefficient hearlier)
  refine ⟨D, P, K, hK, fun c i z hz => ?_⟩
  have heq : jointRadiusData pole coefficient earlier
      (Fin.castAdd m (radiusEnumeration q N i)) z = radiusFamily pole coefficient i z := by
    simp only [jointRadiusData, Fin.append_left, Equiv.symm_apply_apply]
  have h := hb c (Fin.castAdd m (radiusEnumeration q N i)) z hz
  rw [heq] at h
  exact h (radiusFamily_nonnegative pole coefficient i z)

#print axioms preparation_with_comparisons_of_preparation
#print axioms prepareRadiusFamily

end Hilbert16.ScalarSubdivision
