import Hilbert16.Blueprint.Interfaces.SimultaneousPreparation
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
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

end Hilbert16.ScalarSubdivision
