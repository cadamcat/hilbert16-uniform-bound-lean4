import Hilbert16.RegularSubdivision.Box.OuterCutoffRegions
import Hilbert16.ScalarSubdivision.PreparedCriticalCoefficientData
/-! # Outer cutoff on a prepared positive-center cell -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem preparedClockRegion_definable_reg {V : Set (Space (a + 1))}
    (P : ScalarIdentityPiece A) (hV : GloballySubanalytic V) :
    GloballySubanalytic (preparedClockRegion P V) := by
  have h := globallySubanalytic_definable_preimage P.region_definable (clockInput P)
    (clockInput_definable P) hV
  change GloballySubanalytic (preparedClockRegion P V) at h
  exact h

theorem preparedClockRegion_fiber_open_reg {V : Set (Space (a + 1))}
    (P : ScalarIdentityPiece A)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V}) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ preparedClockRegion P V} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hbase : Fin.snoc p (P.coordinate (Fin.append p (planeCoordinates z))).1 ∈ V := by
    simpa only [clockBasePoint_append] using hz.2
  have hold := (P.region_fiber_open p).mem_nhds hz.1
  have hcoord := (P.coordinate_analytic p z hz.1).continuousAt.fst
  have hnew := hcoord.preimage_mem_nhds ((hopen p).mem_nhds hbase)
  filter_upwards [hold, hnew] with w hw hb
  exact ⟨hw, by simpa only [clockBasePoint_append, mem_preimage, mem_setOf_eq] using hb⟩

variable {P : ScalarIdentityPiece A} {B : UniformBoxForm P} {n m : ℕ} {θ : ℝ}

/-- The positive signed-near chart uses the positive-center coordinate.
Source: 09-subdivision.tex:403–419,540–571. -/
theorem positive_signedNear_coordinate_eq_reg
    (C : RegularCriticalBranch P B n θ) (η : ℝ) (x : Space (a + 2)) :
    (signedNearCenterPiece P C.center η (stateSign_sign true)).coordinate x =
      C.positiveCenterPiece.coordinate x := by
  rw [signedNearCenterPiece_coordinate, C.positiveCenterPiece_coordinate]
  simp only [stateSign, ↓reduceIte, one_mul]

/-- The positive signed-near chart uses the positive-center clock base.
Source: 09-subdivision.tex:403–419. -/
theorem positive_signedNear_clockBasePoint_eq_reg
    (C : RegularCriticalBranch P B n θ) (η : ℝ) (x : Space (a + 2)) :
    clockBasePoint (signedNearCenterPiece P C.center η (stateSign_sign true)) x =
      clockBasePoint C.positiveCenterPiece x := by
  rw [signedNearCenterPiece_clockBasePoint, C.positiveCenterPiece_clockBasePoint]

/-- Outer cutoff bounds on the positive center are the same bounds on the
positive signed-near chart. Source: 09-subdivision.tex:540–571. -/
theorem positive_signedNear_outer_bounds_reg
    (C : RegularCriticalBranch P B n θ) (η α δ : ℝ) {x : Space (a + 2)}
    (hst : (C.positiveCenterPiece.coordinate x).2 < δ)
    (hrad : C.radius (clockBasePoint C.positiveCenterPiece x) ≤
      α * (C.positiveCenterPiece.coordinate x).2 / 2) :
    let L := signedNearCenterPiece P C.center η (stateSign_sign true)
    (L.coordinate x).2 < δ ∧
      C.radius (clockBasePoint L x) ≤ α * (L.coordinate x).2 / 2 := by
  intro L
  refine ⟨?_, ?_⟩
  · rw [show (L.coordinate x).2 = (C.positiveCenterPiece.coordinate x).2 from
      congrArg Prod.snd (positive_signedNear_coordinate_eq_reg C η x)]
    exact hst
  · rw [positive_signedNear_clockBasePoint_eq_reg C η x,
      show (L.coordinate x).2 = (C.positiveCenterPiece.coordinate x).2 from
        congrArg Prod.snd (positive_signedNear_coordinate_eq_reg C η x)]
    exact hrad

end Hilbert16.ScalarSubdivision
