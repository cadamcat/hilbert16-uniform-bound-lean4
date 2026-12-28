import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientScaleRadius
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedCriticalCoefficientData
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Open physical large-radius restrictions on prepared critical branches -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

def preparedLargeRadiusRegion (C : RegularCriticalBranch P B n θ)
    (V : Set (Space (a + 1))) (δ R : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ preparedClockRegion C.positiveCenterPiece V ∧
    δ < C.radius (clockBasePoint C.positiveCenterPiece x) ∧
    (∀ j : Fin (n + 1), j ≠ 0 → coefficientBalanceRadius
      (C.coefficient (n + 1) (clockBasePoint C.positiveCenterPiece x))
      (fun k : Fin (n + 1) => C.coefficient k.val (clockBasePoint C.positiveCenterPiece x)) j < δ / 2) ∧
    |(C.positiveCenterPiece.coordinate x).2| < R}

theorem preparedLargeRadiusRegion_definable (C : RegularCriticalBranch P B n θ)
    {V : Set (Space (a + 1))} (hV : V ⊆ C.center.base) (hdef : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (δ R : ℝ) : GloballySubanalytic (C.preparedLargeRadiusRegion V δ R) := by
  classical
  have hbase : GloballySubanalytic (preparedClockRegion C.positiveCenterPiece V) :=
    globallySubanalytic_definable_preimage C.positiveCenterPiece.region_definable
      (clockInput C.positiveCenterPiece) (clockInput_definable C.positiveCenterPiece) hdef
  have hc (c : ℝ) : GloballySubanalyticOn (preparedClockRegion C.positiveCenterPiece V) (fun _ => c) := by
    simpa using globallySubanalytic_polynomialGraphOn hbase (MvPolynomial.C c)
  have hS := globallySubanalyticOn_comp_tuple C.positiveCenterPiece.region_definable
    (clockInput C.positiveCenterPiece) (clockInput_definable C.positiveCenterPiece)
    (globallySubanalyticOn_mono C.radius_definable hdef hV)
  let D (j : Fin (n + 1)) : Set (Space (a + 2)) :=
    {x | x ∈ preparedClockRegion C.positiveCenterPiece V ∧ (j ≠ 0 → coefficientBalanceRadius
      (C.coefficient (n + 1) (clockBasePoint C.positiveCenterPiece x))
      (fun k : Fin (n + 1) => C.coefficient k.val (clockBasePoint C.positiveCenterPiece x)) j < δ / 2)}
  have hD (j : Fin (n + 1)) : GloballySubanalytic (D j) := by
    by_cases hj : j = 0
    · convert hbase using 1
      ext x
      simp only [D, mem_setOf_eq, hj, ne_eq, not_true_eq_false, false_implies, and_true]
    · have hjdef : GloballySubanalyticOn (preparedClockRegion C.positiveCenterPiece V)
          (fun x => coefficientBalanceRadius
            (C.coefficient (n + 1) (clockBasePoint C.positiveCenterPiece x))
            (fun k : Fin (n + 1) => C.coefficient k.val (clockBasePoint C.positiveCenterPiece x)) j) :=
        globallySubanalyticOn_comp_tuple C.positiveCenterPiece.region_definable
          (clockInput C.positiveCenterPiece) (clockInput_definable C.positiveCenterPiece)
          (globallySubanalyticOn_mono (C.balanceRadius_definable j) hdef hV)
      convert globallySubanalytic_lt hjdef (hc (δ / 2)) using 1
      ext x
      constructor
      · intro hx
        exact ⟨hx.1, hx.2 hj⟩
      · intro hx
        exact ⟨hx.1, fun _ => hx.2⟩
  have hu : GloballySubanalyticOn (preparedClockRegion C.positiveCenterPiece V)
      (fun x => |(C.positiveCenterPiece.coordinate x).2|) :=
    globallySubanalyticOn_abs (globallySubanalyticOn_mono
      (by simpa using C.positiveCenterPiece.coordinate_definable 1) hbase (fun _ hx => hx.1))
  have h := ((globallySubanalytic_lt (hc δ) hS).inter
    (globallySubanalytic_forall_fin D hD)).inter (globallySubanalytic_lt hu (hc R))
  convert h using 1
  ext x
  simp only [preparedLargeRadiusRegion, D, mem_setOf_eq, mem_inter_iff]
  constructor
  · intro hx
    exact ⟨⟨⟨hx.1, hx.2.1⟩, fun j => ⟨hx.1, hx.2.2.1 j⟩⟩, hx.1, hx.2.2.2⟩
  · intro hx
    exact ⟨hx.1.1.1, hx.1.1.2, fun j => (hx.1.2 j).2, hx.2.2⟩

theorem preparedLargeRadiusRegion_fiber_open (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) {V : Set (Space (a + 1))}
    (hV : V ⊆ C.center.base) (hdef : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V (C.preparationData earlier)) (δ R : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ C.preparedLargeRadiusRegion V δ R} := by
  classical
  let T := preparedClockPiece C.positiveCenterPiece hdef hopen Q
  have hc (c : ℝ) (p : Space a) : ContinuousOn (fun _ : Plane => c)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ T.region} := continuousOn_const
  have hS := C.prepared_radius_continuous earlier hdef hopen Q
  let D (j : Fin (n + 1)) : Set Plane :=
    {z | Fin.append p (planeCoordinates z) ∈ T.region ∧ (j ≠ 0 → coefficientBalanceRadius
      (C.coefficient (n + 1) (clockBasePoint C.positiveCenterPiece (Fin.append p (planeCoordinates z))))
      (fun k : Fin (n + 1) => C.coefficient k.val
        (clockBasePoint C.positiveCenterPiece (Fin.append p (planeCoordinates z)))) j < δ / 2)}
  have hD (j : Fin (n + 1)) : IsOpen (D j) := by
    by_cases hj : j = 0
    · convert T.region_fiber_open p using 1
      ext z
      simp only [D, mem_setOf_eq, hj, ne_eq, not_true_eq_false, false_implies, and_true]
    · have hbal := C.prepared_balanceRadius_continuous earlier hV hdef hopen Q j
      convert scalarComparison_fiber_open T (fun x => coefficientBalanceRadius
        (C.coefficient (n + 1) (clockBasePoint C.positiveCenterPiece x))
        (fun k : Fin (n + 1) => C.coefficient k.val (clockBasePoint C.positiveCenterPiece x)) j)
        (fun _ => δ / 2) hbal (hc (δ / 2)) p using 1
      ext z
      simp only [D, mem_setOf_eq, ne_eq, hj, not_false_eq_true, true_implies]
  have hu (p : Space a) : ContinuousOn
      (fun z : Plane => |(C.positiveCenterPiece.coordinate (Fin.append p (planeCoordinates z))).2|)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ T.region} :=
    fun z hz => (C.positiveCenterPiece.coordinate_analytic p z hz.1).continuousAt.snd.abs.continuousWithinAt
  have h := ((scalarComparison_fiber_open T (fun _ => δ)
    (fun x => C.radius (clockBasePoint C.positiveCenterPiece x)) (hc δ) hS p).inter
    (isOpen_iInter_of_finite hD)).inter (scalarComparison_fiber_open T
      (fun x => |(C.positiveCenterPiece.coordinate x).2|) (fun _ => R) hu (hc R) p)
  convert h using 1
  ext z
  simp only [preparedLargeRadiusRegion, D, mem_setOf_eq, mem_inter_iff, mem_iInter]
  constructor
  · intro hx
    exact ⟨⟨⟨hx.1, hx.2.1⟩, fun j => ⟨hx.1, hx.2.2.1 j⟩⟩, hx.1, hx.2.2.2⟩
  · intro hx
    exact ⟨hx.1.1.1, hx.1.1.2, fun j => (hx.1.2 j).2, hx.2.2⟩

def preparedLargeRadiusPiece (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) {V : Set (Space (a + 1))}
    (hV : V ⊆ C.center.base) (hdef : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V (C.preparationData earlier)) (δ R : ℝ) : ScalarIdentityPiece A :=
  restrictScalarPiece (preparedClockPiece C.positiveCenterPiece hdef hopen Q)
    (C.preparedLargeRadiusRegion V δ R) (fun _ hx => hx.1)
    (C.preparedLargeRadiusRegion_fiber_open earlier hV hdef hopen Q δ R)
    (C.preparedLargeRadiusRegion_definable hV hdef hopen δ R)

end RegularCriticalBranch

#print axioms RegularCriticalBranch.preparedLargeRadiusRegion_definable
#print axioms RegularCriticalBranch.preparedLargeRadiusRegion_fiber_open
#print axioms RegularCriticalBranch.preparedLargeRadiusPiece

end Hilbert16.ScalarSubdivision
