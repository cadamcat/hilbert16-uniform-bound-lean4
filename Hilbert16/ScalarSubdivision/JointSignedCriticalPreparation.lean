import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.PreparationSelection
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
/-! # One full preparation for both signed normalized rational fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn PreparedFamily SimultaneousPreparation)

variable {d a M q m n : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ}

/-- Both normalized coefficient tuples, their scales and clocks precede
all earlier retained data in the full-branch preparation list.
Source: 09-subdivision.tex:433–470. -/
def jointSignedNormalizedEarlier (R : RationalScalarData P M q) (C : ClockBandCenter a)
    (earlier : Fin m → Space (a + 1) → ℝ) :
    Fin (signedNormalizationCount M q + (signedNormalizationCount M q + m)) →
      Space (a + 1) → ℝ :=
  Fin.append (R.signedNormalizedPreparationData C (-1))
    (Fin.append (R.signedNormalizedPreparationData C 1) earlier)

theorem jointSignedNormalizedEarlier_definable (R : RationalScalarData P M q)
    (C : ClockBandCenter a) (hR : R.DefinableOn C.base)
    (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ i, GloballySubanalyticOn C.base (earlier i))
    (i : Fin (signedNormalizationCount M q + (signedNormalizationCount M q + m))) :
    GloballySubanalyticOn C.base (jointSignedNormalizedEarlier R C earlier i) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simpa only [jointSignedNormalizedEarlier, Fin.append_left] using
      R.signedNormalizedPreparationData_definable C (Or.inr rfl) hR k
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [jointSignedNormalizedEarlier, Fin.append_right, Fin.append_left] using
        R.signedNormalizedPreparationData_definable C (Or.inl rfl) hR k
    · simpa only [jointSignedNormalizedEarlier, Fin.append_right] using hearlier k

def normalizedSignedSlot (n m M q : ℕ) (b : Bool) (k : Fin (signedNormalizationCount M q)) :
    Fin (n + 2 + (5 + (signedNormalizationCount M q + (signedNormalizationCount M q + m)))) :=
  Fin.natAdd (n + 2) (Fin.natAdd 5
    (if b then Fin.natAdd (signedNormalizationCount M q) (Fin.castAdd m k)
      else Fin.castAdd (signedNormalizationCount M q + m) k))

theorem preparationData_normalizedSignedSlot (C : RegularCriticalBranch P B n θ)
    (R : RationalScalarData P M q) (earlier : Fin m → Space (a + 1) → ℝ)
    (b : Bool) (k : Fin (signedNormalizationCount M q)) :
    C.preparationData (jointSignedNormalizedEarlier R C.center earlier)
      (normalizedSignedSlot n m M q b k) = R.signedNormalizedPreparationData C.center (stateSign b) k := by
  cases b <;> simp only [normalizedSignedSlot, Bool.false_eq_true, ↓reduceIte,
    RegularCriticalBranch.preparationData, jointSignedNormalizedEarlier,
    Fin.append_left, Fin.append_right, stateSign]

/-- One preparation simultaneously fixes both signed normalized data
lists and the Taylor/radius data before any later state or jet cutoff.
Source: 09-subdivision.tex:433–470,566–573. -/
theorem RegularCriticalBranch.jointSignedPreparation_of_preparation
    (hPrep : SimultaneousPreparation) (C : RegularCriticalBranch P B n θ)
    (R : RationalScalarData P M q) (hR : R.DefinableOn C.center.base)
    (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ i, GloballySubanalyticOn C.center.base (earlier i)) :
    Nonempty (FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier)) :=
  C.fullPreparation_of_preparation hPrep (jointSignedNormalizedEarlier R C.center earlier)
    (jointSignedNormalizedEarlier_definable R C.center hR earlier hearlier)

variable {C : RegularCriticalBranch P B n θ} {R : RationalScalarData P M q}
    {earlier : Fin m → Space (a + 1) → ℝ}

def FullCriticalPreparation.signedNormalizedProjection
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (c : Fin F.partition.count) (b : Bool) :
    PreparedFamily (F.partition.cell c) (R.signedNormalizedPreparationData C.center (stateSign b)) :=
  PreparedFamily.selectData (F.prepared c) (normalizedSignedSlot n m M q b)
    (R.signedNormalizedPreparationData C.center (stateSign b))
    (preparationData_normalizedSignedSlot C R earlier b)

theorem FullCriticalPreparation.signedNormalizedProjection_clock
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (S : ScalarIdentityPiece A) (c : OpenClockCell F.partition) (b : Bool) :
    preparedClockPiece S (F.partition.definableCell c.val) c.property (F.signedNormalizedProjection c.val b) =
      preparedClockPiece S (F.partition.definableCell c.val) c.property (F.prepared c.val) := rfl

def FullCriticalPreparation.signedNormalizedProjection_units
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (c : Fin F.partition.count) (b : Bool)
    (E : RealComplexStrongUnits (F.prepared c).unit) :
    RealComplexStrongUnits (F.signedNormalizedProjection c b).unit :=
  E.select (normalizedSignedSlot n m M q b)

#print axioms jointSignedNormalizedEarlier_definable
#print axioms preparationData_normalizedSignedSlot
#print axioms RegularCriticalBranch.jointSignedPreparation_of_preparation
#print axioms FullCriticalPreparation.signedNormalizedProjection
#print axioms FullCriticalPreparation.signedNormalizedProjection_clock
#print axioms FullCriticalPreparation.signedNormalizedProjection_units

end Hilbert16.ScalarSubdivision
