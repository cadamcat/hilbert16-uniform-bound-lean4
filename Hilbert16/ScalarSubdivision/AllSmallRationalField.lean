import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.ProfileNormalization
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalCorrectionArguments
import Hilbert16.ScalarSubdivision.RationalCorrectionFormula
import Hilbert16.ScalarSubdivision.RationalPrefactorField
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RealProfileNormalization
import Hilbert16.ScalarSubdivision.SplitAnalyticField
/-! # Bounded rational fields around compact ordinary argument boxes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube)

def pureArgumentBound (n q : ℕ) (K : ℝ) : Space (n + (q + q)) :=
  Fin.append (fun _ : Fin n => 1) (fun _ : Fin (q + q) => K)

/-- Preparation arguments stay in the unit cube; pure direction
arguments have their separate fixed bound. Source: 09-subdivision.tex:180–194,233–261. -/
def pureArgumentBox (n q : ℕ) (K : ℝ) : Set (Space (n + (q + q))) :=
  {y | ∀ j, |y j| ≤ pureArgumentBound n q K j}

theorem pureArgumentBox_isCompact (n q : ℕ) (K : ℝ) : IsCompact (pureArgumentBox n q K) := by
  convert (isCompact_univ_pi (fun j : Fin (n + (q + q)) =>
    (isCompact_Icc : IsCompact (Icc (-pureArgumentBound n q K j) (pureArgumentBound n q K j))))) using 1
  ext y
  simp only [pureArgumentBox, mem_setOf_eq, mem_pi, mem_univ, true_implies, mem_Icc, abs_le]

theorem splitArgumentMap_baseline_correction {n N q : ℕ} (r : Fin (n + (q + q)) → ℚ)
    (y : Space (n + (q + q))) :
    let z := splitArgumentMap r (complexify (Fin.append y (0 : Space (n + (q + q) + (N + q)))))
    correctionUnitArguments z =
      complexify (fun k => if r (Fin.castAdd (q + q) k) = 0 then y (Fin.castAdd (q + q) k) else 0) ∧
      correctionNumeratorArguments z = (0 : ComplexSpace N) ∧
      correctionPoleArguments z = (0 : ComplexSpace q) := by
  dsimp only
  rw [complexify_append, complexify_zero, splitArgumentMap_zero]
  refine ⟨?_, ?_, ?_⟩
  · funext k
    by_cases h : r (Fin.castAdd (q + q) k) = 0 <;>
      simp only [correctionUnitArguments, Fin.append_left, complexify, h, ↓reduceIte,
        Complex.ofReal_zero]
  · funext k
    simp only [correctionNumeratorArguments, Fin.append_right, Pi.zero_apply]
  · funext k
    simp only [correctionPoleArguments, Fin.append_right, Pi.zero_apply]

theorem splitArgumentMap_baseline_unitDomain {s n N q : ℕ} {U : Fin s → Space n → ℝ}
    (E : RealComplexStrongUnits U) (r : Fin (n + (q + q)) → ℚ) {K : ℝ}
    (y : Space (n + (q + q))) (hy : y ∈ pureArgumentBox n q K) :
    correctionUnitArguments
      (splitArgumentMap r (complexify (Fin.append y (0 : Space (n + (q + q) + (N + q)))))) ∈ E.domain := by
  rw [(splitArgumentMap_baseline_correction (N := N) r y).1]
  apply E.cube
  refine ⟨_, ?_, rfl⟩
  intro k
  by_cases h : r (Fin.castAdd (q + q) k) = 0
  · simpa only [h, ↓reduceIte, pureArgumentBound, Fin.append_left] using hy (Fin.castAdd (q + q) k)
  · simp only [h, ↓reduceIte, abs_zero, zero_le_one]

/-- The exact rational prefactor has bounded analytic room after the
ordinary/profile split. Both its nonzero baseline and its normalized
field are valid on one compact ordinary family fixed before profile
tolerances. Source: 09-subdivision.tex:233–269. -/
theorem exists_allSmallRationalFields {s n N q : ℕ} {U : Fin s → Space n → ℝ}
    (E : RealComplexStrongUnits U) (C : RationalCorrectionData s N q) (denominator oldClock : Fin s)
    (r : Fin (n + (q + q)) → ℚ) (K : ℝ) :
    ∃ F G : BoundedAnalyticField ((n + (q + q)) + ((n + (q + q)) + (N + q))),
      F.value = (fun z => rationalPrefactorFunction E C denominator oldClock (splitArgumentMap r z)) ∧
      G.value = normalizedProfileValue F ∧
      G.domain ⊆ profileNormalizationDomain F ∧
      ∀ y ∈ pureArgumentBox n q K,
        complexify (Fin.append y (0 : Space (n + (q + q) + (N + q)))) ∈ F.domain ∧
        F.value (complexify (Fin.append y (0 : Space (n + (q + q) + (N + q))))) ≠ 0 ∧
        complexify (Fin.append y (0 : Space (n + (q + q) + (N + q)))) ∈ G.domain := by
  let L := n + (q + q)
  let M := N + q
  let J : Space L → ComplexSpace (L + M) := fun y =>
    splitArgumentMap r (complexify (Fin.append y (0 : Space (L + M))))
  have happend : Continuous (fun y : Space L => Fin.append y (0 : Space (L + M))) :=
    (continuous_iff_continuousAt.mpr (fun z =>
      (appendPair_real_analytic L (L + M) z).continuousAt)).comp (continuous_id.prodMk continuous_const)
  have hJ : Continuous J := (continuous_iff_continuousAt.mpr
    (fun z => (splitArgumentMap_analytic (m := M) r z).continuousAt)).comp
      ((complexify_continuous _).comp happend)
  have hY (z : ComplexSpace (L + M)) (hz : z ∈ J '' pureArgumentBox n q K) :
      correctionUnitArguments z ∈ E.domain := by
    rcases hz with ⟨y, hy, rfl⟩
    exact splitArgumentMap_baseline_unitDomain E r y hy
  have hX (y : Space L) : correctionNumeratorArguments (J y) = (0 : ComplexSpace N) :=
    (splitArgumentMap_baseline_correction r y).2.1
  have hP (y : Space L) : correctionPoleArguments (J y) = (0 : ComplexSpace q) :=
    (splitArgumentMap_baseline_correction r y).2.2
  obtain ⟨B, hJB, _, hB⟩ := exists_rationalPrefactorField E C denominator oldClock
    ((pureArgumentBox_isCompact n q K).image hJ) hY
    (by rintro _ ⟨y, hy, rfl⟩; exact hP y)
  let F := splitPureField B r
  have hFD (y : Space L) (hy : y ∈ pureArgumentBox n q K) :
      complexify (Fin.append y (0 : Space (L + M))) ∈ F.domain := hJB ⟨y, hy, rfl⟩
  have hn (y : Space L) (hy : y ∈ pureArgumentBox n q K) :
      F.value (complexify (Fin.append y (0 : Space (L + M)))) ≠ 0 := by
    change B.value (J y) ≠ 0
    rw [hB]
    exact rationalPrefactorFunction_baseline_nonzero E C denominator oldClock (J y)
      (hY _ ⟨y, hy, rfl⟩) (hX y) (hP y)
  obtain ⟨G, hG, hGD, hGF⟩ := exists_normalizedField_on_zeroSlice F
    (pureArgumentBox_isCompact n q K) hFD hn
  refine ⟨F, G, ?_, hG, hGF, fun y hy => ⟨hFD y hy, hn y hy, hGD y hy⟩⟩
  funext z
  exact congrFun hB (splitArgumentMap r z)

#print axioms pureArgumentBox_isCompact
#print axioms splitArgumentMap_baseline_unitDomain
#print axioms exists_allSmallRationalFields

end Hilbert16.ScalarSubdivision
