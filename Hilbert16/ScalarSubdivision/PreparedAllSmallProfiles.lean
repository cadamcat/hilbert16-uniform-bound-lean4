import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AllSmallRationalField
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.DirectionalContactSubdivision
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedPoleDirections
import Hilbert16.ScalarSubdivision.PreparedPoleRadii
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalCorrection
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.SmallTimeArguments
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Actual ordinary and small profiles in prepared pole charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (parameterBase GloballySubanalyticOn)

variable {a m : ℕ} {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    {F : RegularPolynomialFactorizations g} {j : OpenPoleBand F}
    {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand.allSmallOrdinary (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count) (p : Space a) :
    Space ((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val)) :=
  ordinaryPureData (E.contactCoefficient c) (E.contactPower c) p

def PreparedPoleBand.allSmallProfiles (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) : ScalarProfiles a :=
  appendScalarProfiles (pureTimeProfiles (E.contactCoefficient c) (E.contactPower c))
    (appendScalarProfiles (E.numeratorProfiles c r) (E.poleProfiles c large))

theorem PreparedPoleBand.contactPure_values (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count) (p : Space a) (τ : ℝ) :
    (fun k => E.contactCoefficient c k p * Real.rpow τ (E.contactPower c k : ℝ)) =
      Fin.append (preparationArguments (E.preparation.prepared c) p τ)
        (Fin.append (E.directionPure c false p τ) (E.directionPure c true p τ)) := by
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [PreparedPoleBand.contactCoefficient, PreparedPoleBand.contactPower,
      preparationArguments, Fin.append_left]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      simp only [PreparedPoleBand.contactCoefficient, PreparedPoleBand.contactPower,
        PreparedPoleBand.directionPure, Fin.append_right, Fin.append_left]

/-- The actual profile monomials reconstruct the complete old independent
rational input, including both direction coordinates.
Source: 09-subdivision.tex:180–194,233–254. -/
def PreparedPoleBand.AllSmallInputIdentity (E : PreparedPoleBand f F j i earlier) : Prop :=
  ∀ (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) (p : Space a) (τ u : ℝ),
    splitArgumentMap (E.contactPower c) (Fin.append (E.allSmallOrdinary c p)
      ((E.allSmallProfiles c r large).value p τ u)) = E.correctionInput c r large p τ u

theorem PreparedPoleBand.allSmallInput_identity (E : PreparedPoleBand f F j i earlier) :
    E.AllSmallInputIdentity := by
  intro c r large p τ u
  dsimp only [PreparedPoleBand.allSmallProfiles, appendScalarProfiles, ScalarProfiles.value,
    pureTimeProfiles, PreparedPoleBand.correctionInput, correctionArguments,
    PreparedPoleBand.numeratorProfiles, Hilbert16.ScalarSubdivision.numeratorProfiles,
    PreparedPoleBand.poleProfiles, Hilbert16.ScalarSubdivision.poleProfiles]
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [splitArgumentMap, reconstructPureArguments, PreparedPoleBand.allSmallOrdinary,
      ordinaryPureData, Fin.append_left, Fin.append_right]
    have hp := congrFun (E.contactPure_values c p τ) k
    by_cases h : E.contactPower c k = 0
    · simpa only [h, ↓reduceIte, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero,
        mul_one, Fin.append_left] using hp
    · simpa only [h, ↓reduceIte, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero,
        mul_one, Fin.append_left, ScalarProfiles.value] using hp
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      simp only [splitArgumentMap, Fin.append_right, Fin.append_left, ScalarProfiles.value]

theorem PreparedPoleBand.allSmallOrdinary_definable (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count)
    (k : Fin ((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val))) :
    GloballySubanalyticOn (parameterBase (E.preparation.cell c)) (fun p => E.allSmallOrdinary c p k) := by
  have hb := E.contactCoefficient_definable c k
  by_cases h : E.contactPower c k = 0
  · simpa only [PreparedPoleBand.allSmallOrdinary, ordinaryPureData, h, ↓reduceIte] using hb
  · have hz : GloballySubanalyticOn (parameterBase (E.preparation.cell c)) (fun _ => (0 : ℝ)) := by
      simpa using globallySubanalytic_polynomialGraphOn (globallySubanalyticOn_domain hb)
        (0 : MvPolynomial (Fin a) ℝ)
    simpa only [PreparedPoleBand.allSmallOrdinary, ordinaryPureData, h, ↓reduceIte] using hz

theorem PreparedPoleBand.allSmallProfiles_small (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) (p : Space a) (τ u : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ k, E.contactPower c k ≠ 0 →
      |E.contactCoefficient c k p * Real.rpow τ (E.contactPower c k : ℝ)| < δ)
    (hnum : ∀ k, |(E.numeratorProfiles c r).value p τ u k| < δ)
    (hpole : ∀ k, |(E.poleProfiles c large).value p τ u k| < δ) :
    ‖(E.allSmallProfiles c r large).value p τ u‖ < δ := by
  have ht := pureTimeProfiles_small (E.contactCoefficient c) (E.contactPower c) p τ u hδ hsmall
  simp only [PreparedPoleBand.allSmallProfiles, appendScalarProfiles_value]
  simp only [appendScalarProfiles]
  apply (pi_norm_lt_iff hδ).mpr
  intro k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [Fin.append_left] using (norm_le_pi_norm
      ((pureTimeProfiles (E.contactCoefficient c) (E.contactPower c)).value p τ u) k).trans_lt ht
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [Fin.append_right, Fin.append_left, Real.norm_eq_abs] using hnum k
    · simpa only [Fin.append_right, Real.norm_eq_abs] using hpole k

variable {d : ℕ} {A : PolynomialFieldFamily d a}

/-- The actual ordinary tuple lies in one compact box, independently of
the all-small tolerance and final far factor.
Source: 09-subdivision.tex:180–194,254–269. -/
theorem PreparedPoleBand.allSmallOrdinary_bound (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation) x,
      x ∈ preparedClockRegion P (E.preparation.cell c.val) →
      E.allSmallOrdinary c.val (fun l => x (Fin.castAdd 2 l)) ∈
        pureArgumentBox (E.preparation.prepared c.val).argumentCount (F.degree j.val) K := by
  obtain ⟨K, hK, hb⟩ := E.contactArguments_bound P
  refine ⟨K, hK, fun c x hx k => ?_⟩
  let Q := E.preparation.prepared c.val
  let p : Space a := fun l => x (Fin.castAdd 2 l)
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property Q
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [PreparedPoleBand.allSmallOrdinary, ordinaryPureData, PreparedPoleBand.contactCoefficient,
      PreparedPoleBand.contactPower, pureArgumentBound, Fin.append_left]
    change |if Q.argumentExponent k = 0 then Q.argumentCoefficient k p else 0| ≤ 1
    by_cases h : Q.argumentExponent k = 0
    · have harg := preparedClockPiece_bounded_arguments P
        (E.preparation.definableCell c.val) c.property Q x hx k
      simpa only [h, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one, ↓reduceIte, p] using harg
    · simp only [h, ↓reduceIte, abs_zero, zero_le_one]
  · simp only [PreparedPoleBand.allSmallOrdinary, ordinaryPureData, pureArgumentBound, Fin.append_right]
    change |if E.contactPower c.val (Fin.natAdd Q.argumentCount k) = 0 then
      E.contactCoefficient c.val (Fin.natAdd Q.argumentCount k) p else 0| ≤ K
    by_cases h : E.contactPower c.val (Fin.natAdd Q.argumentCount k) = 0
    · have harg := hb c (Fin.natAdd Q.argumentCount k) x hx
      simpa only [timeArgumentWeight, h, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero,
        mul_one, ↓reduceIte, p] using harg
    · simpa only [h, ↓reduceIte, abs_zero] using zero_le_one.trans hK

#print axioms PreparedPoleBand.contactPure_values
#print axioms PreparedPoleBand.allSmallInput_identity
#print axioms PreparedPoleBand.allSmallOrdinary_definable
#print axioms PreparedPoleBand.allSmallProfiles_small
#print axioms PreparedPoleBand.allSmallOrdinary_bound

end Hilbert16.ScalarSubdivision
