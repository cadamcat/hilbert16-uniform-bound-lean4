import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.SmallTimeArguments
import Hilbert16.ScalarSubdivision.TimeContactSubdivision
/-! # Contact coverage for the nonzero powers of an actual preparation -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily parameterBase GloballySubanalytic)

variable {a N : ℕ} {C : Set (Space (a + 1))} {data : Fin N → Space (a + 1) → ℝ}

def preparedTimeIndices (Q : PreparedFamily C data) : Finset (Fin Q.argumentCount) :=
  Finset.univ.filter (fun j => Q.argumentExponent j ≠ 0)

def preparedTimeIndex (Q : PreparedFamily C data)
    (j : Fin (preparedTimeIndices Q).card) : Fin Q.argumentCount :=
  (((preparedTimeIndices Q).equivFin).symm j).val

theorem preparedTimeIndex_nonzero (Q : PreparedFamily C data)
    (j : Fin (preparedTimeIndices Q).card) : Q.argumentExponent (preparedTimeIndex Q j) ≠ 0 :=
  (Finset.mem_filter.mp (((preparedTimeIndices Q).equivFin).symm j).property).2

theorem preparedTimeIndex_covers (Q : PreparedFamily C data) (j : Fin Q.argumentCount)
    (hj : Q.argumentExponent j ≠ 0) :
    ∃ k, preparedTimeIndex Q k = j := by
  have hm : j ∈ preparedTimeIndices Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  refine ⟨(preparedTimeIndices Q).equivFin ⟨j, hm⟩, ?_⟩
  exact congrArg Subtype.val ((preparedTimeIndices Q).equivFin.symm_apply_apply ⟨j, hm⟩)

/-- Zero clock powers remain ordinary parameter arguments. Only the
nonzero clock powers enter this pure-time profile list. -/
def PreparedFamily.timeProfiles (Q : PreparedFamily C data) : ScalarProfiles a where
  count := (preparedTimeIndices Q).card
  coefficient j := Q.argumentCoefficient (preparedTimeIndex Q j)
  clockPower j := Q.argumentExponent (preparedTimeIndex Q j)
  statePower _ := 0
  nonconstant j := Or.inl (preparedTimeIndex_nonzero Q j)

variable {d : ℕ} {A : PolynomialFieldFamily d a}

/-- Actual prepared clock charts have a complete finite contact
subdivision of their nonzero-power argument slots. Constant-power slots
are never asked to become small. Source: 09-subdivision.tex:115–146. -/
theorem preparedContactSubdivision (P : ScalarIdentityPiece A) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C data) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    let T := preparedClockPiece P hC hopen Q
    ∃ D : ScalarPieceSubdivision T, ∀ k,
      ((D.piece k).coordinate = T.coordinate ∧ (D.piece k).scalar = T.scalar ∧
        ∀ x ∈ (D.piece k).region, ∀ l, Q.argumentExponent l ≠ 0 →
          timeArgumentWeight T (Q.argumentCoefficient l) (Q.argumentExponent l) x < δ) ∨
      ∃ l c, Q.argumentExponent l ≠ 0 ∧ 0 < c ∧
        D.piece k = pureTimeContactPiece T (Q.argumentDefinable l) (Q.argumentExponent l) c η := by
  classical
  dsimp only
  let T := preparedClockPiece P hC hopen Q
  let b := fun k : Fin (preparedTimeIndices Q).card => Q.argumentCoefficient (preparedTimeIndex Q k)
  let r := fun k : Fin (preparedTimeIndices Q).card => Q.argumentExponent (preparedTimeIndex Q k)
  have hb := fun k => Q.argumentDefinable (preparedTimeIndex Q k)
  have hbase : ∀ x ∈ T.region, (fun k => x (Fin.castAdd 2 k)) ∈ parameterBase C := by
    intro x hx
    refine ⟨(P.coordinate x).1, ?_⟩
    simpa only [clockBasePoint_eq] using hx.2
  have hbound (k : Fin (preparedTimeIndices Q).card) (x : Space (a + 2))
      (hx : x ∈ T.region) : timeArgumentWeight T (b k) (r k) x ≤ 1 := by
    have h := preparedClockPiece_bounded_arguments P hC hopen Q x hx
    have hj := h (preparedTimeIndex Q k)
    have hp : 0 < Real.rpow (T.coordinate x).1 (r k : ℝ) :=
      Real.rpow_pos_of_pos (T.positive_clock x hx) _
    change |b k (fun l => x (Fin.castAdd 2 l)) *
      Real.rpow (T.coordinate x).1 (r k : ℝ)| ≤ 1 at hj
    simpa only [timeArgumentWeight, abs_mul, abs_of_pos hp] using hj
  obtain ⟨D, hD⟩ := timeContactSubdivision T hb hbase r
    (preparedTimeIndex_nonzero Q) hδ (by norm_num : (0 : ℝ) < 1) hη hbound
  refine ⟨D, fun k => ?_⟩
  rcases hD k with hs | ⟨l, c, hc, heq⟩
  · left
    rw [hs]
    refine ⟨rfl, rfl, fun x hx l hl => ?_⟩
    obtain ⟨s, hsl⟩ := preparedTimeIndex_covers Q l hl
    have h := hx.2 s
    change timeArgumentWeight T (Q.argumentCoefficient (preparedTimeIndex Q s))
      (Q.argumentExponent (preparedTimeIndex Q s)) x < δ at h
    rwa [hsl] at h
  · exact Or.inr ⟨preparedTimeIndex Q l, c, preparedTimeIndex_nonzero Q l, hc, heq⟩

#print axioms PreparedFamily.timeProfiles
#print axioms preparedContactSubdivision

end Hilbert16.ScalarSubdivision
