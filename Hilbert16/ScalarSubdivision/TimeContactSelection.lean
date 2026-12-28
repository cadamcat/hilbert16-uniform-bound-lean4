import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.SmallTimeArguments
import Hilbert16.ScalarSubdivision.TimeContactSubdivision
/-! # Contact subdivision with zero time powers retained as ordinary data -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {N : ℕ}

def nonzeroTimeIndices (r : Fin N → ℚ) : Finset (Fin N) :=
  Finset.univ.filter (fun j => r j ≠ 0)

def nonzeroTimeIndex (r : Fin N → ℚ) (k : Fin (nonzeroTimeIndices r).card) : Fin N :=
  (((nonzeroTimeIndices r).equivFin).symm k).val

theorem nonzeroTimeIndex_nonzero (r : Fin N → ℚ) (k : Fin (nonzeroTimeIndices r).card) :
    r (nonzeroTimeIndex r k) ≠ 0 :=
  (Finset.mem_filter.mp (((nonzeroTimeIndices r).equivFin).symm k).property).2

theorem nonzeroTimeIndex_covers (r : Fin N → ℚ) (j : Fin N) (hj : r j ≠ 0) :
    ∃ k, nonzeroTimeIndex r k = j := by
  have hm : j ∈ nonzeroTimeIndices r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  refine ⟨(nonzeroTimeIndices r).equivFin ⟨j, hm⟩, ?_⟩
  exact congrArg Subtype.val ((nonzeroTimeIndices r).equivFin.symm_apply_apply ⟨j, hm⟩)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A finite bounded family may include zero clock powers. Only the
nonzero powers select contact charts or need become small; the remaining
arguments are retained as bounded ordinary parameters.
Source: 09-subdivision.tex:115–146. -/
theorem timeContactSubdivision_with_zero_powers (P : ScalarIdentityPiece A)
    {B : Set (Space a)} {b : Fin N → Space a → ℝ} (hb : ∀ j, GloballySubanalyticOn B (b j))
    (hbase : ∀ x ∈ P.region, (fun k => x (Fin.castAdd 2 k)) ∈ B) (r : Fin N → ℚ)
    {δ M η : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hη : 0 < η)
    (hbound : ∀ j x, x ∈ P.region → timeArgumentWeight P (b j) (r j) x ≤ M) :
    ∃ D : ScalarPieceSubdivision P, ∀ k,
      ((D.piece k).coordinate = P.coordinate ∧ (D.piece k).scalar = P.scalar ∧
        ∀ x ∈ (D.piece k).region, ∀ j, r j ≠ 0 → timeArgumentWeight P (b j) (r j) x < δ) ∨
      ∃ j c, r j ≠ 0 ∧ 0 < c ∧ D.piece k = pureTimeContactPiece P (hb j) (r j) c η := by
  classical
  let b' := fun k : Fin (nonzeroTimeIndices r).card => b (nonzeroTimeIndex r k)
  let r' := fun k : Fin (nonzeroTimeIndices r).card => r (nonzeroTimeIndex r k)
  have hb' := fun k => hb (nonzeroTimeIndex r k)
  obtain ⟨D, hD⟩ := timeContactSubdivision P hb' hbase r' (nonzeroTimeIndex_nonzero r)
    hδ hM hη (fun k x hx => hbound (nonzeroTimeIndex r k) x hx)
  refine ⟨D, fun k => ?_⟩
  rcases hD k with hs | ⟨j, c, hc, heq⟩
  · left
    rw [hs]
    refine ⟨rfl, rfl, fun x hx j hj => ?_⟩
    obtain ⟨s, hsj⟩ := nonzeroTimeIndex_covers r j hj
    have h := hx.2 s
    change timeArgumentWeight P (b (nonzeroTimeIndex r s)) (r (nonzeroTimeIndex r s)) x < δ at h
    rwa [hsj] at h
  · exact Or.inr ⟨nonzeroTimeIndex r j, c, nonzeroTimeIndex_nonzero r j, hc, heq⟩

#print axioms nonzeroTimeIndex_covers
#print axioms timeContactSubdivision_with_zero_powers

end Hilbert16.ScalarSubdivision
