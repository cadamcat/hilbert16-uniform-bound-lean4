import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.PureTimeContact
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.SmallTimeArguments
/-! # Complete finite contact coverage of bounded pure-time arguments -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}

/-- Bounded pure-time arguments with nonzero powers have a complete
finite physical subdivision. Each piece either retains the clock with
all arguments small, or uses an actual contact chart selected by one
nonsmall argument. The relative contact width is prescribed in advance.
Source: 09-subdivision.tex:115–146. -/
theorem timeContactSubdivision (P : ScalarIdentityPiece A)
    {B : Set (Space a)} {b : Fin N → Space a → ℝ} (hb : ∀ j, GloballySubanalyticOn B (b j))
    (hbase : ∀ x ∈ P.region, (fun k => x (Fin.castAdd 2 k)) ∈ B)
    (r : Fin N → ℚ) (hr : ∀ j, r j ≠ 0)
    {δ M η : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hη : 0 < η)
    (hbound : ∀ j x, x ∈ P.region → timeArgumentWeight P (b j) (r j) x ≤ M) :
    ∃ D : ScalarPieceSubdivision P, ∀ k,
      D.piece k = smallTimeArgumentsPiece P hb hbase r δ ∨
        ∃ j c, 0 < c ∧ D.piece k = pureTimeContactPiece P (hb j) (r j) c η := by
  classical
  choose q c hc hcover using (fun j =>
    exists_pureTimeContactPieces P (hb j) (r j) (hr j) hδ hM hη)
  let I := Unit ⊕ ((j : Fin N) × Fin (q j))
  let Q : I → ScalarIdentityPiece A := Sum.elim
    (fun _ => smallTimeArgumentsPiece P hb hbase r δ)
    (fun v => pureTimeContactPiece P (hb v.1) (r v.1) (c v.1 v.2) η)
  have hsub (v : I) : (Q v).region ⊆ P.region := by
    cases v with
    | inl v => exact fun _ hx => hx.1
    | inr v => exact fun _ hx => hx.1
  have hfull (x : Space (a + 2)) (hx : x ∈ P.region) : ∃ v : I, x ∈ (Q v).region := by
    by_cases hs : ∀ j, timeArgumentWeight P (b j) (r j) x < δ
    · exact ⟨Sum.inl (), hx, hs⟩
    · have hsel : ∃ j, δ ≤ timeArgumentWeight P (b j) (r j) x := by
        simpa only [not_forall, not_lt] using hs
      obtain ⟨j, hj⟩ := hsel
      obtain ⟨k, hk⟩ := hcover j x hx (hbase x hx) hj (hbound j x hx)
      exact ⟨Sum.inr ⟨j, k⟩, hk⟩
  let e := Fintype.equivFin I
  let D : ScalarPieceSubdivision P := {
    count := Fintype.card I
    piece := fun k => Q (e.symm k)
    subset := fun k => hsub (e.symm k)
    dense := by
      intro p z hz
      obtain ⟨v, hv⟩ := hfull (Fin.append p (planeCoordinates z)) hz
      refine mem_iUnion.mpr ⟨e v, subset_closure ?_⟩
      change Fin.append p (planeCoordinates z) ∈ (Q (e.symm (e v))).region
      rwa [e.symm_apply_apply] }
  refine ⟨D, fun k => ?_⟩
  rcases hv : e.symm k with v | ⟨j, s⟩
  · left
    change Q (e.symm k) = _
    rw [hv]
    rfl
  · right
    refine ⟨j, c j s, hc j s, ?_⟩
    change Q (e.symm k) = _
    rw [hv]
    rfl

#print axioms timeContactSubdivision

end Hilbert16.ScalarSubdivision
