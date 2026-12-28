import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedContactSubdivision
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.SmallTimeArguments
/-! # Finite index of the pure-time children -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}
    {C : Set (Space (a + 1))} {data : Fin N → Space (a + 1) → ℝ}

/-- The pure-time children of one prepared contact subdivision are a finite
family of slots and heights. Every child is either the small-profile piece
or one member of that family, and every listed member occurs.
Source: 09-subdivision.tex:115–146. -/
theorem exists_preparedContact_slot_family
    (P : ScalarIdentityPiece A) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C data) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    let T := preparedClockPiece P hC hopen Q
    ∃ D : ScalarPieceSubdivision T,
      ∃ (t : ℕ) (slot : Fin t → Fin Q.argumentCount) (height : Fin t → ℝ),
        (∀ s, Q.argumentExponent (slot s) ≠ 0 ∧ 0 < height s) ∧
        (∀ k,
          ((D.piece k).coordinate = T.coordinate ∧ (D.piece k).scalar = T.scalar ∧
            ∀ x ∈ (D.piece k).region, ∀ l, Q.argumentExponent l ≠ 0 →
              timeArgumentWeight T (Q.argumentCoefficient l) (Q.argumentExponent l) x < δ) ∨
          ∃ s, D.piece k = pureTimeContactPiece T (Q.argumentDefinable (slot s))
            (Q.argumentExponent (slot s)) (height s) η) ∧
        (∀ s, ∃ k, D.piece k = pureTimeContactPiece T (Q.argumentDefinable (slot s))
          (Q.argumentExponent (slot s)) (height s) η) := by
  intro T
  classical
  have hcontact := preparedContactSubdivision P hC hopen Q hδ hη
  dsimp only at hcontact
  obtain ⟨D, hD⟩ := hcontact
  let isContact : Fin D.count → Prop := fun k =>
    ∃ l c, Q.argumentExponent l ≠ 0 ∧ 0 < c ∧
      D.piece k = pureTimeContactPiece T (Q.argumentDefinable l) (Q.argumentExponent l) c η
  have hdec : DecidablePred isContact := fun _ => Classical.propDecidable _
  let S : Finset (Fin D.count) := @Finset.filter _ isContact hdec Finset.univ
  let t := S.card
  let e := S.equivFin
  let idx (s : Fin t) : Fin D.count := (e.symm s).1
  have hidx (s : Fin t) : isContact (idx s) := (Finset.mem_filter.mp (e.symm s).2).2
  let slot (s : Fin t) : Fin Q.argumentCount := Classical.choose (hidx s)
  have hslot (s : Fin t) : ∃ c, Q.argumentExponent (slot s) ≠ 0 ∧ 0 < c ∧
      D.piece (idx s) = pureTimeContactPiece T (Q.argumentDefinable (slot s))
        (Q.argumentExponent (slot s)) c η :=
    Classical.choose_spec (hidx s)
  let height (s : Fin t) : ℝ := Classical.choose (hslot s)
  have hheight (s : Fin t) : Q.argumentExponent (slot s) ≠ 0 ∧ 0 < height s ∧
      D.piece (idx s) = pureTimeContactPiece T (Q.argumentDefinable (slot s))
        (Q.argumentExponent (slot s)) (height s) η :=
    Classical.choose_spec (hslot s)
  refine ⟨D, t, slot, height, fun s => ⟨(hheight s).1, (hheight s).2.1⟩, ?_, ?_⟩
  · intro k
    rcases hD k with hsmall | ⟨l, c, hl, hc, heq⟩
    · exact Or.inl hsmall
    · right
      have hk : isContact k := ⟨l, c, hl, hc, heq⟩
      have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      refine ⟨e ⟨k, hmem⟩, ?_⟩
      have hidxEq : idx (e ⟨k, hmem⟩) = k :=
        congrArg Subtype.val (e.symm_apply_apply ⟨k, hmem⟩)
      have hpiece := (hheight (e ⟨k, hmem⟩)).2.2
      rw [hidxEq] at hpiece
      exact hpiece
  · intro s
    exact ⟨idx s, (hheight s).2.2⟩

#print axioms exists_preparedContact_slot_family

end Hilbert16.ScalarSubdivision
