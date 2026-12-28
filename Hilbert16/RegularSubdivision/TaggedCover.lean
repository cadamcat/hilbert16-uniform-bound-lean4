import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.DerivativeDefinability
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.FiniteScalarBoxInduction
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.Init.InitialScalarCover
import Hilbert16.RegularSubdivision.Pending.AnnulusRegionChoice
import Hilbert16.RegularSubdivision.Pending.RootBoxChoice
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.NormalizedRationalBounds
import Hilbert16.ScalarSubdivision.RationalJetFormula
import Hilbert16.TerminalModels.BoxDataChoice
/-! # Regular covers whose linear annuli are tagged before the tolerance

At every tolerance the regular box induction gives a cover by constant-state
pieces, terminal boxes with state rooms and annuli with definable data.
Every linear zero-time annulus comes from the initial pole split: its profile
exponents lie in one finite list and it lies, in the same chart, in one of
finitely many prepared pole-band pieces, all fixed before the tolerance.
Source: 09-subdivision.tex:207–292,556–558.
-/

noncomputable section

namespace Hilbert16.RegularSubdivision

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- An annulus that is never linear with time exponent zero carries every tag. -/
theorem RegAnn.tagAnn {P : ScalarIdentityPiece A} {ε : ℝ} (h : RegAnn P ε)
    (W : Set (ScalarIdentityPiece A)) (L : Set (ℚ × ℚ)) : TagAnn P ε W L := by
  obtain ⟨N, ho, hc, hlin⟩ := h
  exact ⟨N, ho, hc, fun hs ht => absurd ht (hlin hs)⟩

/-- A constant-state piece, a terminal box with state room, or a tagged annulus. -/
def TaggedPiece (P : ScalarIdentityPiece A) (ε : ℝ) (W : Set (ScalarIdentityPiece A))
    (L : Set (ℚ × ℚ)) : Prop :=
  (∀ x ∈ P.region, P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0) ∨
    RegBox P ε ∨ TagAnn P ε W L

/-- Regular covers at every tolerance with tags fixed before the tolerance.
Source: 09-subdivision.tex:207–292,343–595. -/
theorem exists_tagged_cover (A : PolynomialFieldFamily d a) :
    ∃ (W : Set (ScalarIdentityPiece A)) (L : Set (ℚ × ℚ)), W.Finite ∧ L.Finite ∧
      (∀ Q ∈ W, PreparedBandPiece Q) ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ T : ScalarCover A, ∀ k, TaggedPiece (T.piece k) ε W L := by
  classical
  obtain ⟨W, L, hW, hL, hband, hcover⟩ := exists_initial_scalar_cover_tagged rational_jet_formula
    normalized_rational_upper_bound A
  refine ⟨W, L, hW, hL, hband, fun {ε} hε => ?_⟩
  obtain ⟨S, hS⟩ := hcover hε
  have hpieces (j : Fin S.count) : ∃ D : ScalarPieceSubdivision (S.piece j),
      ∀ k, TaggedPiece (D.piece k) ε W L := by
    rcases hS j with hz | ⟨B, hB⟩ | ha
    · exact ⟨identityPieceSubdivision_reg _, fun _ => Or.inl hz⟩
    · obtain ⟨s, hs⟩ := exists_initial_scalarBoxState_reg _ B hB
      rw [← hs]
      refine exists_terminalSubdivision_of_rank_reg ScalarBoxState_reg.piece
        ScalarBoxState_reg.rank_reg (fun P => TaggedPiece P ε W L) (fun t => ?_) s
      obtain ⟨D, hD⟩ := scalarBoxState_terminal_or_lower_rank_reg t ε hε
      refine ⟨D, fun k => ?_⟩
      rcases hD k with (hz | hb | hr) | hlow
      · exact Or.inl (Or.inl hz)
      · exact Or.inl (Or.inr (Or.inl hb))
      · exact Or.inl (Or.inr (Or.inr (hr.tagAnn W L)))
      · exact Or.inr hlow
    · exact ⟨identityPieceSubdivision_reg _, fun _ => Or.inr (Or.inr ha)⟩
  choose D hD using hpieces
  refine ⟨assembledCover S D, fun k => ?_⟩
  let e := Fintype.equivFin ((j : Fin S.count) × Fin (D j).count)
  exact hD (e.symm k).1 (e.symm k).2

end Hilbert16.RegularSubdivision
