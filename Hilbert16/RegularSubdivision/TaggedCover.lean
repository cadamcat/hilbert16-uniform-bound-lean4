import Hilbert16.RegularSubdivision.Init.InitialScalarCover
import Hilbert16.RegularSubdivision.Box.RankStepCases
import Hilbert16.RegularSubdivision.Pending.RootBoxChoice
import Hilbert16.RegularSubdivision.Pending.AnnulusRegionChoice
import Hilbert16.ScalarSubdivision.NormalizedRationalBounds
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

end Hilbert16.RegularSubdivision
