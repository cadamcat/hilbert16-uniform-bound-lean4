import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.FarContactSubdivision
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.LaterFrameBasic
import Hilbert16.TerminalModels.Pending.FramedPieceFormMono
/-! # Framed subdivisions of one piece at one tolerance

A piece has a framed subdivision at a tolerance when a finite physical
subdivision carries framed terminal alternatives. Such subdivisions
compose, pass to coarser frames, and glue along finite open covers.
Source: 09-subdivision.tex:115–145,233–254.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A finite subdivision of `Q` whose pieces carry framed terminal
alternatives at tolerance `η`. -/
def HasFramedSubdivision (Q : ScalarIdentityPiece A) (F : TerminalAnalyticFrame) (η : ℝ) :
    Prop :=
  ∃ D : ScalarPieceSubdivision Q, ∀ k, FramedPieceForm (D.piece k) F η

theorem HasFramedSubdivision.mono {Q : ScalarIdentityPiece A} {F G : TerminalAnalyticFrame}
    {η : ℝ} (hFG : FrameCoarser F G) (h : HasFramedSubdivision Q F η) :
    HasFramedSubdivision Q G η := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D, fun k => FramedPieceForm.mono hFG (hD k)⟩

theorem hasFramedSubdivision_of_form {Q : ScalarIdentityPiece A} {F : TerminalAnalyticFrame}
    {η : ℝ} (h : FramedPieceForm Q F η) : HasFramedSubdivision Q F η :=
  ⟨identityPieceSubdivision Q, fun _ => h⟩

/-- Framed subdivisions of the pieces of a subdivision compose. -/
theorem hasFramedSubdivision_of_subdivision {P : ScalarIdentityPiece A}
    {F : TerminalAnalyticFrame} {η : ℝ} (D : ScalarPieceSubdivision P)
    (h : ∀ k, HasFramedSubdivision (D.piece k) F η) : HasFramedSubdivision P F η :=
  D.exists_refine_property (fun Q => FramedPieceForm Q F η) h

/-- A piece with the same region but another chart may replace the piece. -/
theorem hasFramedSubdivision_of_region_eq {Q Q' : ScalarIdentityPiece A}
    {F : TerminalAnalyticFrame} {η : ℝ} (hreg : Q'.region = Q.region)
    (h : HasFramedSubdivision Q' F η) : HasFramedSubdivision Q F η := by
  obtain ⟨D, hD⟩ := h
  refine ⟨{
    count := D.count
    piece := D.piece
    subset := fun k => (D.subset k).trans hreg.le
    dense := fun p => ?_ }, hD⟩
  have h := D.dense p
  rwa [hreg] at h

/-- Framed subdivisions glue along a finite cover by open definable
subregions. -/
theorem hasFramedSubdivision_of_cover {P : ScalarIdentityPiece A} {F : TerminalAnalyticFrame}
    {η : ℝ} {n : ℕ} (U : Fin n → Set (Space (a + 2))) (hsub : ∀ i, U i ⊆ P.region)
    (hopen : ∀ i p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U i})
    (hdef : ∀ i, GloballySubanalytic (U i)) (hcover : P.region ⊆ ⋃ i, U i)
    (h : ∀ i, HasFramedSubdivision (restrictScalarPiece P (U i) (hsub i) (hopen i) (hdef i)) F η) :
    HasFramedSubdivision P F η := by
  refine hasFramedSubdivision_of_subdivision
    { count := n
      piece := fun i => restrictScalarPiece P (U i) (hsub i) (hopen i) (hdef i)
      subset := hsub
      dense := fun p z hz => ?_ } h
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz)
  exact mem_iUnion.mpr ⟨i, subset_closure hi⟩

/-- A later frame is a frame with framed subdivisions at every later
tolerance. -/
theorem hasLaterFrame_of_framed {P : ScalarIdentityPiece A} {ε : ℝ}
    (h : ∃ F : TerminalAnalyticFrame, ∀ η : ℝ, 0 < η → η ≤ ε → HasFramedSubdivision P F η) :
    HasLaterFrame P ε := h

#print axioms hasFramedSubdivision_of_cover
#print axioms hasFramedSubdivision_of_region_eq

end Hilbert16.TerminalModels
