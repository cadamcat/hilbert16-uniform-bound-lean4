import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.TerminalModels.CommonCoarserFrame
import Hilbert16.TerminalModels.LaterFrameBasic
import Hilbert16.TerminalModels.Pending.FramedPieceFormMono
/-! # Later frames pass from the pieces of a subdivision to the piece -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A finite subdivision whose pieces have later frames gives the piece a
later frame: take a common coarser frame (`exists_common_coarser_frame`),
move each piece form to it (`FramedPieceForm.mono`), and compose the
subdivisions (as in `exists_contact_clock_bin_frame`, MixedSignFrames.lean).
Source: 09-subdivision.tex:115–145. -/
theorem hasLaterFrame_of_subdivision {P : ScalarIdentityPiece A} {ε : ℝ}
    (D : ScalarPieceSubdivision P) (h : ∀ k, HasLaterFrame (D.piece k) ε) :
    HasLaterFrame P ε := by
  classical
  choose F hF using h
  obtain ⟨G, hG⟩ := exists_common_coarser_frame F
  refine ⟨G, ?_⟩
  intro η hη0 hηε
  have hbins (j : Fin D.count) :
      ∃ E : ScalarPieceSubdivision (D.piece j), ∀ t, FramedPieceForm (E.piece t) G η := by
    obtain ⟨E, hE⟩ := hF j η hη0 hηε
    exact ⟨E, fun t => FramedPieceForm.mono (hG j) (hE t)⟩
  choose E hE using hbins
  let I := (j : Fin D.count) × Fin (E j).count
  let e := Fintype.equivFin I
  let Qk (t : Fin (Fintype.card I)) := (E (e.symm t).1).piece (e.symm t).2
  refine ⟨{
    count := Fintype.card I
    piece := Qk
    subset := fun t =>
      ((E (e.symm t).1).subset (e.symm t).2).trans (D.subset (e.symm t).1)
    dense := ?_ }, ?_⟩
  · intro p z hz
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (D.dense p hz)
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp ((E j).closure_subset p hj)
    refine Set.mem_iUnion.mpr ⟨e ⟨j, l⟩, ?_⟩
    have hQ : Qk (e ⟨j, l⟩) = (E j).piece l :=
      congrArg (fun t : I => (E t.1).piece t.2) (e.symm_apply_apply ⟨j, l⟩)
    change z ∈ closure {w | Fin.append p (planeCoordinates w) ∈ (Qk (e ⟨j, l⟩)).region}
    rwa [hQ]
  · intro t
    exact hE (e.symm t).1 (e.symm t).2

end Hilbert16.TerminalModels
