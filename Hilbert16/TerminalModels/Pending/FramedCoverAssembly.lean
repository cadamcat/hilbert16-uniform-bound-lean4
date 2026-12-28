import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.FramedScalarCover
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.TerminalModels.LaterFrameBasic
/-! # Framed covers assembled from framed piece subdivisions -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision

/- Proof sketch. Every piece of `assembledCover S D` is definitionally a piece
`(D j).piece i` (index through `Fintype.equivFin` of the sigma type, as in
`assembled_leaf` of TerminalLaterMixed.lean). With `Classical.propDecidable`,
let `box k` be `some` of a chosen fitted box when the box alternative of
`h j i` holds and `none` otherwise; let `annulus k` be `some` of a chosen
fitted annulus when no box was chosen and the annulus alternative holds.
`zero` follows from the remaining alternative; `box_fits`, `annulus_fits` and
the amplitude fields from `Classical.choose_spec`. -/
theorem framed_cover_of_piece_forms {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (F : TerminalAnalyticFrame) (η : ℝ)
    (D : ∀ j, ScalarPieceSubdivision (S.piece j))
    (h : ∀ j k, DefinableFramedPieceForm ((D j).piece k) F η) :
    Nonempty (FramedScalarCover (assembledCover S D) F η) := by
  classical
  let S' := assembledCover S D
  have assembled_leaf (k : Fin S'.count) :
      ∃ (j : Fin S.count) (i : Fin (D j).count),
        S'.piece k = (D j).piece i := by
    let I := (j : Fin S.count) × Fin (D j).count
    let e := Fintype.equivFin I
    exact ⟨(e.symm k).1, (e.symm k).2, rfl⟩
  have hex (k : Fin S'.count) :
      ∃ p : Option (TerminalBoxForm (S'.piece k) η) ×
          Option (AnnulusForm (S'.piece k) η),
        (∀ N, p.1 = some N → N.FitsFrame F ∧ (S'.piece k).HasLiteralChartAtlas ∧
          Preparation.GloballySubanalyticOn (S'.piece k).region
            (fun x => N.amplitude (fun i => x (Fin.castAdd 2 i)))) ∧
        (∀ N, p.2 = some N → N.FitsFrame F ∧ (S'.piece k).HasLiteralChartAtlas ∧
          Preparation.GloballySubanalyticOn (S'.piece k).region
            (fun x => N.amplitude (fun i => x (Fin.castAdd 2 i)))) ∧
        (p.1 = none → p.2 = none →
          (∀ x ∈ (S'.piece k).region,
            (S'.piece k).scalar (fun i => x (Fin.castAdd 2 i))
              ((S'.piece k).coordinate x) = 0) ∧
          (S'.piece k).HasLiteralStateAtlas) := by
    obtain ⟨j, i, heq⟩ := assembled_leaf k
    have hk : DefinableFramedPieceForm (S'.piece k) F η := heq.symm ▸ h j i
    rcases hk with hzero | hbox | hannulus
    · refine ⟨(none, none), ?_, ?_, ?_⟩
      · intro N hsome
        simp at hsome
      · intro N hsome
        simp at hsome
      · intro _ _
        exact hzero
    · rcases hbox with ⟨N, hfit⟩
      refine ⟨(some N, none), ?_, ?_, ?_⟩
      · intro M hsome
        injection hsome with hNM
        subst M
        exact hfit
      · intro M hsome
        simp at hsome
      · intro hboxnone _
        simp at hboxnone
    · rcases hannulus with ⟨N, hfit⟩
      refine ⟨(none, some N), ?_, ?_, ?_⟩
      · intro M hsome
        simp at hsome
      · intro M hsome
        injection hsome with hNM
        subst M
        exact hfit
      · intro _ hannone
        simp at hannone
  choose p hspec using hex
  refine ⟨{
    box := fun k => (p k).1
    annulus := fun k => (p k).2
    zero := ?_
    box_fits := ?_
    box_atlas := ?_
    annulus_fits := ?_
    annulus_atlas := ?_
    box_amplitude := ?_
    annulus_amplitude := ?_
  }⟩
  · intro k hbox hann
    exact (hspec k).2.2 hbox hann
  · intro k N hsome
    exact ((hspec k).1 N hsome).1
  · intro k N hsome
    exact ((hspec k).1 N hsome).2.1
  · intro k N hsome
    exact ((hspec k).2.1 N hsome).1
  · intro k N hsome
    exact ((hspec k).2.1 N hsome).2.1
  · intro k N hsome
    exact ((hspec k).1 N hsome).2.2
  · intro k N hsome
    exact ((hspec k).2.1 N hsome).2.2

end Hilbert16.TerminalModels
