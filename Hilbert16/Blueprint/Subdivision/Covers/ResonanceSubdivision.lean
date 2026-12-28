import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCoverRefinement
import Hilbert16.Blueprint.Subdivision.Covers.TerminalForms
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Graphs.FiniteJetGraphs

/-!
# `ResonanceSubdivision`

One declaration of `Hilbert16.Blueprint.Subdivision.Covers`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.Graphs

/-- Final linear annuli exclude all nonzero generator resonances by fixed
positive rate margins. The redo uses the exact rational weight of an old
resonance and is recorded as a physical coordinate identity.
Source: 09-subdivision.tex:556–650. -/
structure ResonanceSubdivision {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (ε : ℝ) where
  cover : ScalarCover A
  refinement : ScalarCoverRefinement S cover
  forms : cover.TerminalForms ε
  rateMargin : ℝ
  rateMargin_positive : 0 < rateMargin
  redoCount : Fin cover.count → ℕ
  redo_once : ∀ j, redoCount j ≤ 1
  weight : Fin cover.count → ℚ
  weightedState : Fin cover.count → Space (a + 2) → ℝ
  weighting_identity : ∀ j x, x ∈ (cover.piece j).region → redoCount j = 1 →
    weightedState j x = ((S.piece (refinement.parent j)).coordinate x).2 /
      Real.rpow ((S.piece (refinement.parent j)).coordinate x).1 (weight j : ℝ)
  annulus : ∀ j, Option (AnnulusForm (cover.piece j) ε)
  other_cases : ∀ j, annulus j = none →
    (∀ x ∈ (cover.piece j).region,
      (cover.piece j).scalar (fun i => x (Fin.castAdd 2 i)) ((cover.piece j).coordinate x) = 0) ∨
        Nonempty (TerminalBoxForm (cover.piece j) ε)
  no_second_resonance : ∀ j (N : AnnulusForm (cover.piece j) ε), annulus j = some N →
    N.statePower = 1 → N.clockPower = 0 →
    ∀ x ∈ (cover.piece j).region, ∀ q, N.profiles.clockPower q ≠ 0 →
      rateMargin ≤ |(N.profiles.clockPower q : ℝ) +
        (N.profiles.statePower q : ℝ) * N.amplitude (fun i => x (Fin.castAdd 2 i))|
