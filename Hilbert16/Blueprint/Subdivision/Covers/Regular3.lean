import Hilbert16.Blueprint.Subdivision.Covers.Regular
import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.Covers.ResonanceSubdivision
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Graphs.FiniteJetGraphs

/-!
# `ResonanceSubdivision.Regular`

One declaration of `Hilbert16.Blueprint.Subdivision.Covers`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.Graphs

/-- A resonance subdivision is in the regular regime when the tolerance is at
most `1 / 4`, every non-annular piece is either a constant-state piece with a
literal state atlas or a `Regular` terminal box with a literal chart atlas,
and every annulus is `Regular` with a literal chart atlas and tolerance small
relative to `rateMargin` and the amplitude/generator slopes in the linear
zero-time case.
Source: 09-subdivision.tex:50–67,370–378,597–650,749–760. -/
def ResonanceSubdivision.Regular {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} {ε : ℝ} (R : ResonanceSubdivision S ε) : Prop :=
  ε ≤ 1 / 4 ∧
  (∀ j, R.annulus j = none →
    ((∀ x ∈ (R.cover.piece j).region,
      (R.cover.piece j).scalar (fun i => x (Fin.castAdd 2 i))
        ((R.cover.piece j).coordinate x) = 0) ∧
      (R.cover.piece j).HasLiteralStateAtlas) ∨
      ∃ B : TerminalBoxForm (R.cover.piece j) ε,
        B.Regular ∧ (R.cover.piece j).HasLiteralChartAtlas) ∧
  (∀ j (N : AnnulusForm (R.cover.piece j) ε), R.annulus j = some N →
    N.Regular ∧ (R.cover.piece j).HasLiteralChartAtlas ∧
    (N.statePower = 1 → N.clockPower = 0 →
      ∀ x ∈ (R.cover.piece j).region,
        4 * ε * |N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ R.rateMargin ∧
        ∀ q, N.profiles.clockPower q ≠ 0 →
          4 * ε * |(N.profiles.statePower q : ℝ) *
            N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ R.rateMargin))
