import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Preparation.Statements

/-!
# `FramedScalarCover`

One declaration of `Hilbert16.Blueprint.Terminal.Smallness`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Selected forms, rather than all possible representations of a field,
obey the fixed finite analytic frame. Their parameter amplitudes are globally
subanalytic on their pieces, as all prepared coefficient data are, so that
later cuts at thresholds of subanalytic magnitudes such as `Bτ^λ` are
subanalytic. Source: 09-subdivision.tex:50–67; 10-terminal.tex:350–356. -/
structure FramedScalarCover {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (F : TerminalAnalyticFrame) (ε : ℝ) where
  box : ∀ j, Option (TerminalBoxForm (S.piece j) ε)
  annulus : ∀ j, Option (AnnulusForm (S.piece j) ε)
  zero : ∀ j, box j = none → annulus j = none →
    (∀ x ∈ (S.piece j).region,
      (S.piece j).scalar (fun i => x (Fin.castAdd 2 i)) ((S.piece j).coordinate x) = 0) ∧
    (S.piece j).HasLiteralStateAtlas
  box_fits : ∀ j N, box j = some N → N.FitsFrame F
  box_atlas : ∀ j N, box j = some N → (S.piece j).HasLiteralChartAtlas
  annulus_fits : ∀ j N, annulus j = some N → N.FitsFrame F
  annulus_atlas : ∀ j N, annulus j = some N → (S.piece j).HasLiteralChartAtlas
  box_amplitude : ∀ j N, box j = some N →
    Preparation.GloballySubanalyticOn (S.piece j).region
      (fun x => N.amplitude (fun i => x (Fin.castAdd 2 i)))
  annulus_amplitude : ∀ j N, annulus j = some N →
    Preparation.GloballySubanalyticOn (S.piece j).region
      (fun x => N.amplitude (fun i => x (Fin.castAdd 2 i)))
