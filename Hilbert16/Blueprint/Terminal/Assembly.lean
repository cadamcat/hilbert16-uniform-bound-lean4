import Hilbert16.Blueprint.Subdivision.Boundary.BoundaryEvents
import Hilbert16.Blueprint.Subdivision.Covers.Regular3
import Hilbert16.Blueprint.Subdivision.Covers.ResonanceSubdivision
import Hilbert16.Blueprint.Subdivision.Covers.ScalarBoundaryEvents
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCoverRefinement
import Hilbert16.Blueprint.Subdivision.Covers.TerminalForms
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.GeometricTemplates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ConnectorCatalog
import Hilbert16.Blueprint.Terminal.Cases.PolynomialConnectorCatalog
import Hilbert16.Blueprint.Terminal.Cases.Single
import Hilbert16.Blueprint.Terminal.Cases.TerminalBoxKernels
import Hilbert16.Blueprint.Terminal.Cases.TerminalCatalogAssembly
import Hilbert16.Blueprint.Terminal.Cases.TerminalConstantState
import Hilbert16.Blueprint.Terminal.Cases.TerminalLogarithmicAnnuli
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceSplit
import Hilbert16.Blueprint.Terminal.Cases.TerminalPowerAnnuli
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.FramedScalarCover
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame2
import Hilbert16.Blueprint.Terminal.SplitRefinement
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
/-! # Assembly of the fixed terminal catalog -/

noncomputable section

namespace Hilbert16.Blueprint

/-- The selected framed alternatives are genuine terminal scalar forms. -/
theorem FramedScalarCover.terminalForms {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} {F : TerminalAnalyticFrame} {ε : ℝ}
    (C : FramedScalarCover S F ε) : S.TerminalForms ε := by
  intro j
  cases hb : C.box j with
  | some B => exact Or.inr (Or.inl ⟨B⟩)
  | none =>
    cases ha : C.annulus j with
    | some N => exact Or.inr (Or.inr ⟨N⟩)
    | none => exact Or.inl (C.zero j hb ha).1

/-- Fix a finite analytic frame, then choose geometric smallness once for
all scalar cases. The box and power-annulus cases refine their pieces by
further subanalytic cuts; the refined cover keeps its forms and catalogs.
Only afterward select the word templates and kernels.
Source: 09-subdivision.tex:746–795; 10-terminal.tex:9–49,64–80. -/
theorem terminal_prepared_catalog {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (ε : ℝ) (hε : 0 < ε)
    (R : ResonanceSubdivision S ε) (hR : R.Regular) :
    ∃ S' : ScalarCover A, Nonempty (ScalarCoverRefinement S S') ∧
      ∃ T : GeometricTemplates S', Nonempty (TerminalCatalog T) := by
  classical
  obtain ⟨F, hframe⟩ := Packages.terminal_analytic_frame ε hε R hR
  obtain ⟨ηb, hηb, hbox⟩ := Packages.terminal_box_kernels F
  obtain ⟨ηp, hηp, hpower⟩ := Packages.terminal_power_annuli F
  obtain ⟨ηl, hηl, hlog⟩ := Packages.terminal_logarithmic_annuli F
  let η := min ε (min ηb (min ηp ηl))
  have hη : 0 < η := lt_min hε (lt_min hηb (lt_min hηp hηl))
  have hηε : η ≤ ε := min_le_left _ _
  have hηb' : η ≤ ηb := (min_le_right _ _).trans (min_le_left _ _)
  have hηp' : η ≤ ηp :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηl' : η ≤ ηl :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨S', href, hframed⟩ := hframe η hη hηε
  let framed := hframed.some
  have splits : ∀ j, Nonempty (TerminalPieceSplit (S'.piece j) η) := by
    intro j
    cases hb : framed.box j with
    | some B =>
      exact hbox d a A (S'.piece j) η hη hηb' B (framed.box_fits j B hb)
        (framed.box_amplitude j B hb) (framed.box_atlas j B hb)
    | none =>
      cases ha : framed.annulus j with
      | none =>
        obtain ⟨C⟩ := Packages.terminal_constant_state (S'.piece j)
          (framed.zero j hb ha).1 (framed.zero j hb ha).2
        exact ⟨TerminalPieceSplit.single (Or.inl (framed.zero j hb ha).1) C⟩
      | some N =>
        by_cases hm : N.statePower = 1
        · by_cases hl : N.clockPower = 0
          · obtain ⟨C⟩ := hlog d a A (S'.piece j) η hη hηl' N (framed.annulus_fits j N ha)
              hm hl (framed.annulus_atlas j N ha)
            exact ⟨TerminalPieceSplit.single (Or.inr (Or.inr ⟨N⟩)) C⟩
          · exact hpower d a A (S'.piece j) η hη hηp' N
              (framed.annulus_fits j N ha) (framed.annulus_amplitude j N ha) (Or.inr hl)
              (framed.annulus_atlas j N ha)
        · exact hpower d a A (S'.piece j) η hη hηp' N
            (framed.annulus_fits j N ha) (framed.annulus_amplitude j N ha) (Or.inl hm)
            (framed.annulus_atlas j N ha)
  obtain ⟨S'', ⟨href'⟩, hforms'', ⟨pieces⟩⟩ :=
    ScalarCover.exists_split_refinement S' η (fun j => (splits j).some)
  obtain ⟨N, hevents⟩ := Packages.scalar_boundary_events S''
  obtain ⟨T, hcatalog⟩ := Packages.terminal_catalog_assembly S'' η hη hforms'' N
    hevents.some pieces (Packages.polynomial_connector_catalog d).some
  exact ⟨S'', ⟨href.some.trans href'⟩, T, hcatalog⟩

#print axioms FramedScalarCover.terminalForms
#print axioms terminal_prepared_catalog

end Hilbert16.Blueprint
