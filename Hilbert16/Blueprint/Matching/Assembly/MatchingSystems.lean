import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Elimination.AbsoluteClosure
import Hilbert16.Blueprint.Matching.Assembly.RegularMatchingAtlas
import Hilbert16.Blueprint.Matching.WordData.MatchingComponentSeparation
import Hilbert16.Blueprint.Matching.WordData.MatchingOpenWordSystems
import Hilbert16.Blueprint.Matching.WordData.MatchingTargetRank
import Hilbert16.Blueprint.Matching.WordData.OpenWordAtlas
import Hilbert16.Blueprint.Matching.WordData.UsesCatalog
import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem
import Hilbert16.Blueprint.Subdivision.Covers.FiniteScalarBoxInduction
import Hilbert16.Blueprint.Subdivision.Covers.InitialForms
import Hilbert16.Blueprint.Subdivision.Covers.RationalScalarSubdivision
import Hilbert16.Blueprint.Subdivision.Covers.Regular3
import Hilbert16.Blueprint.Subdivision.Covers.ResonanceSubdivision
import Hilbert16.Blueprint.Subdivision.Covers.ResonantScalarRedo
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCoverRefinement
import Hilbert16.Blueprint.Subdivision.Covers.TerminalForms
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.GeometricTemplates
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Presentations

/-!
# `matching_systems`

One declaration of `Hilbert16.Blueprint.Matching.Assembly`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- Matching systems are assembled from the finite scalar subdivision,
independent terminal catalogs, retained word equations, the cyclic rank and
component arguments, and the full generated-system absolute-zero resolution.
Source: 11-counting.tex:221–247,249–538,704–936. -/
theorem matching_systems (d : ℕ) : ∃ A : MatchingAtlas d, A.AbsoluteZero := by
  let ε : ℝ := 1 / 100
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨a, A, S, hS⟩ := rational_scalar_subdivision d ε hε
  obtain ⟨_, _, _⟩ := finite_scalar_box_induction S ε hε hS
  obtain ⟨ε', hε', _, T, redo, hredo⟩ := resonant_scalar_redo A ε hε
  obtain ⟨S', _, templates, hcatalog⟩ :=
    terminal_prepared_catalog ε' hε' redo hredo
  obtain ⟨W, _⟩ := matching_open_word_systems templates hcatalog.some
  apply regular_matching_atlas W (matching_target_rank W) (matching_component_separation W)
  intro j
  exact Elimination.terminal_absolute_zero_closure _ _ _
    (W.word j).system (W.word j).terminal
