import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.WordData.WordEndpointPair
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge

/-!
# `WordMatchingSystem`

One declaration of `Hilbert16.Blueprint.Matching.WordData`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- One fixed word. Physical endpoints are independent unknowns, and all
endpoint-dependent normalizations occupy the retained auxiliary graph block.
Source: 11-counting.tex:249–430. -/
structure WordMatchingSystem where
  links : ℕ
  nonempty : 0 < links
  letter : Fin links → TerminalLetter
  parameters : ℕ
  auxiliary : ℕ
  parameter : PolynomialVectorField → Space parameters
  parameterBlock : ∀ j, Space parameters →L[ℝ] Space (letter j).parameterCount
  parameter_identity : ∀ V j, parameterBlock j (parameter V) = (letter j).parameter V
  graph : RegularGraph (parameters + 2 * links) auxiliary
  argumentSlot : ∀ j, Fin (letter j).argumentCount ↪ Fin auxiliary
  outputSlot : Fin links ↪ Fin auxiliary
  output_identity : ∀ p e, Fin.append p e ∈ graph.base → ∀ j,
    graph.branch (Fin.append p e) (outputSlot j) =
      (letter j).presentation.outputCoordinate (Fin.append (parameterBlock j p) (wordEndpointPair e j))
  base_admissible : ∀ p e, Fin.append p e ∈ graph.base → ∀ j,
    Fin.append (parameterBlock j p) (wordEndpointPair e j) ∈ (letter j).presentation.arguments.base
  argument_identity : ∀ p e, Fin.append p e ∈ graph.base → ∀ j,
    (fun l => graph.branch (Fin.append p e) (argumentSlot j l)) =
      (letter j).presentation.arguments.branch
        (Fin.append (parameterBlock j p) (wordEndpointPair e j))
  system : OpenSystem parameters (2 * links + auxiliary) (links + auxiliary)
  terminal : TerminalSystem system
  domain_graph : ∀ p e v, Fin.append p (Fin.append e v) ∈ system.domain →
    Fin.append (Fin.append p e) v ∈ graph.ambient
  equations : ∀ p e v, Fin.append p (Fin.append e v) ∈ system.domain →
    system.equation (Fin.append p (Fin.append e v)) =
      Fin.append
        (fun j => v (outputSlot j) -
          (letter j).presentation.kernel.transfer (fun l => v (argumentSlot j l)))
        (graph.equation (Fin.append (Fin.append p e) v))
