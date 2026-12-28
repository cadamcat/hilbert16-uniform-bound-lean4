import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
/-! # Finite expression systems for individual terminal letters -/

noncomputable section

namespace Hilbert16.Blueprint

/-- An endpoint letter has a finite expression system before cyclic word
assembly. It retains every argument/output graph coordinate, independent
kernel admission and every original strict margin. Its open system carries
both the actual finite expression grammar and positive-margin completeness.
Source: 11-counting.tex:315–434. -/
structure TerminalLetterSystem {p a : ℕ} (L : TerminalPresentation (p + 4) a) where
  auxiliary : ℕ
  graph : RegularGraph (p + 4) auxiliary
  base : graph.base = L.arguments.base
  argumentSlot : Fin a ↪ Fin auxiliary
  outputSlot : Fin auxiliary
  argument_identity : ∀ x ∈ graph.base,
    (fun j => graph.branch x (argumentSlot j)) = L.arguments.branch x
  output_identity : ∀ x ∈ graph.base, graph.branch x outputSlot = L.outputCoordinate x
  system : OpenSystem p (4 + auxiliary) (1 + auxiliary)
  terminal : TerminalSystem system
  domain_graph : ∀ parameter endpoint extra,
    Fin.append parameter (Fin.append endpoint extra) ∈ system.domain →
      Fin.append (Fin.append parameter endpoint) extra ∈ graph.ambient
  kernel_admissible : ∀ parameter endpoint extra,
    Fin.append parameter (Fin.append endpoint extra) ∈ system.domain →
      (fun j => extra (argumentSlot j)) ∈ L.kernel.domain
  graph_points : ∀ parameter endpoint,
    Fin.append parameter endpoint ∈ graph.base →
      Fin.append parameter (Fin.append endpoint (graph.branch (Fin.append parameter endpoint))) ∈
        system.domain
  equations : ∀ parameter endpoint extra,
    Fin.append parameter (Fin.append endpoint extra) ∈ system.domain →
      system.equation (Fin.append parameter (Fin.append endpoint extra)) =
        Fin.append
          (fun _ : Fin 1 => extra outputSlot - L.kernel.transfer (fun j => extra (argumentSlot j)))
          (graph.equation (Fin.append (Fin.append parameter endpoint) extra))

end Hilbert16.Blueprint
