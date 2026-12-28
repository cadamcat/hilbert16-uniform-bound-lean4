import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `TerminalCallFlagInput`

One declaration of `Hilbert16.Blueprint.Matching.UnboundedRecords`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology
open Elimination

/-- Bounded-clock calls keep an ordinary analytic extension. A large-clock
call instead has the actual independent primary-clock substitution accepted
by its canonical primitive library. These alternatives concern the same
original independent kernel arguments.
Source: 11-counting.tex:838–871; 10-terminal.tex:846–946. -/
inductive TerminalCallFlagInput {D m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : PrimitiveCall D) (C : RealFlagCoordinates F n b)
    (map : Space (n + k) → Space D) : Type where
  | ordinary (arguments : Space n → Space P.argumentCount)
      (analytic : AnalyticOnNhd ℝ arguments C.ordinaryDomain)
      (identity : ∀ x ∈ C.domain,
        P.arguments (map x) = arguments (fun j => x (Fin.castAdd k j)))
      (room : Set (Space P.argumentCount)) (room_open : IsOpen room)
      (admitted : ∀ t ∈ C.ordinaryDomain, arguments t ∈ room)
      (extension : Space P.argumentCount → ℝ)
      (extension_analytic : AnalyticOnNhd ℝ extension room)
      (extension_identity : Set.EqOn extension P.primitive.kernel.transfer
        (room ∩ P.primitive.kernel.domain)) : TerminalCallFlagInput P C map
  | primitive (input : PrimitiveFlagMap P.primitive.model C)
      (identity : ∀ x ∈ C.domain, input.arguments x = P.arguments (map x)) :
      TerminalCallFlagInput P C map
