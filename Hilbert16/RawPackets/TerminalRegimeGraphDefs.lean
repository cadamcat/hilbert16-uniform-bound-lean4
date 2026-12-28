import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
/-! # Independent rooms and regimes of normalized terminal graphs

The finite normalization retains the actual kernel arguments and their
canonical libraries before the simultaneous affine and logarithmic changes.
A large call has a fixed ordinary neighborhood and finitely many strict
affine clock inequalities. These describe its independent admitted domain,
rather than imposing its graph ties on independent tests.
Source: 10-terminal.tex:846–945,973–1029; 11-counting.tex:724–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.RawPacketCovers
open scoped Topology

/-- The primary-clock alternative of a normalized large call along the
actual enlarged sequence. A mixed clock ratio has a selected finite or
infinite limit, and an unbalanced auxiliary ratio is retained as an actual
coordinate before the flag is chosen. The selected limit makes this
alternative stable under further subsequences.
Source: 11-counting.tex:724–750,838–862; 10-terminal.tex:846–945. -/
def TerminalLargeClockRegime {D : ℕ} (P : PrimitiveCall D) (z : ℕ → Space D) : Prop :=
  let c₀ := fun q => P.primitive.model.clock 0 (P.arguments (z q))
  let c₁ := fun q => P.primitive.model.clock 1 (P.arguments (z q))
  match P.primitive.model with
  | .additiveA _ _ | .additiveB _ _ =>
      Tendsto (fun q => c₁ q / c₀ q) atTop atTop ∧
        (Tendsto c₀ atTop atTop ∨ ∃ q₀ : ℝ, 1 < q₀ ∧ Tendsto c₀ atTop (𝓝 q₀))
  | .layer _ _ | .stable _ _ => Tendsto c₀ atTop atTop
  | .mixed S _ =>
      Tendsto c₀ atTop atTop ∧ Tendsto c₁ atTop atTop ∧
      (S.damped = false → Tendsto (fun q => c₁ q / c₀ q) atTop (𝓝 S.slopeLimit)) ∧
      ((∃ r : ℝ, Tendsto (fun q => c₁ q / c₀ q) atTop (𝓝 r)) ∨
        Tendsto (fun q => c₁ q / c₀ q) atTop atTop) ∧
      ((Tendsto (fun q => c₁ q / c₀ q) atTop (𝓝 0) ∨
          Tendsto (fun q => c₁ q / c₀ q) atTop atTop) →
        ∃ i : Fin D, ∀ q, z q i = max (c₀ q) (c₁ q) / min (c₀ q) (c₁ q))

/-- A large normalized call has an ordinary parameter ball and a finite
open affine chamber in its two clock arguments. The chamber inequalities
have a positive margin along the chosen sequence. Admission holds on the
whole independent chamber, before any graph relation is substituted.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
structure LargeTerminalCallRoom {D : ℕ} (P : PrimitiveCall D) (z : ℕ → Space D) where
  ordinaryLimit : Space P.argumentCount
  radius : ℝ
  radius_positive : 0 < radius
  ordinary_converges : Tendsto
    (fun q => P.primitive.model.withoutClocks (P.arguments (z q))) atTop (𝓝 ordinaryLimit)
  constraintCount : ℕ
  coefficient : Fin constraintCount → Space 2
  lower : Fin constraintCount → ℝ
  admitted : ∀ x : Space P.argumentCount,
    ‖P.primitive.model.withoutClocks x - ordinaryLimit‖ < radius →
    (∀ i, lower i < ∑ j, coefficient i j * P.primitive.model.clock j x) →
      x ∈ P.primitive.kernel.domain
  margin : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ q in atTop,
    lower i + ε ≤ ∑ j, coefficient i j *
      P.primitive.model.clock j (P.arguments (z q))
  regime : TerminalLargeClockRegime P z

/-- A normalized call is either an ordinary analytic extension near its
actual finite argument limit or a large call on an independent clock
chamber. The extension is required to agree with the old kernel only where
its admitted domain is present.
Source: 10-terminal.tex:846–858,973–1029; 11-counting.tex:838–871. -/
inductive TerminalCallSequenceRegime {D : ℕ} (P : PrimitiveCall D) (z : ℕ → Space D) where
  | ordinary (limit : Space P.argumentCount) (radius : ℝ) (radius_positive : 0 < radius)
      (converges : Tendsto (fun q => P.arguments (z q)) atTop (𝓝 limit))
      (extension : Space P.argumentCount → ℝ)
      (analytic : AnalyticOnNhd ℝ extension (Metric.ball limit radius))
      (identity : EqOn extension P.primitive.kernel.transfer
        (Metric.ball limit radius ∩ P.primitive.kernel.domain))
  | large (room : LargeTerminalCallRoom P z)

/-- The actual enlarged anchor tuple. -/
def terminalGraphSequence {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence) : ℕ → Space ((a + n + extra) + T.added) :=
  fun q => Fin.append (sequence (T.subsequence q))
    (T.graph.branch (sequence (T.subsequence q)))

/-- A normalized graph retains the atomic presentation, the independent
room and actual regime of every call, and concrete chart response sources
on those same canonical libraries. Ordinary analytic atoms have strict
room at their actual limiting arguments. This is data produced by the
finite graph construction, before any flag chart is selected.
Source: 11-counting.tex:724–778,838–871; 10-terminal.tex:846–945,973–1029. -/
structure NormalizedTerminalAtomicGraph {a n m extra : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) (sequence : ℕ → Space (a + n + extra)) where
  graph : DivergentTerminalGraph G sequence
  presentation : TerminalAtomicPresentation graph
  calls : ∀ j, TerminalCallSequenceRegime (graph.call j) (terminalGraphSequence graph)
  sources : ∀ j, PrimitiveLibraryChartCohortSources (graph.call j).primitive.library
  ordinary_limits : ∀ i, match presentation.atom i with
    | .ordinaryAnalytic arity op slot =>
        ∃ limit : Space arity, limit ∈ Metric.ball op.center op.radius ∧
          Tendsto (fun q j => terminalGraphSequence graph q (slot j)) atTop (𝓝 limit)
    | _ => True

end Hilbert16.RawPackets
