import Hilbert16.Blueprint.Matching.WordData.Endpoints
import Hilbert16.Blueprint.Matching.WordData.WordEndpoint
import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge

/-!
# `WordRepresentation`

One declaration of `Hilbert16.Blueprint.Matching.WordData`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A target is an actual simple periodic curve with the selected endpoint
cuts and the same independent terminal kernels at every link.
Source: 11-counting.tex:315–430,447–538. -/
structure WordRepresentation (W : WordMatchingSystem) (V : PolynomialVectorField)
    (C : Set Plane) (x : Space (2 * W.links + W.auxiliary)) where
  zero : x ∈ W.system.fiber (W.parameter V)
  graph_base : Fin.append (W.parameter V) (W.endpoints x) ∈ W.graph.base
  curve : ℝ → Plane
  period : ℝ
  period_positive : 0 < period
  solution : IsSolution V curve
  periodic : Function.Periodic curve period
  nonconstant : ∃ s t, curve s ≠ curve t
  image : C = Set.range curve
  simple : Set.InjOn curve (Set.Ico 0 period)
  time : Fin (W.links + 1) → ℝ
  time_first : time 0 = 0
  time_last : time (Fin.last W.links) = period
  time_increasing : StrictMono time
  endpoints : ∀ j, wordEndpoint (W.endpoints x) j = curve (time j.castSucc)
  terminal : ∀ j, TerminalSubarc (W.letter j) V curve (time j.castSucc) (time j.succ)
