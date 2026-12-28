import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Controlled terminal families along subsequences

A controlled terminal family read along indices tending to infinity (a subsequence, or the tail from the member `N`
on) is again a controlled terminal family with the same constants: every clause holds member by member, and the
anchors still tend to infinity. So finitely many terminal
families anchored at tails or subsequences of one sequence of points can be read at the same points. Source:
`03-separation.tex:1128–1147,1335–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

/-- A controlled terminal family read along indices `ψ` tending to infinity. -/
def ControlledTerminalFamily.reindex (T : ControlledTerminalFamily V p ell a last) (ψ : ℕ → ℕ)
    (hψ : Tendsto ψ atTop atTop) :
    ControlledTerminalFamily V p ell a last where
  selected q := T.selected (ψ q)
  earlier q := T.earlier (ψ q)
  isolated q := T.isolated (ψ q)
  anchor q := T.anchor (ψ q)
  anchors_far := T.anchors_far.comp hψ
  left q := T.left (ψ q)
  left_after q := T.left_after (ψ q)
  backstep := T.backstep
  backstep_positive := T.backstep_positive
  left_backstep q := T.left_backstep (ψ q)
  window_room q := T.window_room (ψ q)
  bound := T.bound
  bound_positive := T.bound_positive
  constant_bound q := T.constant_bound (ψ q)
  precision := T.precision
  precision_positive := T.precision_positive
  precision_bound q := T.precision_bound (ψ q)
  sourceCount := T.sourceCount
  source_count q := T.source_count (ψ q)
  costExponent := T.costExponent
  costExponent_positive := T.costExponent_positive
  cost_growth q := T.cost_growth (ψ q)
  stripHeight := T.stripHeight
  stripHeight_positive := T.stripHeight_positive
  strip q := T.strip (ψ q)
  geometry_bound q := T.geometry_bound (ψ q)
  polylogPower := T.polylogPower
  polylog_bound q := T.polylog_bound (ψ q)
  bufferPower := T.bufferPower
  buffer_bound q := T.buffer_bound (ψ q)
  side_weight_bound q := T.side_weight_bound (ψ q)
  epsilon := T.epsilon
  epsilon_positive := T.epsilon_positive
  epsilon_fixed q := T.epsilon_fixed (ψ q)
  geometryError := T.geometryError
  geometry_error q := T.geometry_error (ψ q)
  ordinaryCompact := T.ordinaryCompact
  ordinary_compact := T.ordinary_compact
  coefficient_room := T.coefficient_room
  ordinary_range q := T.ordinary_range (ψ q)

/-- The tail of a controlled terminal family from the member `N` on. -/
def ControlledTerminalFamily.shift (T : ControlledTerminalFamily V p ell a last) (N : ℕ) :
    ControlledTerminalFamily V p ell a last :=
  ControlledTerminalFamily.reindex T (fun q => q + N) (tendsto_add_atTop_nat N)

@[simp] theorem ControlledTerminalFamily.shift_isolated (T : ControlledTerminalFamily V p ell a last) (N q : ℕ) :
    (ControlledTerminalFamily.shift T N).isolated q = T.isolated (q + N) := rfl

@[simp] theorem ControlledTerminalFamily.shift_anchor (T : ControlledTerminalFamily V p ell a last) (N q : ℕ) :
    (ControlledTerminalFamily.shift T N).anchor q = T.anchor (q + N) := rfl

@[simp] theorem ControlledTerminalFamily.shift_epsilon (T : ControlledTerminalFamily V p ell a last) (N : ℕ) :
    (ControlledTerminalFamily.shift T N).epsilon = T.epsilon := rfl

@[simp] theorem ControlledTerminalFamily.reindex_isolated (T : ControlledTerminalFamily V p ell a last) (ψ : ℕ → ℕ)
    (hψ : Tendsto ψ atTop atTop) (q : ℕ) :
    (ControlledTerminalFamily.reindex T ψ hψ).isolated q = T.isolated (ψ q) := rfl

@[simp] theorem ControlledTerminalFamily.reindex_anchor (T : ControlledTerminalFamily V p ell a last) (ψ : ℕ → ℕ)
    (hψ : Tendsto ψ atTop atTop) (q : ℕ) :
    (ControlledTerminalFamily.reindex T ψ hψ).anchor q = T.anchor (ψ q) := rfl

#print axioms ControlledTerminalFamily.reindex
#print axioms ControlledTerminalFamily.shift

end Hilbert16.CleanRoom
