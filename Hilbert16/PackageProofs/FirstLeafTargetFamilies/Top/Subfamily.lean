import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# A controlled terminal family along a subsequence

The members along strictly increasing indices form a controlled terminal family with the same
constants.
Source: 03-separation.tex:1128–1147,1335–1374.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}


/-- A controlled terminal family along strictly increasing indices.
Source: 03-separation.tex:1128–1147,1335–1374. -/
theorem exists_terminal_subfamily {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m}
    {ell : Space m} {a : ℝ} {last : p.val + 1 = m} (T : ControlledTerminalFamily V p ell a last)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ∃ T' : ControlledTerminalFamily V p ell a last, (∀ q, T'.selected q = T.selected (σ q)) ∧
      (∀ q, HEq (T'.isolated q) (T.isolated (σ q))) ∧ (∀ q, T'.anchor q = T.anchor (σ q)) ∧
      T'.ordinaryCompact = T.ordinaryCompact := by
  refine ⟨{
    selected := fun q => T.selected (σ q)
    earlier := fun q => T.earlier (σ q)
    isolated := fun q => T.isolated (σ q)
    anchor := fun q => T.anchor (σ q)
    anchors_far := T.anchors_far.comp hσ.tendsto_atTop
    left := fun q => T.left (σ q)
    left_after := fun q => T.left_after (σ q)
    backstep := T.backstep
    backstep_positive := T.backstep_positive
    left_backstep := fun q => T.left_backstep (σ q)
    window_room := fun q => T.window_room (σ q)
    bound := T.bound
    bound_positive := T.bound_positive
    constant_bound := fun q => T.constant_bound (σ q)
    precision := T.precision
    precision_positive := T.precision_positive
    precision_bound := fun q => T.precision_bound (σ q)
    sourceCount := T.sourceCount
    source_count := fun q sign => T.source_count (σ q) sign
    costExponent := T.costExponent
    costExponent_positive := T.costExponent_positive
    cost_growth := fun q sign j z hz hleft hval => T.cost_growth (σ q) sign j z hz hleft hval
    stripHeight := T.stripHeight
    stripHeight_positive := T.stripHeight_positive
    strip := fun q sign z hz hleft => T.strip (σ q) sign z hz hleft
    geometry_bound := fun q => T.geometry_bound (σ q)
    polylogPower := T.polylogPower
    polylog_bound := fun q => T.polylog_bound (σ q)
    bufferPower := T.bufferPower
    buffer_bound := fun q => T.buffer_bound (σ q)
    side_weight_bound := fun q => T.side_weight_bound (σ q)
    epsilon := T.epsilon
    epsilon_positive := T.epsilon_positive
    epsilon_fixed := fun q j => T.epsilon_fixed (σ q) j
    geometryError := T.geometryError
    geometry_error := fun q u => T.geometry_error (σ q) u
    ordinaryCompact := T.ordinaryCompact
    ordinary_compact := T.ordinary_compact
    coefficient_room := T.coefficient_room
    ordinary_range := fun q sign z hz hleft => T.ordinary_range (σ q) sign z hz hleft
  }, ?_⟩
  exact ⟨fun _ => rfl, fun _ => HEq.rfl, fun _ => rfl, rfl⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
