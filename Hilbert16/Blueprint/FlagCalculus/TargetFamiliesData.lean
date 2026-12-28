import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.ProbeFamilies
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Terminal families through arbitrary real targets

Every receding target sequence is tested after a further subsequence on
which its ordinary inputs converge. The constructed terminal family has
common full-domain controls and the exact same normalized central values.
The terminal maximum principle then supplies the leading limit.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {ν : Retest.FlagExponent m}
  {R : PacketRequest m n k b}

/-- One common terminal calculation through a subsequence of actual targets.
Compact ordinary extraction and slow variation concern the same real limit.
The normalization identity concerns the actual target representatives, not
an error estimate or a formal leaf array.
Source: 03-separation.tex:1128–1147,1288–1299,1335–1427. -/
structure FirstLeafTargetWindow (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Retest.FlagExponent m) (T : PacketTargets C R) (indices : ℕ → ℕ) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  actual_indices : StrictMono (indices ∘ subsequence)
  supply : PacketPathSupply C D
  seed : ℕ → supply.History
  seed_no_joins : ∀ q, (supply.state (seed q)).request.retainedJoins = ∅
  chain : ∀ q, FirstLeafIsolation supply ν (seed q)
  family : ControlledTerminalFamily supply (packetLastBand C) (exponentCoordinates m ν)
    (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C)
  selected_chain : ∀ q, family.selected q = (chain q).node (packetLastBand C)
  isolated_chain : ∀ q, HEq (family.isolated q) (chain q).terminal
  limit : Space n
  coefficient_room : (fun j => (limit j : ℂ)) ∈
    (C.coefficient true (exponentCoordinates m ν)).domain
  ordinary_converges : Tendsto
    (fun q => fun j : Fin n => (T.point (indices (subsequence q)) (Fin.castAdd k j) : ℂ))
    atTop (𝓝 (fun j => (limit j : ℂ)))
  window : TerminalOrdinaryWindow family limit
  anchor_input : ∀ q, (family.isolated q).next.test.input (family.anchor q) =
    fun j => (T.point (indices (subsequence q)) j : ℂ)
  anchor_lift : ∀ q, (((family.isolated q).next.evaluation ()).lift true C.firstBand) =
    T.lift (indices (subsequence q))
  normalized_value : ∀ q, family.value q (family.anchor q) =
    T.normalizedValue ν (indices (subsequence q))

/-- Finite label, collar and normalization choices precede arbitrary real
targets. Their smaller ordinary room stays in the actual coefficient domain.
The target-family output has no assumed convergence of the packet itself.
Source: 03-separation.tex:228–235,1288–1299,1335–1427. -/
structure FirstLeafTargetPlan (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Retest.FlagExponent m) where
  plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R
  coefficient_domain : ∀ R, (plan R).working.ordinary.smaller ⊆
    (C.coefficient true (exponentCoordinates m ν)).domain
  targets : ∀ (R : PacketRequest m n k b) (T : PacketTargets C (plan R).working)
    (indices : ℕ → ℕ), Tendsto indices atTop atTop →
      Nonempty (FirstLeafTargetWindow C D ν T indices)

end Hilbert16.Blueprint
