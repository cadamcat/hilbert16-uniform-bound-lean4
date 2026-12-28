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
/-!
# Supported terminal source costs from the actual packet envelope

The terminal record retains packet source costs and the exact normalized
product. Every active normalized source therefore retains the packet's
common double-exponential lower cost.
Source: 03-separation.tex:174–205,765–794,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
  {G : SelectedCoupledPrefix V p ell} {earlier : EarlierTerminalZero G a}

theorem leaf_terminal_source_cost (I : TerminalIsolation G a last earlier)
    (Env : CoupledSourceEnvelope I.next.coupled) (sign : Bool)
    (j : Fin ((I.next.coupled.packet () sign).sourceCount)) (z : ℂ)
    (hz : z ∈ terminalInnerSide I sign)
    (ready : Env.far.threshold.Ready I.next.test.path z.re)
    (active : (I.source sign j).value z ≠ 0) :
    Real.exp (Env.costConstant * Real.exp z.re) ≤ (I.source sign j).cost z := by
  rw [I.source_cost sign j]
  apply Env.double_exponential () sign j z
    (I.narrowing.coupled_subset sign hz.1.1) ready
  intro hzero
  apply active
  rw [I.source_value sign j z, hzero, zero_mul]

/-- Equal selected prefixes carry the same envelope constants and threshold. -/
theorem leaf_source_envelope_congr {P P' : SelectedCoupledPrefix V p ell}
    (same : P = P') (E : CoupledSourceEnvelope P.coupled) :
    ∃ E' : CoupledSourceEnvelope P'.coupled,
      E'.costConstant = E.costConstant ∧ E'.far.threshold = E.far.threshold := by
  cases same
  exact ⟨E, rfl, rfl⟩


end Hilbert16.PackageProofs.FirstLeafTargetFamilies
