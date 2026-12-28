import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# The glued terminal value is locally a lateral value

On each side's terminal coupled domain, the glued value of a terminal family agrees near
every point with that side's normalized value: the two values coincide on the overlap
of the two open terminal domains.
Source: 03-separation.tex:1118–1147,1410–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

/-- Near every point of one side's terminal coupled domain, the glued value of the family
is that side's normalized value. Source: 03-separation.tex:1118–1147,1410–1427. -/
theorem terminalFamily_value_local (A : ControlledTerminalFamily V p ell a last) (q : ℕ)
    (sign : Bool) (z : ℂ)
    (hz : z ∈ terminalCoupledDomain (A.isolated q).narrowing.geometry sign p) :
    A.value q =ᶠ[𝓝 z] (A.isolated q).value sign := by
  have h_open : IsOpen (terminalCoupledDomain (A.isolated q).narrowing.geometry sign p) :=
    (A.isolated q).domain_open sign
  have h_mem : terminalCoupledDomain (A.isolated q).narrowing.geometry sign p ∈ 𝓝 z :=
    h_open.mem_nhds hz
  filter_upwards [h_mem] with w hw
  dsimp [ControlledTerminalFamily.value]
  cases sign with
  | true =>
    split_ifs
    rfl
  | false =>
    split_ifs with h
    · exact (A.isolated q).overlap ⟨h, hw⟩
    · rfl

end Hilbert16.Separation
