import Hilbert16.Separation.Pending.TerminalCoupledPrefix
import Hilbert16.ZeroTargets.Pending.TerminalSourceExists
import Hilbert16.ZeroTargets.Pending.TerminalOfLater
/-!
The terminal isolation from the later prefix with the terminal room, uses and
transition, its terminal source data and the real-ray agreement of the two
couplings.
Source: 03-separation.tex:106–112,435–500,1065–1147,1226–1238.
-/

open Hilbert16.Separation Hilbert16.ZeroTargets

namespace Hilbert16.Blueprint.Packages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- Request a later state with the terminal room, uses and transition, recouple
the prefix there, normalize by the last free scale and compare on the real ray.
Source: 03-separation.tex:106–112,435–500,1065–1147,1226–1238. -/
theorem separation_terminal_isolation_proof {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (last : p.val + 1 = m)
    (earlier : EarlierTerminalZero G a) :
    Nonempty (TerminalIsolation G a last earlier) := by
  obtain ⟨R', hr, words, next, hnext, hroom, hearlier, huses, htransition⟩ :=
    exists_terminal_coupled_prefix G a last earlier
  have hpath : SamePacketPath G.test ((V.state next.history).family.test ()) := by
    rw [hnext]
    exact V.same_path G.history R' hr words
  have hlifts : ((V.state next.history).evaluation ()).lift = (G.evaluation ()).lift := by
    rw [hnext]
    exact V.lifts G.history R' hr words
  obtain ⟨src⟩ := exists_terminalIsolationSource next a last earlier hroom hearlier huses
    htransition
  exact terminalIsolation_of_later G a last earlier R' hr words next hnext src
    (coupled_real_value_eq G next hpath hlifts)

end Hilbert16.Blueprint.Packages
