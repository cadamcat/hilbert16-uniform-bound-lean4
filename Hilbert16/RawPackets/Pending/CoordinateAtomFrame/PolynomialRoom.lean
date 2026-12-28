import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyPacket
/-! # The real room of a polynomial of packets containing the context room -/

noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- The polynomial core keeps the whole context room when each input contains it.
Source: 04-calculus.tex:245–313.
Proof sketch: unfold `polyOrdinaryTerminalCore`, `polyPacketCore` and `polyRealDomain`.
The real domain is `C.realDomain ∩ ⋂ i, (A.core i).realDomain`.
Apply `Set.inter_eq_left.mpr`, then `Set.mem_iInter.mpr` and `hroom`.
-/
theorem polyOrdinaryTerminalCore_fullRoom {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (hroom : ∀ i, C.realDomain ⊆ (A.core i).realDomain)
    (p : PacketPolynomial s) :
    (polyOrdinaryTerminalCore A p).realDomain = C.realDomain := by
  change polyRealDomain A = C.realDomain
  unfold polyRealDomain
  apply Set.inter_eq_left.mpr
  intro x hx
  exact Set.mem_iInter.mpr fun i => hroom i hx

end Hilbert16.RawPackets
