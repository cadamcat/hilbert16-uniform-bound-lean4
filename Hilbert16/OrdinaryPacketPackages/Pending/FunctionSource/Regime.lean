import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Plan
/-! # A saturated regime inside the ordinary holomorphic domain -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Ordinary convergence places a tail of the old regime inside the exact
ordinary domain of the function core. No convergence is asked of an arbitrary
target sequence.
Source: 04-calculus.tex:210–241,623–652. -/
theorem Input.exists_regime (I : Input n b) (P : RealPacketField Tag F n b) :
    Nonempty (PacketRegimeWitness (I.core P)) := by
  let A := P.data.regime
  have hord : ∀ᶠ q in atTop,
      (fun j => A.point q (Fin.castAdd k j)) ∈ (I.core P).ordinaryDomain :=
    A.ordinary_converges.eventually
      ((I.core P).ordinaryDomain_open.mem_nhds (I.core P).ordinary_contains)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hord
  have hmem : ∀ q, A.point (q + N) ∈ (I.core P).realDomain := by
    intro q
    apply ((I.core P).real_domain_product _).mpr
    exact ⟨hN (q + N) (by omega),
      ((P.core.real_domain_product _).mp (A.admissible (q + N))).2⟩
  have htend : Tendsto (fun q : ℕ => q + N) atTop atTop :=
    tendsto_atTop.mpr fun Q => eventually_atTop.mpr ⟨Q, fun q hq => by omega⟩
  exact ⟨{
    point := fun q => A.point (q + N)
    admissible := hmem
    ordinary_converges := A.ordinary_converges.comp htend
    flag := A.flag.tail N
    flag_saturated := A.flag_saturated.tail N
    flag_scale := fun q j => A.flag_scale (q + N) j
    flag_background := fun q j => A.flag_background (q + N) j }⟩

def Input.regime (I : Input n b) (P : RealPacketField Tag F n b) :
    PacketRegimeWitness (I.core P) := (I.exists_regime P).some

end Hilbert16.OrdinaryPacketPackages.FunctionSource
