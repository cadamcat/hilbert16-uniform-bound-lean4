import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionPacket
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Projection
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Tree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Real ordinary function packets from their core data -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Exposing a real function core with full packet data gives the required
ordinary function packet, including its original primitive lifts.
Source: 04-calculus.tex:95–158,210–285,623–652. -/
theorem Input.packet (A : Input n b) (P : RealPacketField Tag F n b)
    (D : PacketData (A.core P)) :
    OrdinaryFunctionPacket P A.value A.realValue A.realAnalytic
      (RealPacketField.ofCore (A.core P) D (A.core_real_imaginary P)) := by
  classical
  let Q := RealPacketField.ofCore (A.core P) D (A.core_real_imaginary P)
  change OrdinaryFunctionPacket P A.value A.realValue A.realAnalytic Q
  unfold OrdinaryFunctionPacket
  refine ⟨?_, A.array_positive, ?_, ?_, ?_, A.array_zero, A.array_ne_zero, ?_, rfl,
    fun _ => HEq.rfl⟩
  · refine {
      ordinary_subset := inter_subset_left
      free_eq := rfl
      domain_subset := ?_
      background_atlas := rfl
      background := rfl
      logarithm := rfl
      lift := fun _ _ => rfl
      scale := ?_ }
    · intro x hx
      change x ∈ (A.core P).realDomain at hx
      rw [A.core_realDomain P] at hx
      exact hx.1
    · intro x hx
      have hxP : x ∈ P.core.realDomain := by
        change x ∈ (A.core P).realDomain at hx
        rw [A.core_realDomain P] at hx
        exact hx.1
      funext i
      rw [RealPacketField.scale_eq_realScale Q hx i,
        RealPacketField.scale_eq_realScale P hxP i]
      rfl
  · intro x hx
    exact RealPacketField.ofCore_value (A.core_realFunction P) hx
  · intro r x _
    rfl
  · intro sign α r x _
    change (if α.2 = 0 then A.value (fun j => x (Fin.castAdd k j)) else 0) = _
    split_ifs <;> rfl
  · intro R
    exact ⟨A.prepare R, A.refines R, A.core_cofinal P R⟩

end Hilbert16.OrdinaryPacketPackages.FunctionSource
