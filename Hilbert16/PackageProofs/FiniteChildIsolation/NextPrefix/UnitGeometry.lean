import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Widths1
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Widths2
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
/-!
# Ready geometry on the actual one-member coupled family

Raise the packet threshold using its original comparison expressions until
all band rooms are entered. One common reference power bounds both widths,
and the original quadratic collar margin is retained at every ready point.
Source: 03-separation.tex:91–112,174–205,270–294.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {A : ControlledPacketTests F b R Unit} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Choose the far threshold and a width power on the supplied family.
The same native threshold refines the packet bounds and enters all rooms. -/
theorem exists_unit_far_geometry (G : CoupledFamily A E p ell) :
    ∃ (far : CoupledFarThreshold G) (W : ℕ),
      ∀ sign j u, (A.test ()).geometry.commonStart < u → far.threshold.Ready (A.test ()).path u →
        1 / ((1 + (A.test ()).path.referenceLog j u) ^ W * (A.test ()).path.rate j u) ≤
          ((A.test ()).geometry.room sign j).sideWidth u ∧
        1 / ((1 + (A.test ()).path.referenceLog j u) ^ W * (A.test ()).path.rate j u) ≤
          ((A.test ()).geometry.room sign j).collarWidth u ∧
        (A.test ()).geometry.epsilon j /
          ((A.test ()).geometry.constant * (A.test ()).path.rate j u ^ 2) ≤
            ((A.test ()).geometry.room sign j).collarWidth u := by
  obtain ⟨H, hExpr, hReadyBase, hRoomReady⟩ :=
    Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.exists_member_room_ready_threshold A () G.bounds.threshold
      G.bounds.threshold_expressions
  let far : CoupledFarThreshold G := {
    threshold := H
    expressions := hExpr
    packet_ready := fun i u hu => by cases i; exact hReadyBase u hu
  }
  let T := A.test ()
  obtain ⟨Ws, hWs⟩ := Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.exists_side_width_power
    (F := F) (Bpow := T.geometry.bufferPower) (C := T.geometry.constant)
  obtain ⟨Wc, hWc⟩ := Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.exists_collar_width_power T.geometry
  refine ⟨far, max Ws Wc, ?_⟩
  intro sign j u hstart hready
  have hroom := far.room_ready () u hstart hready sign j
  have hside := hWs T.geometry le_rfl le_rfl sign j u hroom
  have hcollar := hWc sign j u hroom
  have href : 1 < T.path.referenceLog j u := T.geometry.reference_positive sign j j u hroom
  have hbase : (1 : ℝ) ≤ 1 + T.path.referenceLog j u := by linarith
  have hrate : 0 < T.path.rate j u := T.geometry.rates_positive sign j u hroom
  exact ⟨Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.one_div_reference_antitone hbase hrate (le_max_left _ _) hside,
    Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.one_div_reference_antitone hbase hrate (le_max_right _ _) hcollar,
    T.geometry.collar_width_lower sign j u hroom⟩

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
