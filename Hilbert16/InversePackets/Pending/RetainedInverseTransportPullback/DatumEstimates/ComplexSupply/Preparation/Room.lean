import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Ready original requests inside a prescribed output room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Choose the output room first, then narrow a ready input request into its
smaller box. Every original real sample after its working anchor is admitted
there. This is finite request preparation before the family is chosen; no
common time of individual return to a smaller room is used.
Source: 03-separation.tex:91–112; 04-calculus.tex:223–231,695–711. -/
theorem RoomComplexPathSupply.ready_inside_room {C : PacketCore Tag F n b}
    {D : PacketData C} (V : RoomComplexPathSupply C D)
    (R : PacketRequest m n k b) (O : OrdinaryRoom n b) (N : ℕ) :
    ∃ Q : PacketRequest m n k b, V.ready R Q ∧
      N ≤ Q.jetOrder ∧ N + 2 ≤ Q.taylorOrder ∧
      (D.plan Q).working.ordinary.larger ⊆ O.smaller ∧
      ∀ (t : PacketTest F n b (D.plan Q).working) (u : ℝ),
        t.workingAnchor ≤ u →
          (fun j => (t.ordinary.real_reference u j : ℂ)) ∈ O.smaller := by
  obtain ⟨Q, hQ⟩ := V.ready_exists R
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp O.smaller_open _ O.contains_germ
  let Q' : PacketRequest m n k b := {
    requestWithRoom Q (ballRoom Q.ordinary (ε / 3) (by positivity)) with
    jetOrder := max Q.jetOrder N
    taylorOrder := max Q.taylorOrder (N + 2) }
  have href : Q.Refines Q' :=
    ⟨subset_rfl, subset_rfl, subset_rfl, (fun _ h => h), le_rfl, (fun _ => le_rfl),
      (fun _ h => h), subset_rfl, Nat.le_max_left _ _, Nat.le_max_left _ _, le_rfl,
      (fun _ h => h.1), (fun _ h => h.1), (fun _ h => h)⟩
  have hready : V.ready R Q' :=
    V.ready_enlarge R Q Q' hQ href rfl (fun _ h => h) le_rfl le_rfl
  have hroom : (D.plan Q').working.ordinary.larger ⊆ O.smaller := by
    intro x hx
    have hx' : x ∈ Q'.ordinary.larger :=
      (D.plan Q').refines.2.2.2.2.2.2.2.2.2.2.2.2.1 hx
    exact hball (Metric.ball_subset_ball (by linarith : 2 * (ε / 3) ≤ ε) hx'.2)
  exact ⟨Q', hready, Nat.le_max_right _ _, Nat.le_max_right _ _, hroom, fun t u hu =>
    t.original_real_room C.firstBand C.firstBand_zero O hroom hu⟩

end Hilbert16.InversePackets.DatumEstimates
