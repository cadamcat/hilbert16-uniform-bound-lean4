import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Tools.JointLawAngularResponse
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvance
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvanceData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FamilyCertificate
import Hilbert16.RequestRooms.AngularRooms
/-! # Replies which keep the joins of their family

The chart cut of a reply which keeps the joins of its family lies in the angular rooms of the family's parameters: its
angles are those of the family at every join, not only at the retained ones. A start advance starts the rooms of a
family later on the same marked inputs, with the angles of the family and its good contours past both starts; the
response it reads back from a reply on the advanced family keeps the joins of the family when the reply keeps the
joins of the advanced family.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.ControlledResponse

open Hilbert16.Blueprint Hilbert16.CleanRoom

/-- The chart cut of a reply which keeps the joins of its family is in the angular rooms of the family's parameters.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77`. -/
theorem NarrowedResponse.angular_of_keepsJoins {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {O : FlagPacketResponse A seed} (W : NarrowedResponse O)
    (p : AngularParameters m)
    (paid : R.minimumSideWeight ≤ p.side) (side : ∀ i, (A.test i).geometry.sideWeight = p.side)
    (angle : ∀ i j, (A.test i).geometry.epsilon j = p.epsilon j) (keeps : O.KeepsJoins) :
    W.family.InAngularRooms := by
  refine ⟨p, paid, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    rw [W.epsilon i, keeps.1 i j, angle i j]
  · rw [W.sideWeight i, O.side_weight i, side i]
  · intro sign j u past
    rw [(W.family.test i).geometry.common_start] at past
    exact W.outer i sign j u past
  · have buffer : (6 : ℝ) ≤ (W.family.test i).geometry.bufferPower := by exact_mod_cast W.buffer i
    linarith [(W.family.test i).geometry.sidePower_upper]
  · intro sign j first u past
    rw [(W.family.test i).geometry.common_start] at past
    exact W.lower i sign j first u past

#print axioms NarrowedResponse.angular_of_keepsJoins

end Hilbert16.InversePackets.DatumEstimates.ControlledResponse

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A B : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {flags : ∀ i, PacketFlagEvaluation C (B.test i)}
  {H : RateThreshold m}

/-- A start advance keeps the joins of a reply which keeps the joins of the advanced family: the advanced family has the
angles and the good contours of the family, and the reply starts no earlier than the advanced family.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77`. -/
theorem FlagSourceStartAdvance.response_keepsJoins (advance : FlagSourceStartAdvance seed flags H)
    (O : FlagPacketResponse B flags) (keeps : O.KeepsJoins) : (advance.response O).KeepsJoins := by
  refine ⟨fun i j => (keeps.1 i j).trans (advance.epsilon i j), fun i sign j u later earlier => ?_⟩
  have later' : ((O.family.test i).geometry.room sign j).start < u := later
  have middle : ((B.test i).geometry.room sign j).start < u := by
    have moves := Hilbert16.CleanRoom.FlagPacketResponse.workingAnchor_le_of_domain O i
    have l := later'
    rw [(O.family.test i).geometry.common_start, (O.family.test i).geometry_backstep] at l
    rw [(B.test i).geometry.common_start, (B.test i).geometry_backstep]
    exact (sub_le_sub_right moves _).trans_lt l
  exact (keeps.2 i sign j u later' middle).trans (advance.contours i sign j u middle earlier).1

#print axioms FlagSourceStartAdvance.response_keepsJoins

end Hilbert16.CleanRoom.JointGrowth
