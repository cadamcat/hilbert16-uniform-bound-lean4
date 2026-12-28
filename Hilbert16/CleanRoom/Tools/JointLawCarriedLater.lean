import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ControlledPacketStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.RequestRooms.AngularRooms
/-! # A carried family moved later along its paths

A carried family in the angular rooms, with its working anchors and common starts moved later by one distance along the
same paths and its rooms cut on the left at the new starts, stays carried and in the angular rooms: the paths, the
ordinary tests, the sides, upper edges and widths of the rooms and the powers are kept, and the backgrounds of the chart
after the new cuts are among those after the old ones.
Source: `02-flags.tex:305–336,597–617,659–697`; `03-separation.tex:91–112,146–147,191–204`; `04-calculus.tex:34–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A carried family in the angular rooms moved later by a distance along its paths stays carried and in the angular
rooms. Source: `02-flags.tex:305–336,597–617,659–697`; `03-separation.tex:91–112,146–147,191–204`;
`04-calculus.tex:34–77`. -/
theorem exists_carriedLater {room : Set (Space (n + k))} {background : Space (n + k) → Space m} {sidePower : ℝ}
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) (angular : A.InAngularRooms)
    (carried : CarriedFamily room background sidePower A) (d : ℝ) (d0 : 0 ≤ d) :
    ∃ A' : ControlledPacketTests F b R ι,
      (∀ i, PacketTestStartRestriction (A.test i) (A'.test i) ((A.test i).geometry.commonStart + d)
        ((A.test i).workingAnchor + d)) ∧
      A'.threshold = A.threshold ∧ A'.InAngularRooms ∧ CarriedFamily room background sidePower A' := by
  have move (i : ι) : (A.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart + d := by linarith
  have later (i : ι) : (A.test i).workingAnchor ≤ (A.test i).workingAnchor + d := by linarith
  have back (i : ι) : (A.test i).geometry.commonStart + d = (A.test i).workingAnchor + d - R.backstep := by
    rw [(A.test i).geometry_backstep]
    ring
  obtain ⟨B⟩ := controlledPacket_startRestriction_exists A _ _ move later back
  have forward (i : ι) : (A.test i).workingAnchor - R.backstep ≤ (B.family.test i).workingAnchor - R.backstep := by
    rw [(B.tests i).anchor]
    linarith
  have start (i : ι) (sign : Bool) (j : Fin m) :
      ((A.test i).geometry.room sign j).start ≤ ((B.family.test i).geometry.room sign j).start := by
    rw [(A.test i).geometry.common_start, (B.family.test i).geometry.common_start, (B.tests i).start]
    exact move i
  have restrict (i : ι) (sign : Bool) (j : Fin m) :
      ((B.family.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain := by
    rw [(B.tests i).domains sign j]
    exact Set.inter_subset_left
  refine ⟨B.family, B.tests, B.threshold, ?_, ?_⟩
  · obtain ⟨room', sideWeight, inside⟩ := angular
    refine ⟨room', sideWeight, fun i => ?_⟩
    obtain ⟨eps, side, upper, buffer, first⟩ := inside i
    let h := B.tests i
    refine ⟨fun j => (congrFun h.epsilon j).trans (eps j), h.sideWeight.trans side, ?_, ?_, ?_⟩
    · intro sign j u past
      rw [(h.rooms sign j).2.2.2.1, (h.rooms sign j).2.2.1, (h.rooms sign j).2.2.2.2.2,
        h.constant, h.bufferPower, congrArg (fun P : FreePath F => P.rate j u) h.path,
        congrArg (fun P : FreePath F => P.referenceLog j u) h.path]
      exact upper sign j u ((start i sign j).trans_lt past)
    · rw [h.sidePower, h.bufferPower]
      exact buffer
    · intro sign j root u past
      rw [(h.rooms sign j).1, congrArg (fun P : FreePath F => P.rate j u) h.path]
      exact first sign j root u ((start i sign j).trans_lt past)
  · refine ⟨fun i => ?_, fun i => ?_, fun i t late => ?_, ?_⟩
    · rw [(B.tests i).path]
      exact (carried.tuned i).mono (forward i)
    · rw [(B.tests i).sidePower]
      exact carried.side_power i
    · rw [(B.tests i).ordinary, (B.tests i).path]
      exact carried.references i t ((forward i).trans_lt late)
    · obtain ⟨H⟩ := carried.taylor
      refine ⟨⟨H.constant, H.constant_positive, H.smallJets, ?_, ?_, ?_⟩⟩
      · intro i j r order u hz past
        rw [(B.tests i).ordinary] at hz ⊢
        exact H.real_jet_bound i j r order u hz ((forward i).trans past)
      · intro L i j r positive order u hz past near
        rw [(B.tests i).ordinary] at hz ⊢
        rw [(B.tests i).path] at near
        exact H.positive_jet_small L i j r positive order u hz ((forward i).trans past) near
      · intro i sign j l u v hz past
        rw [(B.tests i).ordinary]
        exact H.comparison i sign j l u v (restrict i sign j hz) ((forward i).trans past)

#print axioms exists_carriedLater

end Hilbert16.CleanRoom.JointGrowth
