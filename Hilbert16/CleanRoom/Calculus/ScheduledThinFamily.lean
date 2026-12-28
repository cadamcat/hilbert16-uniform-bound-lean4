import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ThinnerRooms
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawThinnerRooms
import Hilbert16.RequestRooms.AngularRooms
/-! # Thinning a reference family before a scheduled reading

Choose the depth of the first band and increase the buffer power
on the earlier family. The path, determinations and ordinary Taylor
estimates persist on the smaller rooms.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147,276–277`;
`04-calculus.tex:34–77,95–127,223–241,663–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

structure ThinAdmission (A : ControlledPacketTests F b R ι) (δ : ι → ℝ → ℝ) where
  family : ControlledPacketTests F b R ι
  threshold : family.threshold = A.threshold
  geometry : ∀ i, AngularGeometry (A.test i).path
  narrow : ∀ i, ThinnerRooms (A.test i).geometry (geometry i) (max (A.test i).geometry.bufferPower 9)
    (rayEdge (A.test i).geometry.commonStart (δ i))
  tests : ∀ i, family.test i = testWithThinnerRooms (A.test i) (narrow i).toSubRooms

namespace ThinAdmission

theorem exists_on (A : ControlledPacketTests F b R ι) (δ : ι → ℝ → ℝ)
    (continuous : ∀ i, Continuous (δ i)) (positive : ∀ i u, 0 < δ i u) :
    Nonempty (ThinAdmission A δ) := by
  let power (i : ι) := max (A.test i).geometry.bufferPower 9
  choose G thin using fun i => exists_thinnerRooms (A.test i).geometry (power := power i) (le_max_left _ _)
    (rayEdge_continuous (continuous i).continuousOn (fun u _ => positive i u))
    (fun u late => (rayEdge_bounds (fun u _ => positive i u) late).1)
  obtain ⟨B, tests, threshold⟩ := exists_thinnerFamily A (top := max A.bufferBound 9)
    (fun i => max_le_max (A.buffer_bound i) le_rfl) G fun i => (thin i).toSubRooms
  exact ⟨⟨B, threshold, G, thin, tests⟩⟩

variable {δ : ι → ℝ → ℝ} (T : ThinAdmission A δ)

theorem angular (input : A.InAngularRooms) : T.family.InAngularRooms := by
  obtain ⟨parameters, paid, inside⟩ := input
  refine ⟨parameters, paid, fun i => ?_⟩
  rw [T.tests i]
  obtain ⟨eps, side, _, buffer, first⟩ := inside i
  have h := T.narrow i
  refine ⟨fun j => (congrFun h.epsilon j).trans (eps j), h.sideWeight.trans side, ?_, ?_, ?_⟩
  · intro sign j u past
    exact h.outer sign j u (by rwa [← (T.geometry i).common_start sign j])
  · change (T.geometry i).sidePower + 2 ≤ ((T.geometry i).bufferPower : ℝ)
    rw [h.sidePower, h.bufferPower]
    exact buffer.trans (Nat.cast_le.mpr (le_max_left _ _))
  · intro sign j zero u past
    have late : (T.geometry i).commonStart < u := by rwa [← (T.geometry i).common_start sign j]
    have earlier := h.start.symm.trans_lt late
    exact (first sign j zero u (by rw [(A.test i).geometry.common_start]; exact earlier)).trans
      (h.lower sign j u late)

theorem carried (input : carrier.Carries A) : carrier.Carries T.family := by
  obtain ⟨H⟩ := input.taylor
  have Taylor : Nonempty (OrdinaryTaylorControl T.family R.taylorOrder) := by
    refine ⟨⟨H.constant, H.constant_positive, H.smallJets, ?_, ?_, ?_⟩⟩
    · intro i
      rw [T.tests i]
      exact H.real_jet_bound i
    · intro L i
      rw [T.tests i]
      exact H.positive_jet_small L i
    · intro i
      rw [T.tests i]
      exact fun sign j l u v hz past =>
        H.comparison i sign j l u v ((T.narrow i).domains sign j hz) past
  apply input.on_paths id _ _ _ Taylor
  · intro i
    rw [T.tests i]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro i
    rw [T.tests i]
    exact (T.narrow i).start.ge
  · intro i
    rw [T.tests i]
    exact (T.narrow i).sidePower.trans_le (input.side_power i)

theorem buffer (i : ι) : 9 ≤ (T.family.test i).geometry.bufferPower := by
  rw [T.tests i]
  exact (le_max_right _ _).trans_eq (T.narrow i).bufferPower.symm

theorem first (positive : ∀ i u, 0 < δ i u) (i : ι) (sign : Bool) (j : Fin m) (zero : j.val = 0)
    (u : ℝ) (past : (T.family.test i).geometry.commonStart < u) :
    -δ i u ≤ ((T.family.test i).geometry.room sign j).lower u := by
  rw [T.tests i] at past ⊢
  change -δ i u ≤ ((T.geometry i).room sign j).lower u
  rw [(T.narrow i).first sign j zero u]
  exact (rayEdge_bounds (fun u _ => positive i u) ((T.narrow i).start.symm.trans_lt past)).2.trans (le_max_right _ _)

#print axioms exists_on
#print axioms angular
#print axioms carried
#print axioms buffer
#print axioms first

end ThinAdmission

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
