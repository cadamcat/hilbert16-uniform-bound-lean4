import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffinePullGeometry
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawAffineFrame
import Hilbert16.CleanRoom.Tools.JointLawAffinePlans
import Hilbert16.CleanRoom.Transport
import Hilbert16.OrdinaryPacketPackages.Affine.Core
/-! # The common affine law of a finite retained list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.OrdinaryPacketPackages

/-- Affine transport of the law, including a common plan chosen before the family.
Source: `04-calculus.tex:95–109,223–241,1121–1133`. -/
def AffineJointLaw : Prop :=
  ∀ {Tag : Type} {m n k t : ℕ} {F : FlagSignature m k} {b c : Space n}
    {C : PacketCore Tag F n b} (Y : Fin t → FrameAtom C) (context : Fin t)
    (L : Space n ≃L[ℝ] Space n),
    JointLaw C Y → JointLaw (affineCore b c L C) (fun e => affineFrameAtom L (Y e))

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b c : Space n}
  {C : PacketCore Tag F n b} {X : Fin (s + 1) → PacketCore Tag F n b}

/-- The selected visible members use their original indices under the common affine map. -/
theorem affineListed_of_joint (affine : AffineJointLaw) (L : Space n ≃L[ℝ] Space n)
    (old : Listed C X) :
    Listed (affineCore b c L C) (fun i => affineCore b c L (X i)) := by
  obtain ⟨t, Y, index, same, room, law⟩ := old
  exact ⟨t, fun e => affineFrameAtom L (Y e), index, fun e => congrArg (affineCore b c L) (same e),
    fun e => Set.preimage_mono (room e), affine Y (index 0) L law⟩

/-- Affine transport of the law of a finite list and of the laws of its recuts: the part of the record which the
joint law does not give. Source: `04-calculus.tex:95–109,223–241,1121–1133`. -/
def AffineListedLaw : Prop :=
  ∀ {Tag : Type} {m n k t : ℕ} {F : FlagSignature m k} {b c : Space n}
    {C : PacketCore Tag F n b} (Y : Fin t → FrameAtom C) (L : Space n ≃L[ℝ] Space n),
    ListedLaw C Y → RecutsListed C Y →
      ListedLaw (affineCore b c L C) (fun e => affineFrameAtom L (Y e)) ∧
        RecutsListed (affineCore b c L C) (fun e => affineFrameAtom L (Y e))

/-- The record of the visible members passes to their images under the common affine map, with the same indices.
Source: `04-calculus.tex:95–109,223–241,1121–1133`. -/
theorem affineRecorded_of_joint (affine : AffineJointLaw) (listed : AffineListedLaw)
    (L : Space n ≃L[ℝ] Space n) (old : Recorded C X) :
    Recorded (affineCore b c L C) (fun i => affineCore b c L (X i)) := by
  obtain ⟨t, Y, index, same, room, law, recuts, joint⟩ := old
  obtain ⟨law', recuts'⟩ := listed (c := c) Y L law recuts
  exact ⟨t, fun e => affineFrameAtom L (Y e), index, fun e => congrArg (affineCore b c L) (same e),
    fun e => Set.preimage_mono (room e), law', recuts', affine Y (index 0) L joint⟩

/-- A common affine change calculates the exact positive stage of returned fields. -/
def AffineCalculate : Prop :=
  ∀ {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b c : Space n}
    (L : Space n ≃L[ℝ] Space n) (Y : Fin (d + 1) → RealPacketField Tag F n b),
    Stage.Ready Y → ((Move.affine b c L).calculate Y).isSome

/-- The geometric witnesses for affine calculation are the actual pulled cores. -/
theorem affineCalculate_of_joint (affine : AffineJointLaw) (record : AffineListedLaw) : AffineCalculate := by
  intro Tag m n k d F b c L Y ready
  let K i := affineCore b c L (Y i).core
  have domain (i : Fin (d + 1)) : (K i).realDomain = (K 0).realDomain :=
    congrArg (fun D => affinePacketInput k b c L ⁻¹' D) (ready.2.2.2 i)
  have listed : Recorded (K 0) K := affineRecorded_of_joint affine record L ready.1
  have common : Stage.Common K := by
    refine ⟨?_, domain, fun i => (affineTree_positive_iff (b := b) (c := c) (L := L) _).mp
      (ready.2.1 i), listed, ?_⟩
    · intro i
      let prior := ready.2.2.1 i
      refine ⟨?_, ?_, ?_, ?_, (domain i).subset,
        fun R => ⟨R, R.refines_refl, fun A => Filter.Eventually.of_forall fun a => ?_⟩⟩
      · exact congrArg (fun g l => affineAtlas b c L (g l)) prior.backgroundAtlas
      · exact congrArg (fun g sign j l => affinePull b c L (g sign j l)) prior.background
      · exact congrArg (fun g sign j l => affinePull b c L (g sign j l)) prior.logarithm
      · exact congrArg (fun g => g ∘ affinePacketInput k b c L) prior.lift
      · exact (domain i).symm ▸ A.point_admissible a
    · intro i x hx
      rw [((Move.affine_pull c L (Y i)).2.2.1 x hx).1, Complex.ofReal_im]
  have pulls : Nonempty (Stage.Pullback Y c (affineOrdinaryMap b c L) (affinePacketInput k b c L)
      (complexAffinePacketInput k b c L)) :=
    ⟨⟨K, common, fun i => Move.affine_pull c L (Y i)⟩⟩
  simp [Move.calculate, Move.ordinary, Move.input, Move.complexInput, Stage.pull, pulls]

#print axioms affineCalculate_of_joint

#print axioms affineListed_of_joint

end Hilbert16.CleanRoom.JointGrowth
