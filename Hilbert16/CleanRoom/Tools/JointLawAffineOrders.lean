import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawAffinePlans
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Complete derivative requests under ordinary affine changes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {m n k : ℕ} {b c : Space n} (L : Space n ≃L[ℝ] Space n)

/-- Every old derivative direction occurs in the expansion of a new direction. -/
theorem exists_preimage_slotCoeff (s' : ComplexDerivativeSlot (n + k)) :
    ∃ s : ComplexDerivativeSlot (n + k), slotCoeff L s s' ≠ 0 := by
  obtain ⟨index, imaginary⟩ := s'
  induction index using Fin.addCases with
  | left j =>
    have coefficient : ∃ i : Fin n, L (Pi.single i (1 : ℝ)) j ≠ 0 := by
      by_contra! zero
      obtain ⟨x, hit⟩ := L.surjective (Pi.single j (1 : ℝ))
      have span : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
        ext l
        simp [Finset.sum_apply, Pi.single_apply, apply_ite]
      have row : L x = ∑ i : Fin n, x i • L (Pi.single i (1 : ℝ)) := by
        conv_lhs => rw [span]
        simp only [map_sum, map_smul]
      have one := congrFun (hit.symm.trans row) j
      simpa only [Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zero,
        mul_zero, Finset.sum_const_zero, one_ne_zero] using one
    obtain ⟨i, hi⟩ := coefficient
    exact ⟨(Fin.castAdd k i, imaginary), by simpa [slotCoeff, Fin.addCases_left] using hi⟩
  | right j => exact ⟨(Fin.natAdd n j, imaginary), by simp [slotCoeff, Fin.addCases_right]⟩

/-- Every old derivative word occurs in the expansion of a new word of the same length. -/
theorem exists_preimage_wordCoeff (v : List (ComplexDerivativeSlot (n + k))) :
    ∃ w, wordCoeff L w v ≠ 0 := by
  induction v with
  | nil => exact ⟨[], by simp [wordCoeff]⟩
  | cons s v ih =>
    obtain ⟨u, hu⟩ := exists_preimage_slotCoeff L s
    obtain ⟨w, hw⟩ := ih
    exact ⟨u :: w, by rw [wordCoeff_cons]; exact mul_ne_zero hu hw⟩

/-- Taking every word up to one order makes the derivative part of the affine round trip exact. -/
theorem push_pull_complete_words (Q : PacketRequest m n k b) (complete : CompleteDerivativeWords Q) :
    (pushRequest b c L (pullRequest b c L Q)).derivatives = Q.derivatives := by
  change pushWords L (pullWords L Q.derivatives) = Q.derivatives
  apply Finset.Subset.antisymm (pushWords_pullWords_subset L _)
  intro v hv
  obtain ⟨N, all⟩ := complete
  obtain ⟨w, coefficient⟩ := exists_preimage_wordCoeff L v
  have length := wordCoeff_ne_zero_length L coefficient
  exact (mem_pushWords L).mpr ⟨w, (mem_pullWords L).mpr
    ⟨length ▸ length_le_maxLength (n := n) (k := k) hv, fun u hu => by
      have size := wordCoeff_ne_zero_length L ((mem_expandSet L).mp hu)
      rw [all] at hv ⊢
      apply mem_wordsUpTo.mpr
      rw [size, ← length]
      exact mem_wordsUpTo.mp hv⟩, coefficient⟩

/-- Complete derivative words and the canonical room slack give an exact affine round trip. -/
theorem push_pull_normal (Q : PacketRequest m n k b) (complete : CompleteDerivativeWords Q)
    (slack : Q.ordinary.slack = canonicalSlack Q.ordinary.smaller Q.ordinary.larger) :
    pushRequest b c L (pullRequest b c L Q) = Q := by
  have words := push_pull_complete_words (c := c) L Q complete
  have room : (pushRequest b c L (pullRequest b c L Q)).ordinary = Q.ordinary := by
    change affineRoom c b L.symm (affineRoom b c L Q.ordinary) = Q.ordinary
    rw [affineRoom_roundtrip]
    exact ordinaryRoom_eq rfl rfl slack.symm
  have domains : (pushRequest b c L (pullRequest b c L Q)).ordinaryDomainRequirements =
      Q.ordinaryDomainRequirements := by
    change (Q.ordinaryDomainRequirements.map (complexAffineOrdinary b c L ⁻¹' ·)).map
      (complexAffineOrdinary c b L.symm ⁻¹' ·) = Q.ordinaryDomainRequirements
    have same : (fun U : Set (ComplexSpace n) =>
        complexAffineOrdinary c b L.symm ⁻¹' (complexAffineOrdinary b c L ⁻¹' U)) = id := by
      funext U
      ext z
      simp only [id_eq, Set.mem_preimage, complexAffineOrdinary_right_inv]
    rw [List.map_map]
    exact (congrArg (fun f => List.map f Q.ordinaryDomainRequirements) same).trans (List.map_id _)
  cases Q
  simp only [pushRequest, pullRequest, requestWithRoom] at words room domains ⊢
  simp only [words, room, domains]

/-- The pull of a selected request has complete words and the canonical slack of its rooms. -/
theorem pullRequest_normal (Q : PacketRequest m n k b) (normal : NormalRequest Q) :
    NormalRequest (pullRequest b c L Q) := by
  obtain ⟨N, all⟩ := normal.1
  have size : maxLength Q.derivatives ≤ N := by
    apply Finset.sup_le
    intro w hw
    rw [all] at hw
    exact mem_wordsUpTo.mp hw
  refine ⟨⟨maxLength Q.derivatives, ?_⟩, rfl⟩
  change pullWords L Q.derivatives = wordsUpTo (maxLength Q.derivatives)
  ext w
  rw [mem_pullWords, mem_wordsUpTo]
  refine ⟨And.left, fun lengths => ⟨lengths, ?_⟩⟩
  intro u hu
  rw [all]
  apply mem_wordsUpTo.mpr
  rw [wordCoeff_ne_zero_length L ((mem_expandSet L).mp hu)]
  exact lengths.trans size

theorem affine_normal_selection {Tag : Type} {s : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F n b} {Y : Fin s → FrameAtom C} {D : DatumFamily Y}
    {R : PacketRequest m n k c} (old : RequestSelection D (pushRequest b c L R)) :
    AffineRequestSelection L old :=
  fun e => push_pull_normal (c := c) L (old.requests e) (old.normal e).1 (old.normal e).2

#print axioms push_pull_complete_words
#print axioms push_pull_normal
#print axioms pullRequest_normal
#print axioms affine_normal_selection

end Hilbert16.CleanRoom.JointGrowth
