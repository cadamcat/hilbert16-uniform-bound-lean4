import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RequirementMapLeftInverse
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Inverse
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # Finite preparation of requests under an affine change -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b c : Space n}

/-- Invertibility makes every old derivative direction occur in the image of
some new direction. Source: 04-calculus.tex:34–41,185–241. -/
theorem affine_slot_covered (L : Space n ≃L[ℝ] Space n)
    (s : ComplexDerivativeSlot (n + k)) :
    ∃ t, slotCoeff L t s ≠ 0 := by
  classical
  by_contra! h
  have hinv := slotCoeff_comp L.symm s s
  simp only [ContinuousLinearEquiv.symm_symm, ite_true] at hinv
  have hzero : (∑ t : ComplexDerivativeSlot (n + k),
      (slotCoeff L.symm s t : ℂ) * (slotCoeff L t s : ℂ)) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    rw [h t, Complex.ofReal_zero, mul_zero]
  rw [hzero] at hinv
  norm_num at hinv

/-- Every old word occurs in an expansion of a new word of the same length.
Source: 04-calculus.tex:34–41,185–241. -/
theorem affine_word_covered (L : Space n ≃L[ℝ] Space n)
    (v : List (ComplexDerivativeSlot (n + k))) :
    ∃ w, w.length = v.length ∧ wordCoeff L w v ≠ 0 := by
  induction v with
  | nil => exact ⟨[], rfl, by simp [wordCoeff]⟩
  | cons s v ih =>
    obtain ⟨t, ht⟩ := affine_slot_covered L s
    obtain ⟨w, hw, hcoeff⟩ := ih
    exact ⟨t :: w, by simp [hw], by
      rw [wordCoeff_cons]
      exact mul_ne_zero ht hcoeff⟩

/-- Full words through the largest requested order cover the original words
after the affine change. Source: 04-calculus.tex:34–41,227–229. -/
theorem affine_full_words_cover (L : Space n ≃L[ℝ] Space n)
    (S : Finset (List (ComplexDerivativeSlot (n + k)))) :
    S ⊆ pushWords L (wordsUpTo (maxLength S)) := by
  intro v hv
  obtain ⟨w, hw, hcoeff⟩ := affine_word_covered L v
  exact (mem_pushWords L).mpr ⟨w,
    mem_wordsUpTo.mpr (by simpa only [hw] using length_le_maxLength hv), hcoeff⟩

/-- Pull the rooms of an old request and ask all derivative words through its
largest order. Other finite controls are retained.
Source: 04-calculus.tex:34–41,227–229. -/
def affineInputRequest (L : Space n ≃L[ℝ] Space n)
    (Q : PacketRequest m n k b) : PacketRequest m n k c :=
  { pullRequest b c L Q with
    derivatives := wordsUpTo (maxLength Q.derivatives)
    derivatives_sublist := by
      intro w hw v hv
      exact mem_wordsUpTo.mpr (hv.length_le.trans (mem_wordsUpTo.mp hw)) }

/-- The pushed preparation enlarges the actual old request, including its
derivative words and ordinary domain requirements.
Source: 04-calculus.tex:34–41,227–229. -/
theorem affineInputRequest_refines (L : Space n ≃L[ℝ] Space n)
    (Q : PacketRequest m n k b) :
    Q.Refines (pushRequest b c L (affineInputRequest L Q)) := by
  refine ⟨subset_rfl, subset_rfl, affine_full_words_cover L Q.derivatives,
    (fun _ h => h), le_rfl, (fun _ => le_rfl), (fun _ h => h), subset_rfl,
    le_rfl, le_rfl, le_rfl, ?_, ?_, ?_⟩
  · intro z hz
    change complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm z) ∈
      Q.ordinary.smaller at hz
    rwa [complexAffineOrdinary_right_inv] at hz
  · intro z hz
    change complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm z) ∈
      Q.ordinary.larger at hz
    rwa [complexAffineOrdinary_right_inv] at hz
  · exact requirements_mem_map_preimage_of_leftInverse (complexAffineOrdinary c b L.symm)
      (complexAffineOrdinary b c L) (complexAffineOrdinary_right_inv b c L) (fun _ h => h)

/-- An arbitrary ready old request has a ready pushed preparation. The
preparation is chosen before the controlled family, without a readiness-range
premise. Source: 04-calculus.tex:34–41,227–229. -/
theorem RoomComplexPathSupply.affine_ready_exists {C : PacketCore Tag F n b}
    {D : PacketData C} (V : RoomComplexPathSupply C D)
    (L : Space n ≃L[ℝ] Space n) (R : PacketRequest m n k c) :
    ∃ Q : PacketRequest m n k c, V.ready (pushRequest b c L R) (pushRequest b c L Q) := by
  obtain ⟨Q, hQ⟩ := V.ready_exists (pushRequest b c L R)
  refine ⟨affineInputRequest L Q, ?_⟩
  exact V.ready_enlarge _ _ _ hQ (affineInputRequest_refines L Q) rfl
    (fun _ h => h) le_rfl le_rfl

end Hilbert16.InversePackets.DatumEstimates
