import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.ScaleThreshold
import Hilbert16.FlagContours.Band
/-! # The raised-weight barrier at the original side contour -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FlagContours Hilbert16.CleanRoom.Calculation
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Raising the common side weight moves the nonterminal barrier
strictly below zero at the original side contour. The later scales are
read in that same band and paid by one threshold for the whole family.
Source: 02-flags.tex:581–630; 03-separation.tex:91–112,142–147. -/
theorem raisedSide_barrier_negative_at_old_side (A : ControlledPacketTests F b R ι) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign (j : Fin m) (_next : j.val + 1 < m) (u w : ℝ),
        ((A.test i).geometry.room sign j).start < u → H.Ready (A.test i).path u →
        (A.test i).geometry.error.value u ≤ 1 → (A.test i).geometry.sideWeight + 1 ≤ w →
        (((A.test i).geometry.determination sign j).barrier j w (A.test i).geometry.sidePower
          (atHeight sign u (((A.test i).geometry.room sign j).side u))).re < 0 := by
  obtain ⟨H, names, scales⟩ := room_later_scale_threshold A 2
  refine ⟨H, names, fun i sign j next u w past far error weight => ?_⟩
  let G := (A.test i).geometry
  let B := G.room sign j
  let z := atHeight sign u (B.side u)
  have hz : z.re = u := atHeight_re sign u (B.side u)
  have room : z ∈ B.domain := by
    refine ⟨hz.symm ▸ past, ?_, ?_⟩
    · rw [hz, show signedHeight sign z = B.side u from signedHeight_atHeight sign u (B.side u)]
      obtain ⟨lower, middle, _⟩ := B.ordered u past
      linarith [B.collar_positive u past, B.side_positive u past]
    · rw [hz, show signedHeight sign z = B.side u from signedHeight_atHeight sign u (B.side u)]
      linarith [(B.ordered u past).2.2, B.side_positive u past]
  let S := ∑ l ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale l z).re
  let l : Fin m := ⟨j.val + 1, next⟩
  have later : j < l := Nat.lt_succ_self _
  have large := scales i sign j l z later.le room (hz.symm ▸ far)
  have lower : 2 ≤ S := large.trans (Finset.single_le_sum (f := fun h => ((G.determination sign j).scale h z).re)
    (fun h held => by
      have positive := G.reference_positive sign j h z.re room.1
      have denom : 0 ≤ (1 + (A.test i).path.referenceLog h z.re) ^ G.bufferPower :=
        pow_nonneg (by linarith) _
      exact (div_nonneg (Real.exp_pos _).le denom).trans
        (G.retained_buffer sign j h z (Finset.mem_filter.mp held).2.le room)) (by simp [later]))
  have approximation := (Complex.abs_re_le_norm _).trans (G.side_approximation sign j z room)
  rw [Complex.sub_re, G.side_equation sign j u past, zero_sub, abs_neg, hz] at approximation
  have initial := (abs_le.mp approximation).2.trans error
  have shift : 2 ≤ (w - G.sideWeight) * S := by
    simpa only [one_mul] using mul_le_mul (show 1 ≤ w - G.sideWeight by linarith) lower (by norm_num) (by linarith)
  change ((G.determination sign j).barrier j w G.sidePower z).re < 0
  rw [barrier_re] at initial ⊢
  change _ - G.sideWeight * S - _ ≤ 1 at initial
  change _ - w * S - _ < 0
  linarith only [initial, shift]

/-- At the final band the side equation has no later-scale term, so a
larger weight leaves the barrier on that band unchanged.
Source: 02-flags.tex:581–630. -/
theorem finalBand_barrier_weight_independent {P : FreePath F} (D : BandDetermination P) {j : Fin m}
    (last : j.val + 1 = m) (w w' power : ℝ) (z : ℂ) :
    D.barrier j w power z = D.barrier j w' power z := by
  have empty : Finset.univ.filter (j < ·) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    have later := (Finset.mem_filter.mp hl).2
    exact (by have := l.isLt; omega : ¬ j.val < l.val) later
  simp [BandDetermination.barrier, empty]

#print axioms raisedSide_barrier_negative_at_old_side
#print axioms finalBand_barrier_weight_independent

end Hilbert16.CleanRoom.JointGrowth
