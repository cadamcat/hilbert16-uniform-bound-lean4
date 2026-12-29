import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.LogSpec
/-!
# Partitions of profiles and the room of logarithmic fields

A finite set of profiles splits the profile index set into left and right
lists. The logarithmic field has its arguments in the doubled factor ball as
soon as the ordinary block is close to an actual ordinary block, the layer
amplitudes are small, and the state is bounded.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

/-- The number of left profiles. -/
def leftCount {r : ℕ} (S : Finset (Fin r)) : ℕ := Fintype.card {j // j ∈ S}

/-- The number of right profiles. -/
def rightCount {r : ℕ} (S : Finset (Fin r)) : ℕ := Fintype.card {j // j ∉ S}

/-- The partition of profiles into left and right lists. -/
def partitionEquiv {r : ℕ} (S : Finset (Fin r)) : Fin (leftCount S) ⊕ Fin (rightCount S) ≃ Fin r :=
  (Equiv.sumCongr (Fintype.equivFin {j // j ∈ S}).symm
    (Fintype.equivFin {j // j ∉ S}).symm).trans (Equiv.sumCompl (fun j => j ∈ S))

theorem partitionEquiv_inl {r : ℕ} (S : Finset (Fin r)) (i : Fin (leftCount S)) :
    partitionEquiv S (.inl i) ∈ S := by
  simp only [partitionEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
    Equiv.sumCompl_apply_inl]
  exact ((Fintype.equivFin {j // j ∈ S}).symm i).2

theorem partitionEquiv_inr {r : ℕ} (S : Finset (Fin r)) (i : Fin (rightCount S)) :
    partitionEquiv S (.inr i) ∉ S := by
  simp only [partitionEquiv, Equiv.trans_apply, Equiv.sumCongr_apply]
  exact ((Fintype.equivFin {j // j ∉ S}).symm i).2

/-- Norm bound for complex exponentials of real multiples of a small state. -/
theorem norm_cexp_le (b : ℝ) (z : ℂ) : ‖Complex.exp ((b : ℂ) * z)‖ ≤ Real.exp (|b| * ‖z‖) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc ((b : ℂ) * z).re ≤ ‖(b : ℂ) * z‖ := Complex.re_le_norm _
    _ = |b| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Distance of a three-block vector from a center, block by block. -/
theorem append3_dist_lt {k r : ℕ} (u : ComplexSpace k) (v : ComplexSpace r) (w : ℂ)
    (c : ComplexSpace (k + r + 1)) {R : ℝ} (hR : 0 < R)
    (hu : ∀ l, ‖u l - c (Fin.castAdd 1 (Fin.castAdd r l))‖ < R)
    (hv : ∀ l, ‖v l - c (Fin.castAdd 1 (Fin.natAdd k l))‖ < R)
    (hw : ‖w - c (Fin.natAdd (k + r) 0)‖ < R) :
    Fin.append (Fin.append u v) (fun _ : Fin 1 => w) ∈ ball c R := by
  rw [mem_ball, dist_eq_norm]
  apply (pi_norm_lt_iff hR).mpr
  intro idx
  refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) m
    · simpa using hu l
    · simpa using hv l
  · have hm : m = 0 := Subsingleton.elim _ _
    subst hm
    simpa using hw

/-- Block-wise distances of a point of a ball. -/
theorem append3_coord_lt {k r : ℕ} (u : Space k) (v : Space r) (w : ℝ)
    (c : ComplexSpace (k + r + 1)) {R : ℝ}
    (hq : complexify (Fin.append (Fin.append u v) (fun _ : Fin 1 => w)) ∈ ball c R) :
    (∀ l, ‖(u l : ℂ) - c (Fin.castAdd 1 (Fin.castAdd r l))‖ < R) ∧
    (∀ l, ‖(v l : ℂ) - c (Fin.castAdd 1 (Fin.natAdd k l))‖ < R) ∧
    ‖(w : ℂ) - c (Fin.natAdd (k + r) 0)‖ < R := by
  rw [mem_ball, dist_eq_norm] at hq
  have h : ∀ idx, ‖complexify (Fin.append (Fin.append u v) (fun _ : Fin 1 => w)) idx - c idx‖ < R :=
    fun idx => lt_of_le_of_lt (norm_le_pi_norm (complexify (Fin.append (Fin.append u v)
      (fun _ : Fin 1 => w)) - c) idx) hq
  refine ⟨fun l => ?_, fun l => ?_, ?_⟩
  · simpa [complexify] using h (Fin.castAdd 1 (Fin.castAdd r l))
  · simpa [complexify] using h (Fin.castAdd 1 (Fin.natAdd k l))
  · simpa [complexify] using h (Fin.natAdd (k + r) 0)

end Hilbert16.TerminalAnnuli
