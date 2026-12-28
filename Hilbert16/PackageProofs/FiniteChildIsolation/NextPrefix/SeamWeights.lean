import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamWeightGeometry
/-!
# Bounded seam weights on the original band rooms

Extend the supplied cutoff functions by their constant values. Their
consecutive products form bounded weights that stop at the selected join.
Source: 03-separation.tex:174–205,270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

open scoped Classical in
def extendedSeamCutoff {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {p : Fin m} (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar) (sign : Bool) (j : Fin m)
    (hj : j < p) (z : ℂ) : ℂ :=
  if signedHeight sign z ≤ (T.geometry.room sign j).good z.re -
      (T.geometry.room sign j).collarWidth z.re then 0
  else if (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re ≤
      signedHeight sign z then 1
  else (rule sign j hj).value z

def bandWeight {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {p : Fin m}
    (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar) (sign : Bool) (j : Fin m) (hj : j ≤ p) (z : ℂ) : ℂ :=
  (if hj0 : 0 < j.val then
    extendedSeamCutoff rule sign ⟨j.val - 1, by have := j.isLt; omega⟩ (by change j.val - 1 < p.val; omega) z
  else 1) *
  (if hjp : j < p then
    1 - extendedSeamCutoff rule sign j hjp z
  else 1)

theorem seam_extended_mem_Icc {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {p : Fin m} (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar) (sign : Bool)
    {j : Fin m} (hj : j < p) {z : ℂ} (hstart : T.geometry.commonStart < z.re) :
    extendedSeamCutoff rule sign j hj z ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1 := by
  have hs : (T.geometry.room sign j).start < z.re := by
    rwa [T.geometry.common_start]
  simp only [extendedSeamCutoff]
  split_ifs with h1 h2
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  · have hcollar := mem_collar_of_between_edges (T.geometry.room sign j) hs
      (lt_of_not_ge h1) (lt_of_not_ge h2)
    exact (rule sign j hj).real_range z hcollar

theorem norm_seam_extended_le_one {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {p : Fin m} (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar) (sign : Bool)
    {j : Fin m} (hj : j < p) {z : ℂ} (hstart : T.geometry.commonStart < z.re) :
    ‖extendedSeamCutoff rule sign j hj z‖ ≤ 1 := by
  obtain ⟨r, ⟨h0, h1⟩, heq⟩ := seam_extended_mem_Icc rule sign hj hstart
  rw [← heq, Complex.norm_real, Real.norm_of_nonneg h0]
  exact h1

theorem norm_one_sub_seam_extended_le_one {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {p : Fin m} (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar) (sign : Bool)
    {j : Fin m} (hj : j < p) {z : ℂ} (hstart : T.geometry.commonStart < z.re) :
    ‖1 - extendedSeamCutoff rule sign j hj z‖ ≤ 1 := by
  obtain ⟨r, ⟨h0, h1⟩, heq⟩ := seam_extended_mem_Icc rule sign hj hstart
  rw [← heq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
  rw [Real.norm_of_nonneg (by linarith)]
  linarith

theorem norm_bandWeight_le_one {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {p : Fin m} (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar) (sign : Bool)
    (j : Fin m) (hj : j ≤ p) {z : ℂ} (hstart : T.geometry.commonStart < z.re) :
    ‖bandWeight rule sign j hj z‖ ≤ 1 := by
  unfold bandWeight
  have h1 : ‖if hj0 : 0 < j.val then
      extendedSeamCutoff rule sign ⟨j.val - 1, by have := j.isLt; omega⟩ (by change j.val - 1 < p.val; omega) z
    else 1‖ ≤ 1 := by
    split_ifs with hj0
    · exact norm_seam_extended_le_one rule sign _ hstart
    · simp
  have h2 : ‖if hjp : j < p then
      1 - extendedSeamCutoff rule sign j hjp z
    else 1‖ ≤ 1 := by
    split_ifs with hjp
    · exact norm_one_sub_seam_extended_le_one rule sign hjp hstart
    · simp
  have hA0 : 0 ≤ ‖if hj0 : 0 < j.val then
      extendedSeamCutoff rule sign ⟨j.val - 1, by have := j.isLt; omega⟩ (by change j.val - 1 < p.val; omega) z
    else 1‖ := norm_nonneg _
  have hB0 : 0 ≤ ‖if hjp : j < p then
      1 - extendedSeamCutoff rule sign j hjp z
    else 1‖ := norm_nonneg _
  rw [norm_mul]
  nlinarith

theorem bandWeight_stops_at_join {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {p : Fin m} (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar) (sign : Bool)
    {j : Fin m} (hj : j ≤ p) (hjp : j < p) {z : ℂ} (hs : (T.geometry.room sign j).start < z.re)
    (hval : bandWeight rule sign j hj z ≠ 0) :
    signedHeight sign z < (T.geometry.room sign j).good z.re +
      (T.geometry.room sign j).collarWidth z.re := by
  by_contra hgt
  have hle : (T.geometry.room sign j).good z.re +
      (T.geometry.room sign j).collarWidth z.re ≤ signedHeight sign z := le_of_not_gt hgt
  have hw := (T.geometry.room sign j).collar_positive z.re hs
  have hleft : ¬signedHeight sign z ≤ (T.geometry.room sign j).good z.re -
      (T.geometry.room sign j).collarWidth z.re := by linarith
  have hext : extendedSeamCutoff rule sign j hjp z = 1 := by
    simp only [extendedSeamCutoff, ite_eq_right hleft, ite_eq_left hle]
  unfold bandWeight at hval
  simp only [hjp, dite_true, hext, sub_self, mul_zero, ne_eq, not_true_eq_false] at hval

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
