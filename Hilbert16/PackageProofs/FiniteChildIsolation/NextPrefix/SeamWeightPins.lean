import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamWeightGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamWeights
/-!
# Exact band weights on pure pieces and collars

On a closed pure piece exactly one band has weight one. On an open
collar only its two adjacent bands contribute, with the original cutoff.
Source: 03-separation.tex:174–205,270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem seam_extended_on_closed_piece {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {p : Fin m} (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar) (sign : Bool)
    {j₀ : Fin m} {z : ℂ} (hz : z ∈ coupledClosedInterior T.geometry sign j₀ p)
    {k : Fin m} (hk : k < p) :
    extendedSeamCutoff rule sign k hk z = if k.val < j₀.val then 1 else 0 := by
  have hstart : T.geometry.commonStart < z.re := by
    simpa only [T.geometry.common_start] using hz.1.1
  have hs : (T.geometry.room sign k).start < z.re := by
    rwa [T.geometry.common_start]
  have hw := (T.geometry.room sign k).collar_positive z.re hs
  by_cases hlt : k.val < j₀.val
  · have hj0pos : 0 < j₀.val := by omega
    let prev : Fin m := ⟨j₀.val - 1, by have := j₀.isLt; omega⟩
    have hspre : k ≤ prev := by change k.val ≤ j₀.val - 1; omega
    have hmono := seam_collar_upper_mono T.geometry sign hstart hspre
    have hbound := hz.2.1 hj0pos
    have hle : (T.geometry.room sign k).good z.re + (T.geometry.room sign k).collarWidth z.re ≤
        signedHeight sign z := hmono.trans hbound
    have hleft : ¬signedHeight sign z ≤ (T.geometry.room sign k).good z.re -
        (T.geometry.room sign k).collarWidth z.re := by linarith
    simp only [extendedSeamCutoff, ite_eq_right hleft, ite_eq_left hle, ite_eq_left hlt]
  · have hge : j₀ ≤ k := le_of_not_gt hlt
    have hbound := hz.2.2 (hge.trans_lt hk)
    have hmono := seam_collar_lower_mono T.geometry sign hstart hge
    have hle : signedHeight sign z ≤ (T.geometry.room sign k).good z.re -
        (T.geometry.room sign k).collarWidth z.re := hbound.trans hmono
    simp only [extendedSeamCutoff, ite_eq_left hle, ite_eq_right hlt]

theorem bandWeight_on_closed_piece {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {p : Fin m} (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar) (sign : Bool)
    {j₀ : Fin m} (_hj₀ : j₀ ≤ p) {z : ℂ} (hz : z ∈ coupledClosedInterior T.geometry sign j₀ p)
    (j : Fin m) (hj : j ≤ p) :
    bandWeight rule sign j hj z = if j = j₀ then 1 else 0 := by
  unfold bandWeight
  have hext := fun {k : Fin m} (hk : k < p) => seam_extended_on_closed_piece rule sign hz hk
  by_cases heq : j = j₀
  · have hval : j.val = j₀.val := congr_arg Fin.val heq
    have h1 : (if hj0 : 0 < j.val then
        extendedSeamCutoff rule sign ⟨j.val - 1, by have := j.isLt; omega⟩ (by change j.val - 1 < p.val; omega) z
      else 1) = 1 := by
      split_ifs with hj0
      · rw [hext]
        have : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin m).val < j₀.val := by
          dsimp; omega
        simp only [this, ite_true]
      · rfl
    have h2 : (if hjp : j < p then
        1 - extendedSeamCutoff rule sign j hjp z
      else 1) = 1 := by
      split_ifs with hjp
      · rw [hext]
        have : ¬(j.val < j₀.val) := by omega
        simp only [this, ite_false, sub_zero]
      · rfl
    have h_rhs : (if j = j₀ then (1 : ℂ) else 0) = 1 := by
      simp only [heq, ite_true]
    rw [h_rhs, h1, h2, one_mul]
  · have h_rhs : (if j = j₀ then (1 : ℂ) else 0) = 0 := by
      simp only [heq, ite_false]
    rw [h_rhs]
    have hval_ne : j.val ≠ j₀.val := fun h => heq (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hjp : j < p := (show j.val < j₀.val from hlt).trans_le _hj₀
      have h2 : 1 - extendedSeamCutoff rule sign j hjp z = 0 := by
        rw [hext]
        simp only [hlt, ite_true, sub_self]
      rw [dif_pos hjp, h2, mul_zero]
    · have hj0 : 0 < j.val := by omega
      have hprev_lt : j.val - 1 < p.val := by change j.val ≤ p.val at hj; omega
      let prev : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
      have h1 : extendedSeamCutoff rule sign prev hprev_lt z = 0 := by
        rw [hext]
        have : ¬(prev.val < j₀.val) := by dsimp [prev]; omega
        simp only [this, ite_false]
      rw [dif_pos hj0]
      change extendedSeamCutoff rule sign prev hprev_lt z * _ = 0
      rw [h1, zero_mul]

theorem seam_extended_on_collar {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {p : Fin m} (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar) (sign : Bool)
    {j₀ : Fin m} (hj₀ : j₀ < p) {z : ℂ} (hz : z ∈ (T.geometry.room sign j₀).collar)
    {k : Fin m} (hk : k < p) :
    extendedSeamCutoff rule sign k hk z =
      if k.val < j₀.val then 1
      else if k = j₀ then (rule sign j₀ hj₀).value z
      else 0 := by
  have hstart : T.geometry.commonStart < z.re := by
    simpa only [T.geometry.common_start] using hz.1.1
  have hs : (T.geometry.room sign k).start < z.re := by
    rwa [T.geometry.common_start]
  have hw := (T.geometry.room sign k).collar_positive z.re hs
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  by_cases hlt : k.val < j₀.val
  · have hsep := collar_edges_separated T.geometry sign hstart (show k < j₀ from hlt)
    have hle : (T.geometry.room sign k).good z.re + (T.geometry.room sign k).collarWidth z.re ≤
        signedHeight sign z := by linarith
    have hleft : ¬signedHeight sign z ≤ (T.geometry.room sign k).good z.re -
        (T.geometry.room sign k).collarWidth z.re := by linarith
    simp only [extendedSeamCutoff, ite_eq_right hleft, ite_eq_left hle, ite_eq_left hlt]
  · by_cases heq : k = j₀
    · subst heq
      have hleft : ¬signedHeight sign z ≤ (T.geometry.room sign k).good z.re -
          (T.geometry.room sign k).collarWidth z.re := by linarith
      have hright : ¬(T.geometry.room sign k).good z.re +
          (T.geometry.room sign k).collarWidth z.re ≤ signedHeight sign z := by linarith
      have hext_val : extendedSeamCutoff rule sign k hk z = (rule sign k hk).value z := by
        simp only [extendedSeamCutoff, ite_eq_right hleft, ite_eq_right hright]
      have h_rhs : (if k.val < k.val then 1
          else if k = k then (rule sign k hk).value z else 0) =
          (rule sign k hk).value z := by
        simp only [lt_self_iff_false, ite_false, ite_true]
      rw [hext_val, h_rhs]
    · have hgt : j₀ < k := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      have hsep := collar_edges_separated T.geometry sign hstart hgt
      have hle : signedHeight sign z ≤ (T.geometry.room sign k).good z.re -
          (T.geometry.room sign k).collarWidth z.re := by linarith
      simp only [extendedSeamCutoff, ite_eq_left hle, ite_eq_right hlt, ite_eq_right heq]

theorem bandWeight_on_collar {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {p : Fin m} (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar) (sign : Bool)
    {j₀ : Fin m} (hj₀ : j₀ < p) {z : ℂ} (hz : z ∈ (T.geometry.room sign j₀).collar)
    (j : Fin m) (hj : j ≤ p) :
    bandWeight rule sign j hj z =
      if j = j₀ then 1 - (rule sign j₀ hj₀).value z
      else if j.val = j₀.val + 1 then (rule sign j₀ hj₀).value z
      else 0 := by
  unfold bandWeight
  have hext := fun {k : Fin m} (hk : k < p) => seam_extended_on_collar rule sign hj₀ hz hk
  by_cases heq : j = j₀
  · have hval : j.val = j₀.val := congr_arg Fin.val heq
    have h1 : (if hj0 : 0 < j.val then
        extendedSeamCutoff rule sign ⟨j.val - 1, by have := j.isLt; omega⟩ (by change j.val - 1 < p.val; omega) z
      else 1) = 1 := by
      split_ifs with hj0
      · rw [hext]
        have : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin m).val < j₀.val := by
          dsimp; omega
        simp only [this, ite_true]
      · rfl
    have h2 : (if hjp : j < p then
        1 - extendedSeamCutoff rule sign j hjp z
      else 1) = 1 - (rule sign j₀ hj₀).value z := by
      split_ifs with hjp
      · rw [hext]
        simp only [heq, lt_self_iff_false, ite_false, ite_true]
      · have : j < p := heq.symm ▸ hj₀
        exact (hjp this).elim
    have h_rhs : (if j = j₀ then 1 - (rule sign j₀ hj₀).value z
        else if j.val = j₀.val + 1 then (rule sign j₀ hj₀).value z else 0) =
        1 - (rule sign j₀ hj₀).value z := by
      simp only [heq, ite_true]
    rw [h_rhs, h1, h2, one_mul]
  · by_cases heq1 : j.val = j₀.val + 1
    · have hj0 : 0 < j.val := by omega
      have h1 : extendedSeamCutoff rule sign ⟨j.val - 1, by have := j.isLt; omega⟩ (by change j.val - 1 < p.val; omega) z =
          (rule sign j₀ hj₀).value z := by
        have hext0 := hext (k := ⟨j.val - 1, by have := j.isLt; omega⟩) (by change j.val - 1 < p.val; omega)
        have hval_eq : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin m).val = j₀.val := by
          dsimp; omega
        have hnot_lt : ¬(⟨j.val - 1, by have := j.isLt; omega⟩ : Fin m).val < j₀.val := by
          omega
        have his_eq : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin m) = j₀ := Fin.ext hval_eq
        rw [hext0]
        simp only [hnot_lt, ite_false, his_eq, ite_true]
      have h2 : (if hjp : j < p then
          1 - extendedSeamCutoff rule sign j hjp z
        else 1) = 1 := by
        split_ifs with hjp
        · rw [hext]
          have h1_lt : ¬(j.val < j₀.val) := by omega
          have h2_eq : j ≠ j₀ := heq
          simp only [h1_lt, ite_false, h2_eq, sub_zero]
        · rfl
      have h_rhs : (if j = j₀ then 1 - (rule sign j₀ hj₀).value z
          else if j.val = j₀.val + 1 then (rule sign j₀ hj₀).value z else 0) =
          (rule sign j₀ hj₀).value z := by
        simp only [heq, ite_false, heq1, ite_true]
      rw [h_rhs, dif_pos hj0, h1, h2, mul_one]
    · have h_rhs : (if j = j₀ then 1 - (rule sign j₀ hj₀).value z
          else if j.val = j₀.val + 1 then (rule sign j₀ hj₀).value z else 0) = 0 := by
        simp only [heq, ite_false, heq1]
      rw [h_rhs]
      have hval_ne : j.val ≠ j₀.val := fun h => heq (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hjp : j < p := (show j.val < j₀.val from hlt).trans hj₀
        have h2 : 1 - extendedSeamCutoff rule sign j hjp z = 0 := by
          rw [hext]
          simp only [hlt, ite_true, sub_self]
        rw [dif_pos hjp, h2, mul_zero]
      · have hgt1 : j₀.val + 1 < j.val := by omega
        have hj0 : 0 < j.val := by omega
        have hprev_lt : j.val - 1 < p.val := by change j.val ≤ p.val at hj; omega
        let prev : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
        have h1 : extendedSeamCutoff rule sign prev hprev_lt z = 0 := by
          rw [hext]
          have hprev_ge : ¬(prev.val < j₀.val) := by dsimp [prev]; omega
          have hprev_ne : prev ≠ j₀ := by
            intro h
            apply heq1
            have := congr_arg Fin.val h
            dsimp [prev] at this
            omega
          simp only [hprev_ge, ite_false, hprev_ne]
        rw [dif_pos hj0]
        change extendedSeamCutoff rule sign prev hprev_lt z * _ = 0
        rw [h1, zero_mul]

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
