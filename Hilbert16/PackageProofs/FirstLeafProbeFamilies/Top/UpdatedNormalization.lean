import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildPieceValues
/-!
# The exact additional factor in a child normalization

Every old band acquires just the new coordinate at its own determination.
Source: 03-separation.tex:270–294,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
open scoped BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem probe_update_normalization_coefficient {p b : Fin m} {ell : Space m} {a : ℝ}
    (hp : p.val + 1 < m) (hb : b ≤ p) (l : Fin m) :
    (if b ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m) then Function.update ell p a l else 0) =
      (if b ≤ l ∧ l < p then ell l else 0) + (if l = p then a else 0) := by
  by_cases hlp : l = p
  · subst l
    have hbp : b ≤ (⟨p.val, p.isLt⟩ : Fin m) := hb
    have hpq : p < (⟨p.val + 1, hp⟩ : Fin m) := by
      change p.val < p.val + 1
      omega
    simp [hbp, hpq]
  · by_cases hbl : b ≤ l
    · by_cases hlq : l < (⟨p.val + 1, hp⟩ : Fin m)
      · have hlp' : l < p := by
          change l.val < p.val + 1 at hlq
          change l.val < p.val
          omega
        rw [if_pos ⟨hbl, hlq⟩, if_pos ⟨hbl, hlp'⟩, if_neg hlp]
        rw [Function.update_of_ne hlp]
        simp
      · have hlp' : ¬ (l < p) := by
          intro h
          exact hlq (by
            change l.val < p.val + 1
            change l.val < p.val at h
            omega)
        simp [hbl, hlq, hlp', hlp]
    · have hbl' : ¬ (b ≤ l ∧ l < p) := fun h => hbl h.1
      simp [hbl, hbl', hlp]

theorem probe_updated_normalization_sum {p b : Fin m} {ell : Space m} {a : ℝ}
    (hp : p.val + 1 < m) (hb : b ≤ p) (scale : Fin m → ℂ) :
    (∑ l : Fin m,
      (((if b ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m) then
        Function.update ell p a l else 0 : ℝ)) : ℂ) * scale l) =
      (∑ l : Fin m,
        (((if b ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) * scale l) +
          (a : ℂ) * scale p := by
  have hcoef (l : Fin m) :
      (((if b ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m) then
        Function.update ell p a l else 0 : ℝ)) : ℂ) =
      (((if b ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) +
        (if l = p then (a : ℂ) else 0) := by
    rw [probe_update_normalization_coefficient hp hb l]
    by_cases hlp : l = p <;> simp [hlp]
  have hsplit :
      (∑ l : Fin m,
        ((((if b ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) +
          (if l = p then (a : ℂ) else 0)) * scale l) =
        (∑ l : Fin m, (((if b ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) * scale l) +
          ∑ l : Fin m, (if l = p then (a : ℂ) else 0) * scale l := by
    calc
      _ = ∑ l : Fin m,
            (((if b ≤ l ∧ l < p then ell l else 0 : ℝ) : ℂ) * scale l +
              (if l = p then (a : ℂ) else 0) * scale l) := by
            apply Finset.sum_congr rfl
            intro l hl
            ring
      _ = _ := Finset.sum_add_distrib
  have hpSum :
      (∑ l : Fin m, (if l = p then (a : ℂ) else 0) * scale l) =
        (a : ℂ) * scale p := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro l hl hne
      simp [hne]
    · intro hpnot
      exact (hpnot (Finset.mem_univ p)).elim
  calc
    _ = ∑ l : Fin m,
          ((((if b ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) +
            (if l = p then (a : ℂ) else 0)) * scale l := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [hcoef l]
    _ = (∑ l : Fin m, (((if b ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) * scale l) +
          ∑ l : Fin m, (if l = p then (a : ℂ) else 0) * scale l := hsplit
    _ = _ := by rw [hpSum]

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
