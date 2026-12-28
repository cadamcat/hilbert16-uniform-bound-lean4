import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.Retest.PrefixSupport
/-! # The prescribed promotion on an enlarged ordinary tuple

Move a bounded residual to its retained position, keep a
free residual at the same free index, and insert a zero
coefficient for every extra ordinary variable. The direct
input of the new promotion is the old one under this
insertion.
Source: `05-elimination.tex:103–115,138–155,254–269,305–314`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Promotion

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k m' l k' : ℕ}

def lower (σ : Fin (n + 1) ↪ Fin (l + 1))
    (ord : ∀ i, (σ i).val = (l - n) + i.val) (i : Fin n) : Fin l :=
  ⟨(σ i.castSucc).val, by
    have le := (σ (Fin.last n)).isLt
    rw [ord, Fin.val_last] at le
    rw [ord, Fin.val_castSucc]
    omega⟩

theorem lower_slot (σ : Fin (n + 1) ↪ Fin (l + 1))
    (ord : ∀ i, (σ i).val = (l - n) + i.val) (i : Fin n) :
    σ i.castSucc = (lower σ ord i).castSucc := Fin.ext rfl

def padded (p : Promotion n m k) (ν : Space m')
    (strict : 0 < exponentOfCoordinates m' ν)
    (σ : Fin (n + 1) ↪ Fin (l + 1)) (ord : ∀ i, (σ i).val = (l - n) + i.val)
    (hk : k = k') : Promotion l m' k' :=
  ⟨ν, strict, p.sign, PacketFormula.pad σ p.remainder, p.constant,
    match p.residual with
    | .bounded i => .bounded (lower σ ord i)
    | .free i => .free (Fin.cast hk i)⟩

variable (p : Promotion n m k) (ν : Space m') (strict : 0 < exponentOfCoordinates m' ν)
  (σ : Fin (n + 1) ↪ Fin (l + 1)) (ord : ∀ i, (σ i).val = (l - n) + i.val)
  (hk : k = k')

theorem retains_padded : p.retains (p.padded ν strict σ ord hk) (Fin.cast hk) := by
  refine ⟨rfl, rfl, σ, ord, PacketFormula.pad_apply σ p.remainder,
    PacketFormula.pad_zero σ p.remainder, ?_⟩
  simp only [padded]
  cases p.residual with
  | bounded i => exact lower_slot σ ord i
  | free i => rfl

theorem padded_directSlot :
    (p.padded ν strict σ ord hk).directSlot =
      Fin.addCases (fun j => Fin.castAdd k' (σ j))
        (fun j => Fin.natAdd (l + 1) (Fin.cast hk j)) p.directSlot := by
  cases h : p.residual with
  | bounded i => simp only [directSlot, padded, h, Fin.addCases_left, lower_slot σ ord]
  | free i => simp only [directSlot, padded, h, Fin.addCases_right]

#print axioms lower_slot
#print axioms retains_padded
#print axioms padded_directSlot

end Hilbert16.CleanRoom.Promotion
