import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
/-! # Reading the retained rows of individual instructions

At a passive insertion the free block is read after the inserted
coordinates. At a solve the source inputs precede the unknown block.
In both cases a retained position denotes the identical scalar.
Source: `05-elimination.tex:48–58,84–98,254–269,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n l k q d : ℕ}

namespace InputPlace

def valid (n k : ℕ) : InputPlace → Prop
  | ordinary i => i < n
  | free j => j < k

def read : InputPlace → Space (n + k) → ℝ
  | ordinary i, x => if h : i < n then x (Fin.castAdd k ⟨i, h⟩) else 0
  | free j, x => if h : j < k then x (Fin.natAdd n ⟨j, h⟩) else 0

theorem valid_index (i : Fin (n + k)) : (ofIndex i).valid n k := by
  induction i using Fin.addCases with
  | left i => rw [ofIndex_left]; exact i.isLt
  | right j => rw [ofIndex_right]; exact j.isLt

theorem read_index (x : Space (n + k)) (i : Fin (n + k)) : (ofIndex i).read x = x i := by
  induction i using Fin.addCases <;> simp [read]

end InputPlace

namespace Instruction

def Reads {k' : ℕ} (ins : Instruction) (f : Space (l + k') → Space (n + k)) : Prop :=
  ∀ i j, ins.keeps i j → i.valid n k →
    j.valid l k' ∧ ∀ x, i.read (f x) = j.read x

theorem reads_id {ins : Instruction} (eq : ∀ i j, ins.keeps i j → i = j) :
    ins.Reads (n := n) (l := n) (k := k) (k' := k) id := by
  intro i j h ok
  obtain rfl := eq i j h
  exact ⟨ok, fun _ => rfl⟩

theorem reads_affine (b c : Space n) (L : Space n ≃L[ℝ] Space n) :
    (affine b c L).Reads (affinePacketInput k b c L) := by
  intro i j h ok
  rcases h with ⟨l, rfl, rfl⟩ | ⟨u, v, rfl, rfl, center, linear⟩
  · change l < k at ok
    refine ⟨ok, fun x => ?_⟩
    simp only [InputPlace.read, dite_eq_left ok, affinePacketInput_free]
  · have row (x : Space n) : L x u = x v := DFunLike.congr_fun linear x
    refine ⟨v.isLt, fun x => ?_⟩
    simp [InputPlace.read, affineOrdinaryMap, center, row]

theorem reads_passive (u : Space q) :
    (passive u).Reads (n := n) (l := n + q) (k := k) (passiveInputProjection n q k) := by
  intro i j h ok
  change i = j at h
  subst j
  cases i with
  | ordinary j =>
    change j < n at ok
    have hi : j < n + q := by omega
    refine ⟨hi, fun x => ?_⟩
    simp only [InputPlace.read, dite_eq_left ok, dite_eq_left hi, passiveInputProjection,
      coordinateSelector_apply, passiveInputIndex, Fin.addCases_left]
    rfl
  | free j =>
    change j < k at ok
    refine ⟨ok, fun x => ?_⟩
    simp only [InputPlace.read, dite_eq_left ok, passiveInputProjection,
      coordinateSelector_apply, passiveInputIndex, Fin.addCases_right]

theorem reads_section (n : ℕ) :
    (restrict n).Reads (n := n + 1) (l := n) (k := k) (Move.insert n k) := by
  intro i j h ok
  obtain ⟨ret, rfl⟩ := h
  cases i with
  | ordinary j =>
    change j < n at ret
    change j < n + 1 at ok
    refine ⟨ret, fun x => ?_⟩
    simp only [InputPlace.read, dite_eq_left ret, dite_eq_left ok, Move.insert, Fin.append_left]
    exact Fin.snoc_castSucc _ _ ⟨j, ret⟩
  | free j =>
    change j < k at ok
    refine ⟨ok, fun x => ?_⟩
    simp only [InputPlace.read, dite_eq_left ok, Move.insert, Fin.append_right]

theorem reads_solve (b : Space n) (u : Space q) (idx : Fin q → Fin (d + 1))
    (root : Space (n + k) → Space q) :
    (solve b u idx).Reads (n := n + q) (l := n) (k := k)
      (fun x => realOrdinaryGraphInput x (root x)) := by
  intro i j h ok
  obtain ⟨ret, rfl⟩ := h
  cases i with
  | ordinary j =>
    change j < n at ret
    change j < n + q at ok
    refine ⟨ret, fun x => ?_⟩
    simp only [InputPlace.read, dite_eq_left ret, dite_eq_left ok, realOrdinaryGraphInput, Fin.append_left]
    exact Fin.append_left _ (root x) ⟨j, ret⟩
  | free j =>
    change j < k at ok
    refine ⟨ok, fun x => ?_⟩
    simp only [InputPlace.read, dite_eq_left ok, realOrdinaryGraphInput, Fin.append_right]
    rfl

#print axioms reads_affine
#print axioms reads_passive
#print axioms reads_section
#print axioms reads_solve

end Instruction
end Hilbert16.CleanRoom
