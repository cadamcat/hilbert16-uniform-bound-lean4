import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.Statements
/-!
# Images under maps with definable coordinates

Finitely many scalar graphs determine the joint graph of a map on its
original domain. Projecting that graph gives a definable image, including
maps between zero-dimensional coordinate spaces.
-/

namespace Hilbert16.Preparation

open Set

/-- A map with definable scalar coordinates has a definable image of its domain. -/
theorem GloballySubanalytic.image_of_coordinatewise {n m : ℕ}
    {B : Set (Space n)} (hB : GloballySubanalytic B)
    (F : Space n → Space m)
    (hF : ∀ j, GloballySubanalyticOn B (fun x => F x j)) :
    GloballySubanalytic (F '' B) := by
  let src : Fin n → Fin (m + n) := fun i => i.natAdd m
  let dst : Fin m → Fin (m + n) := fun j => j.castAdd n
  let R : Set (Space (m + n)) :=
    {w | (w ∘ src) ∈ B ∧ ∀ j, w (dst j) = F (w ∘ src) j}
  have hscalar (j : Fin m) : GloballySubanalytic
      {w : Space (m + n) | (w ∘ src) ∈ B ∧ w (dst j) = F (w ∘ src) j} := by
    simpa only [GloballySubanalyticOn, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
      using GloballySubanalytic.snocCoordinatePreimage (hF j) src (dst j)
  have hdomain : GloballySubanalytic {w : Space (m + n) | (w ∘ src) ∈ B} :=
    hB.coordinatePreimage src
  have hR : GloballySubanalytic R := by
    have hall := GloballySubanalytic.forall_finset (Finset.univ : Finset (Fin m))
      (p := fun j w => (w ∘ src) ∈ B ∧ w (dst j) = F (w ∘ src) j)
      (fun j _ => hscalar j)
    convert hdomain.inter hall using 1
    ext w
    simp only [R, mem_ofPred_eq, mem_inter_iff, Finset.mem_univ, forall_const]
    constructor
    · rintro ⟨hw, hvalue⟩
      exact ⟨hw, fun j => ⟨hw, hvalue j⟩⟩
    · rintro ⟨hw, hvalue⟩
      exact ⟨hw, fun j => (hvalue j).2⟩
  have hRappend (y : Space m) (x : Space n) :
      Fin.append y x ∈ R ↔ x ∈ B ∧ ∀ j, y j = F x j := by
    change ((Fin.append y x ∘ src) ∈ B ∧
      ∀ j, (Fin.append y x) (dst j) = F (Fin.append y x ∘ src) j) ↔ _
    simp only [Function.comp_def, src, dst, Fin.append_left, Fin.append_right]
  convert (hR.exists_block (n := m) (m := n)) using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (hRappend (F x) x).mpr ⟨hx, fun _ => rfl⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨hxB, hvalue⟩ := (hRappend y x).mp hx
    exact ⟨x, hxB, (funext hvalue).symm⟩

end Hilbert16.Preparation
