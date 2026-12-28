import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Writing
/-!
# Sets defined by signs

Sets defined by the signs of finitely many functions of a class are closed
under complements, finite intersections and finite unions, and contain the
strict and non-strict comparisons of two functions of the class when the
class is closed under subtraction.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

namespace RSet

variable {n : ℕ} {P : (Space n → ℝ) → Prop}

theorem univ' : RSet P (univ : Set (Space n)) :=
  ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun _ => True, by ext; simp⟩

theorem compl {S : Set (Space n)} (h : RSet P S) : RSet P Sᶜ := by
  obtain ⟨k, g, hg, Q, rfl⟩ := h
  exact ⟨k, g, hg, fun τ => ¬ Q τ, by ext; simp⟩

theorem empty' : RSet P (∅ : Set (Space n)) := by
  simpa using (univ' (P := P)).compl

theorem inter {S T : Set (Space n)} (hS : RSet P S) (hT : RSet P T) : RSet P (S ∩ T) := by
  obtain ⟨k, g, hg, Q, rfl⟩ := hS
  obtain ⟨l, h, hh, Q', rfl⟩ := hT
  refine ⟨k + l, Fin.append g h, fun i => Fin.addCases (fun j => by simpa using hg j)
    (fun j => by simpa using hh j) i,
    fun τ => Q (fun i => τ (Fin.castAdd l i)) ∧ Q' (fun j => τ (Fin.natAdd k j)), ?_⟩
  ext x
  simp

theorem union {S T : Set (Space n)} (hS : RSet P S) (hT : RSet P T) : RSet P (S ∪ T) := by
  have h := (hS.compl.inter hT.compl).compl
  rwa [compl_inter, compl_compl, compl_compl] at h

theorem diff {S T : Set (Space n)} (hS : RSet P S) (hT : RSet P T) : RSet P (S \ T) :=
  hS.inter hT.compl

theorem iInter {k : ℕ} {S : Fin k → Set (Space n)} (h : ∀ i, RSet P (S i)) :
    RSet P (⋂ i, S i) := by
  induction k with
  | zero => simpa using (univ' (P := P))
  | succ k ih =>
      have h1 := ih (S := fun i => S i.castSucc) (fun i => h _)
      have h2 := h1.inter (h (Fin.last k))
      convert h2 using 1
      ext x
      simp only [mem_iInter, mem_inter_iff]
      constructor
      · intro hx
        exact ⟨fun i => hx _, hx _⟩
      · rintro ⟨hx, hl⟩ i
        refine Fin.lastCases hl (fun j => hx j) i

theorem iUnion {k : ℕ} {S : Fin k → Set (Space n)} (h : ∀ i, RSet P (S i)) :
    RSet P (⋃ i, S i) := by
  have := (iInter (fun i => (h i).compl)).compl
  simpa only [← compl_iUnion, compl_compl] using this

/-- A sign condition on one function. -/
theorem sign_eq {g : Space n → ℝ} (hg : P g) (s : SignType) :
    RSet P {x | SignType.sign (g x) = s} :=
  ⟨1, fun _ => g, fun _ => hg, fun τ => τ 0 = s, by ext; simp⟩

theorem pos {g : Space n → ℝ} (hg : P g) : RSet P {x | 0 < g x} := by
  convert sign_eq hg 1 using 1
  ext x
  simp [sign_eq_one_iff]

theorem neg {g : Space n → ℝ} (hg : P g) : RSet P {x | g x < 0} := by
  convert sign_eq hg (-1) using 1
  ext x
  simp [sign_eq_neg_one_iff]

theorem zero {g : Space n → ℝ} (hg : P g) : RSet P {x | g x = 0} := by
  convert sign_eq hg 0 using 1
  ext x
  simp [sign_eq_zero_iff]

theorem lt {g h : Space n → ℝ} (hP : ReducedAlgebra P) (hg : P g) (hh : P h) :
    RSet P {x | g x < h x} := by
  convert pos (hP.sub hh hg) using 1
  ext x
  simp [sub_pos]

theorem eq {g h : Space n → ℝ} (hP : ReducedAlgebra P) (hg : P g) (hh : P h) :
    RSet P {x | g x = h x} := by
  convert zero (hP.sub hg hh) using 1
  ext x
  simp [sub_eq_zero]

theorem le {g h : Space n → ℝ} (hP : ReducedAlgebra P) (hg : P g) (hh : P h) :
    RSet P {x | g x ≤ h x} := by
  convert (lt hP hh hg).compl using 1
  ext x
  simp

theorem congr {S T : Set (Space n)} (h : RSet P S) (hST : S = T) : RSet P T := hST ▸ h

theorem mono {Q : (Space n → ℝ) → Prop} (hPQ : ∀ f, P f → Q f) {S : Set (Space n)}
    (h : RSet P S) : RSet Q S := by
  obtain ⟨k, g, hg, R, rfl⟩ := h
  exact ⟨k, g, fun i => hPQ _ (hg i), R, rfl⟩

end RSet

end Hilbert16.SetCells.Reduced
