import Hilbert16.Preparation.AnalyticSlices
import Hilbert16.Preparation.DefinableSlices
import Hilbert16.Preparation.Statements
/-!
# Fibers of analytic cylindrical cells

Fixing an initial block of coordinates in an analytic cylindrical cell
leaves an empty set or an analytic cylindrical cell in the remaining coordinates.
-/

namespace Hilbert16.Preparation

open Set

/-- Each fixed-parameter fiber of an analytic cell is empty or an analytic cell. -/
theorem IsAnalyticCell.fixedParameters {k n : ℕ}
    {C : Set (Space (k + n))} (hC : IsAnalyticCell C) (p : Space k) :
    {y : Space n | Fin.append p y ∈ C} = ∅ ∨
      IsAnalyticCell {y : Space n | Fin.append p y ∈ C} := by
  classical
  induction n with
  | zero =>
      let S : Set (Space 0) := {y | Fin.append p y ∈ C}
      by_cases hS : S.Nonempty
      · right
        have heq : S = univ := hS.eq_univ
        change IsAnalyticCell S
        rw [heq]
        exact IsAnalyticCell.point
      · exact Or.inl (not_nonempty_iff_eq_empty.mp hS)
  | succ n ih =>
      have hs (z : Space (n + 1)) :
          Fin.append p z =
            Fin.snoc (Fin.append p (Fin.init z)) (z (Fin.last n)) := by
        rw [← Fin.append_snoc, Fin.snoc_init_self]
      have hinit (z : Space (n + 1)) :
          Fin.init (n := k + n) (α := fun _ => ℝ)
              (Fin.append (m := k) (n := n + 1) p z) =
            Fin.append p (Fin.init z) := by
        rw [hs, Fin.init_snoc (n := k + n) (α := fun _ => ℝ)]
      have hlast (z : Space (n + 1)) :
          Fin.append p z (Fin.last (k + n)) = z (Fin.last n) := by
        rw [hs, Fin.snoc_last (n := k + n) (α := fun _ => ℝ)]
      have hempty {B : Set (Space (k + n))}
          (hB : {y : Space n | Fin.append p y ∈ B} = ∅)
          (z : Space (n + 1)) :
          Fin.init (n := k + n) (α := fun _ => ℝ)
            (Fin.append (m := k) (n := n + 1) p z) ∉ B := by
        intro hz
        have hz' : Fin.init z ∈ {y : Space n | Fin.append p y ∈ B} := by
          simpa only [mem_ofPred_eq, hinit] using hz
        rw [hB] at hz'
        exact hz'
      cases hC with
      | graph hB f hf ha =>
          rename_i B
          rcases ih hB with hBempty | hBcell
          · left
            exact eq_empty_iff_forall_notMem.mpr fun z hz => hempty hBempty z hz.1
          · right
            convert IsAnalyticCell.graph hBcell (fun y => f (Fin.append p y))
              (hf.fixedParameters p) (AnalyticOn.fixedParameters ha p) using 1
            ext z
            let w : Space ((k + n) + 1) := Fin.append (m := k) (n := n + 1) p z
            change (Fin.init w ∈ B ∧ w (Fin.last (k + n)) = f (Fin.init w)) ↔
              (Fin.append p (Fin.init z) ∈ B ∧
                z (Fin.last n) = f (Fin.append p (Fin.init z)))
            simp only [w, hinit, hlast]
      | band hB f g hf hg haf hag hlt =>
          rename_i B
          rcases ih hB with hBempty | hBcell
          · left
            exact eq_empty_iff_forall_notMem.mpr fun z hz => hempty hBempty z hz.1
          · right
            convert IsAnalyticCell.band hBcell (fun y => f (Fin.append p y))
              (fun y => g (Fin.append p y)) (hf.fixedParameters p)
              (hg.fixedParameters p) (AnalyticOn.fixedParameters haf p)
              (AnalyticOn.fixedParameters hag p)
              (fun y hy => hlt (Fin.append p y) hy) using 1
            ext z
            let w : Space ((k + n) + 1) := Fin.append (m := k) (n := n + 1) p z
            change (Fin.init w ∈ B ∧ f (Fin.init w) < w (Fin.last (k + n)) ∧
              w (Fin.last (k + n)) < g (Fin.init w)) ↔
              (Fin.append p (Fin.init z) ∈ B ∧
                f (Fin.append p (Fin.init z)) < z (Fin.last n) ∧
                z (Fin.last n) < g (Fin.append p (Fin.init z)))
            simp only [w, hinit, hlast]
      | upperRegion hB f hf ha =>
          rename_i B
          rcases ih hB with hBempty | hBcell
          · left
            exact eq_empty_iff_forall_notMem.mpr fun z hz => hempty hBempty z hz.1
          · right
            convert IsAnalyticCell.upperRegion hBcell (fun y => f (Fin.append p y))
              (hf.fixedParameters p) (AnalyticOn.fixedParameters ha p) using 1
            ext z
            let w : Space ((k + n) + 1) := Fin.append (m := k) (n := n + 1) p z
            change (Fin.init w ∈ B ∧ f (Fin.init w) < w (Fin.last (k + n))) ↔
              (Fin.append p (Fin.init z) ∈ B ∧
                f (Fin.append p (Fin.init z)) < z (Fin.last n))
            simp only [w, hinit, hlast]
      | lowerRegion hB f hf ha =>
          rename_i B
          rcases ih hB with hBempty | hBcell
          · left
            exact eq_empty_iff_forall_notMem.mpr fun z hz => hempty hBempty z hz.1
          · right
            convert IsAnalyticCell.lowerRegion hBcell (fun y => f (Fin.append p y))
              (hf.fixedParameters p) (AnalyticOn.fixedParameters ha p) using 1
            ext z
            let w : Space ((k + n) + 1) := Fin.append (m := k) (n := n + 1) p z
            change (Fin.init w ∈ B ∧ w (Fin.last (k + n)) < f (Fin.init w)) ↔
              (Fin.append p (Fin.init z) ∈ B ∧
                z (Fin.last n) < f (Fin.append p (Fin.init z)))
            simp only [w, hinit, hlast]
      | cylinder hB =>
          rename_i B
          rcases ih hB with hBempty | hBcell
          · left
            exact eq_empty_iff_forall_notMem.mpr fun z hz => hempty hBempty z hz
          · right
            convert IsAnalyticCell.cylinder hBcell using 1
            ext z
            let w : Space ((k + n) + 1) := Fin.append (m := k) (n := n + 1) p z
            change Fin.init w ∈ B ↔ Fin.append p (Fin.init z) ∈ B
            simp only [w, hinit]

end Hilbert16.Preparation
