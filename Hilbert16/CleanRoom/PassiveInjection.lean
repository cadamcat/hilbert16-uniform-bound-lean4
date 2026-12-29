import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.PassiveEnumeration
/-! # Independent positions along a prefix

A retained affine row is a coordinate projection. Two such rows
cannot become the same projection, by surjectivity of the linear
change. The other changes keep each surviving position fixed.
Source: `05-elimination.tex:84–98,254–269,413–418,649–668`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n l k f b x e : ℕ} {i j q : InputPlace} {ss : List (Shape m k)}

theorem InputPlace.affine.source {a c : Space n} {L : Space n ≃L[ℝ] Space n}
    (h : InputPlace.affine a c L i q) (g : InputPlace.affine a c L j q) : i = j := by
  rcases h with ⟨r, rfl, rfl⟩ | ⟨u, v, rfl, rfl, _, row⟩
  · rcases g with ⟨s, rfl, eq⟩ | ⟨_, _, _, eq, _⟩
    · exact eq
    · cases eq
  rcases g with ⟨_, _, eq⟩ | ⟨w, z, rfl, eq, _, other⟩
  · cases eq
  obtain rfl : v = z := Fin.ext (InputPlace.ordinary.inj eq)
  obtain ⟨p, hp⟩ := L.surjective (fun i => (i.val : ℝ))
  have read := DFunLike.congr_fun (row.trans other.symm) p
  change L p u = L p w at read
  rw [hp] at read
  change (u.val : ℝ) = w.val at read
  exact congrArg InputPlace.ordinary (show u.val = w.val by exact_mod_cast read)

theorem Shape.keeps.source {s : Shape m k} (h : s.keeps i q) (g : s.keeps j q) :
    i = j := by
  cases s with
  | affine => exact InputPlace.affine.source h g
  | promotion => exact h.2.2.trans g.2.2.symm
  | _ => exact h.2.trans g.2.symm

end Hilbert16.CleanRoom
