import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
/-! # The next residual cannot already be consumed

A retained affine row determines its column uniquely.
Hence a position that is passive throughout the list
cannot supply the direct residual at any promotion in it.
Source: `05-elimination.tex:84–98,137–146,254–269,305–308`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d t : ℕ} {a b : Space n} {L : Space n ≃L[ℝ] Space n}
  {i j l : InputPlace}

theorem InputPlace.affine.unique (h : InputPlace.affine a b L i j)
    (g : InputPlace.affine a b L i l) : j = l := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨u, v, rfl, rfl, _, row⟩
  · rcases g with ⟨y, eq, rfl⟩ | ⟨_, _, eq, _⟩
    · exact eq
    · cases eq
  rcases g with ⟨_, eq, _⟩ | ⟨p, q, eq, rfl, _, second⟩
  · cases eq
  obtain rfl : u = p := Fin.ext (InputPlace.ordinary.inj eq)
  have read := DFunLike.congr_fun (row.symm.trans second) (fun x => (x.val : ℝ))
  have same : v.val = q.val := by
    change (v.val : ℝ) = (q.val : ℝ) at read
    exact_mod_cast read
  rw [same]

theorem Shape.keeps.unique {s : Shape m k} (h : s.keeps i j) (g : s.keeps i l) :
    j = l := by
  cases s with
  | affine => exact InputPlace.affine.unique h g
  | promotion => exact h.2.2.symm.trans g.2.2
  | _ => exact h.2.symm.trans g.2

theorem Change.preserves.unique {cs : List (Change m k)}
    (h : Change.preserves cs i j) (g : Change.preserves cs i l) : j = l := by
  unfold Change.preserves at h g
  generalize cs.filterMap Change.shape = xs at h g
  induction xs generalizing i with
  | nil => exact (show i = j from h).symm.trans g
  | cons s xs ih =>
    obtain ⟨x, hx, tail⟩ := h
    obtain ⟨y, hy, rest⟩ := g
    obtain rfl := hx.unique hy
    exact ih tail rest

theorem Change.preserves.ne_residual {cs : List (Change m k)}
    {p : Promotion n m k} {v : Option (PacketFormula d (n + 1) m k)}
    (h : Change.preserves cs i j)
    (hc : cs[t]? = some (.promotion d a p v))
    (prior : Change.preserves (cs.take t) l (InputPlace.residual p.residual)) :
    i ≠ l := by
  rintro rfl
  have split : cs = cs.take t ++ (.promotion d a p v :: cs.drop (t + 1)) := by
    have read := List.take_append_drop (t + 1) cs
    rw [List.take_add_one, hc, Option.toList_some, List.append_assoc, List.singleton_append] at read
    exact read.symm
  unfold Change.preserves at h
  rw [split, List.filterMap_append, follows_append] at h
  obtain ⟨x, start, tail⟩ := h
  have eq : x = InputPlace.residual p.residual := Change.preserves.unique start prior
  obtain ⟨_, keep, _⟩ := tail
  exact keep.2.1 eq

#print axioms InputPlace.affine.unique
#print axioms Shape.keeps.unique
#print axioms Change.preserves.unique
#print axioms Change.preserves.ne_residual

end Hilbert16.CleanRoom
