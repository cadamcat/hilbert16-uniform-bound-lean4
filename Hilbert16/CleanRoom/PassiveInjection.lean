import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.PassiveCapacity
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveChronology
import Hilbert16.CleanRoom.PassiveEnumeration
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
/-! # Independent positions along a prefix

A retained affine row is a coordinate projection. Two such rows
cannot become the same projection, by surjectivity of the linear
change. The other changes keep each surviving position fixed.
Source: `05-elimination.tex:84–98,254–269,413–418,649–668`. -/

set_option autoImplicit false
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

theorem Follows.unique_source (h : Follows Shape.keeps ss i q)
    (g : Follows Shape.keeps ss j q) : i = j := by
  induction ss generalizing i j with
  | nil => exact (show i = q from h).trans (show j = q from g).symm
  | cons s ss ih =>
    obtain ⟨u, a, r⟩ := h
    obtain ⟨v, c, t⟩ := g
    obtain rfl := ih r t
    exact a.source c

theorem Follows.free_source (h : Follows Shape.keeps ss i (.free f)) : i = .free f := by
  induction ss generalizing i with
  | nil => exact h
  | cons s ss ih =>
    obtain ⟨u, a, r⟩ := h
    obtain rfl := ih r
    cases s with
    | affine =>
      rcases a with ⟨v, rfl, eq⟩ | ⟨_, _, _, eq, _⟩
      · exact eq.symm
      · cases eq
    | promotion => exact a.2.2
    | _ => exact a.2

theorem Follows.target_valid (size : Follows Shape.fits ss n l)
    (h : Follows Shape.keeps ss i q) (ok : i.valid n k) : q.valid l k := by
  induction ss generalizing n i with
  | nil =>
    obtain rfl : n = l := size
    obtain rfl : i = q := h
    exact ok
  | cons s ss ih =>
    obtain ⟨a, dim, rest⟩ := size
    obtain ⟨z, step, path⟩ := h
    apply ih rest path
    cases s with
    | affine =>
      rcases step with ⟨_, rfl, rfl⟩ | ⟨u, v, rfl, rfl, _⟩
      · exact ok
      rw [dim.2]
      exact v.isLt
    | restrict =>
      rw [← step.2, dim.2]
      cases i with
      | ordinary => exact step.1
      | free => exact ok
    | promotion =>
      rw [← step.2.2, dim.2]
      cases i with
      | ordinary => exact step.1
      | free => exact ok
    | _ => rwa [← step.2, dim.2, ← dim.1]

theorem InputPlace.valid.index (h : i.valid n k) :
    ∃ j : Fin (n + k), i = InputPlace.ofIndex j := by
  cases i with
  | ordinary u => exact ⟨Fin.castAdd k ⟨u,h⟩, (InputPlace.ofIndex_left (k := k) (⟨u,h⟩ : Fin n)).symm⟩
  | free u => exact ⟨Fin.natAdd n ⟨u,h⟩, (InputPlace.ofIndex_right (n := n) (⟨u,h⟩ : Fin k)).symm⟩

theorem Shape.passive_permutation (old : Fin b → Fin (n + k)) (free : Fin f ↪ Fin k)
    (original : ∀ i, Fin.natAdd n (free i) ∈ range old)
    (size : Follows Shape.fits ss n l) (count : x + e + f = l + k)
    (le : e ≤ (passiveInputs old ss).card) :
    ∃ π : Fin (x + e + f) ≃ Fin (l + k),
      (∀ j, π (Fin.natAdd (x + e) j) = Fin.natAdd l (free j)) ∧
        ∀ i, Follows Shape.keeps ss (InputPlace.ofIndex (exogenous old ss le i))
          (InputPlace.ofIndex (π (Fin.castAdd f (Fin.natAdd x i)))) := by
  have ends (i : Fin e) : ∃ j : Fin (l + k),
      Follows Shape.keeps ss (InputPlace.ofIndex (exogenous old ss le i)) (InputPlace.ofIndex j) := by
    obtain ⟨_, q, path⟩ := mem_passiveInputs.mp (exogenous_mem old ss le i)
    obtain ⟨j, rfl⟩ := (Follows.target_valid size path (InputPlace.valid_index _)).index
    exact ⟨j, path⟩
  choose pos follows using ends
  let extra : Fin e ↪ Fin (l + k) := ⟨pos, by
    intro i j eq
    have h := follows i
    rw [eq] at h
    exact (exogenous old ss le).injective (InputPlace.ofIndex_injective
      (h.unique_source (follows j)))⟩
  let kept : Fin f ↪ Fin (l + k) := ⟨fun i => Fin.natAdd l (free i), by
    intro i j eq
    exact free.injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))⟩
  have apart (i : Fin e) (j : Fin f) : extra i ≠ kept j := by
    intro eq
    change pos i = Fin.natAdd l (free j) at eq
    have h := follows i
    rw [eq, InputPlace.ofIndex_right] at h
    have same := InputPlace.ofIndex_injective
      (h.free_source.trans (InputPlace.ofIndex_right (n := n) (free j)).symm)
    exact (mem_passiveInputs.mp (exogenous_mem old ss le i)).1 (same.symm ▸ original j)
  obtain ⟨π, fixed, placed⟩ := positions_permutation extra kept apart count
  exact ⟨π, fixed, fun i => by rw [placed]; exact follows i⟩

#print axioms Follows.unique_source
#print axioms Follows.target_valid
#print axioms Shape.passive_permutation

end Hilbert16.CleanRoom
