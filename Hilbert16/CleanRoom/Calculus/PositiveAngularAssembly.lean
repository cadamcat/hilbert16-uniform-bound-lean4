import Hilbert16.CleanRoom.Calculus.PositiveJetsInterior
import Hilbert16.CleanRoom.Calculus.PositiveFreeInterior
/-! # The angular positive estimates of a datum, assembled

When the continuation answers on forward targets, the responses of a datum and its continuation carry the angular
positive estimates once the analytic core of the separation argument holds on such responses: the
deleted negative children of the planned truncations are exponentially small against their budgets, and inside the
contours the ordinary jets of the zero-prefix raws are bounded, converge to the exponent-zero germ and decay after a
free derivative, at every band.

The cuts are the source cuts below one more than the budget. Their finitely many children, together with the finitely
many strictly positive children of zero prefixes below the ceiling of the gap budgets, fix the margin `η` of the side
weight. The cleaned transitions, the gaps, the presence of the zero-prefix raws and the estimates on the owning
fringes are proved from these inputs.

The kept children of a gap transition of the working request which is not one of the asking request are read through
the label growth of a growth extension; the terminal ones ask the closed larger box in their coefficient domains, which
the planned truncations of the datum give.
Source: `03-separation.tex:91–147,263–265`; `04-calculus.tex:34–77,128–134,197–205,223–231,494–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One margin for the strictly positive children of all zero prefixes up to a bound: a positive number at most a
quarter of each of them. Source: `04-calculus.tex:291–309,494–537`. -/
theorem exists_zero_children_margin (C : PacketCore Tag F n b) (B : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ sign (j : Fin m) (a : ℝ), a ∈ C.tree.children sign j 0 → 0 < a → a ≤ B → 4 * η ≤ a := by
  classical
  let X : Finset ℝ := Finset.univ.biUnion fun sj : Bool × Fin m =>
    ((C.tree.children_left_finite sj.1 sj.2 0 B).toFinset.filter (0 < ·)).image (· / 4)
  have positive : ∀ x ∈ X, 0 < x := by
    intro x hx
    obtain ⟨_, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have := (Finset.mem_filter.mp ha).2
    positivity
  have member : ∀ sign (j : Fin m) (a : ℝ), a ∈ C.tree.children sign j 0 → 0 < a → a ≤ B → a / 4 ∈ X := by
    intro sign j a child pos le
    refine Finset.mem_biUnion.mpr ⟨(sign, j), Finset.mem_univ _, Finset.mem_image.mpr ⟨a, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨child, le⟩, pos⟩
  by_cases nonempty : X.Nonempty
  · refine ⟨X.min' nonempty, positive _ (X.min'_mem nonempty), fun sign j a child pos le => ?_⟩
    have := X.min'_le _ (member sign j a child pos le)
    linarith
  · exact ⟨1, one_pos, fun sign j a child pos le => absurd ⟨_, member sign j a child pos le⟩ nonempty⟩

section Assembly

variable {C : PacketCore Tag F n b}

/-- A child label of a band below the last is not terminal. -/
theorem child_ne_last {j : Fin m} (h : j.val + 1 < m) (α : Space j.val) (a : ℝ) :
    (PacketLabel.child j α a).1 ≠ Fin.last m := by
  intro eq
  have := congrArg Fin.val eq
  simp only [PacketLabel.child, Fin.val_last] at this
  omega

end Assembly

end Hilbert16.CleanRoom
