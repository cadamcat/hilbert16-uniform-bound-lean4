import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # The window of a transition has finitely many terminal coefficient domains

Below the budget of a transition the primitive tree at its prefix and the background trees at the
zero prefix have finitely many children (`PacketTree.children_left_finite`), so the terminal labels
of its window, and their coefficient domains, form a finite set.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. The set is contained in the image under
`fun p => (C.coefficient p.1 p.2).domain` of a finite set of pairs `(sign, ν)`: for both signs,
the children `a < max 0 t.budget + 1` of `C.tree.children sign t.band t.prefixValues` and of
`(C.backgroundAtlas l).tree.children sign j 0` for the finitely many `j l : Fin m`; each child set
below a bound is finite (`PacketTree.children_left_finite`, PacketCoefficients.lean), and the
terminal exponent of `PacketLabel.child j α a` is a function of `(j, α, a)`. `Set.Finite.subset`
with `Set.Finite.image`, `Set.Finite.union` and `Set.finite_iUnion` over `Fin m` and `Bool`. -/
/-- Children of one node strictly below a bound form a finite set. -/
private theorem children_strictly_below_finite
    (T : PacketTree m n b) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) :
    (T.children sign j α ∩ Set.Iio M).Finite :=
  (T.children_left_finite sign j α M).subset fun _ ha => ⟨ha.1, mem_Iic_of_Iio ha.2⟩

/-- Coefficient domains of the terminal children of one node, strictly below a bound. -/
private theorem terminalChildDomains_finite (C : PacketCore Tag F n b)
    (T : PacketTree m n b) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) :
    (⋃ a ∈ T.children sign j α ∩ Set.Iio M,
      if h : (PacketLabel.child j α a).1 = Fin.last m then
        {(C.coefficient sign ((PacketLabel.child j α a).terminalExponent h)).domain}
      else
        ∅).Finite :=
  (children_strictly_below_finite T sign j α M).biUnion fun a _ => by
    by_cases h : (PacketLabel.child j α a).1 = Fin.last m
    · rw [dite_eq_left h]
      exact Set.finite_singleton _
    · rw [dite_eq_right h]
      exact Set.finite_empty

/-- Terminal coefficient domains of the zero-prefix children of every background tree,
strictly below a bound. -/
private theorem backgroundWindowDomains_finite (C : PacketCore Tag F n b) (M : ℝ) :
    (⋃ (sign : Bool) (j : Fin m) (l : Fin m),
      ⋃ a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∩ Set.Iio M,
        if h : (PacketLabel.child j 0 a).1 = Fin.last m then
          {(C.coefficient sign ((PacketLabel.child j 0 a).terminalExponent h)).domain}
        else
          ∅).Finite := by
  refine Set.finite_iUnion fun sign => ?_
  refine Set.finite_iUnion fun j => ?_
  refine Set.finite_iUnion fun l => ?_
  exact terminalChildDomains_finite C (C.backgroundAtlas l).tree sign j 0 M

/-- The terminal coefficient domains of the window of a transition form a finite set.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/
theorem PacketRequest.transitionWindowDomains_finite (C : PacketCore Tag F n b)
    (t : TransitionRequest m) :
    {U : Set (ComplexSpace n) | ∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
      (a : ℝ), a < max 0 t.budget + 1 ∧
      ((t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
          α = PacketLabel.child t.band t.prefixValues a) ∨
        ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
          α = PacketLabel.child j 0 a) ∧
      U = (C.coefficient sign (α.terminalExponent hα)).domain}.Finite := by
  have hprim :=
    terminalChildDomains_finite C C.tree t.sign t.band t.prefixValues (max 0 t.budget + 1)
  have hbg := backgroundWindowDomains_finite C (max 0 t.budget + 1)
  refine (hprim.union hbg).subset ?_
  intro U hU
  obtain ⟨sign, α, hα, a, ha, hcase, rfl⟩ := hU
  rcases hcase with ⟨hsign, hmem, rfl⟩ | ⟨j, l, hmem, rfl⟩
  · subst hsign
    exact Or.inl (Set.mem_biUnion ⟨hmem, ha⟩ (by
      rw [dite_eq_left hα]
      exact Set.mem_singleton _))
  · exact Or.inr (Set.mem_iUnion_of_mem sign (Set.mem_iUnion_of_mem j
      (Set.mem_iUnion_of_mem l (Set.mem_biUnion ⟨hmem, ha⟩ (by
        rw [dite_eq_left hα]
        exact Set.mem_singleton _)))))

end Hilbert16.Blueprint
