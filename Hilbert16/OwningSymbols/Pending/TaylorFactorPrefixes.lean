import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepExpansionSupport
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Earlier prefixes of factors in a Taylor expansion

Source: 04-calculus.tex:280–304,315–354.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint BandExpansion

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem restrict_refl {r : ℕ} (x : Space r) : x ∘ Fin.castLE (le_refl r) = x := by
  funext y
  exact congrArg x (Fin.ext rfl)

private theorem restrict_snoc {r d : ℕ} (h : r ≤ d) (x : Space d) (a : ℝ) :
    Fin.snoc x a ∘ Fin.castLE (h.trans (Nat.le_succ d)) = x ∘ Fin.castLE h := by
  funext y
  change (Fin.snoc x a : Space (d + 1)) (Fin.castLE (h.trans (Nat.le_succ d)) y) = x (Fin.castLE h y)
  have index : Fin.castLE (h.trans (Nat.le_succ d)) y = (Fin.castLE h y).castSucc := Fin.ext rfl
  rw [index, Fin.snoc_castSucc]

private theorem restrict_init {r d : ℕ} (h : r ≤ d) (x : Space (d + 1)) :
    Fin.init x ∘ Fin.castLE h = x ∘ Fin.castLE (h.trans (Nat.le_succ d)) := by
  funext y
  exact congrArg x (Fin.ext rfl)

/-- Restricting a Taylor factor either gives a zero background prefix or
an actual factor of the restricted output. The finite children used in
each expansion already come from those two sources. -/
theorem labelTerms_factor_restrict (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool)
    (r : ℕ) : ∀ (d : ℕ) (hd : d ≤ m) (x : Space d) (h : r ≤ d) (f : Fin m × Space d),
      f ∈ termFactors (labelTerms C γ sign d hd x) →
        f.2 ∘ Fin.castLE h = 0 ∨
          (f.1, f.2 ∘ Fin.castLE h) ∈ termFactors (labelTerms C γ sign r (h.trans hd) (x ∘ Fin.castLE h)) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd x within f mem
    rcases Nat.eq_or_lt_of_le within with equal | deeper
    · subst d
      exact Or.inr (by simpa only [restrict_refl] using mem)
    · cases d with
      | zero => exact (Nat.not_lt_zero _ deeper).elim
      | succ e =>
        have before : r ≤ e := Nat.le_of_lt_succ deeper
        rw [labelTerms_succ] at mem
        obtain ⟨term, inTerms, inFactor⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp mem)
        obtain ⟨parent, inParents, inChild⟩ := List.mem_flatMap.mp inTerms
        obtain ⟨coefficient, selected, rfl⟩ := List.mem_map.mp inChild
        have source : f ∈ deepChildFactorSet
            (coreChildren C sign e hd (childCutoff (x (Fin.last e)) + coreKidShift C sign e hd parent))
            (labelTerms C γ sign e (Nat.le_of_succ_le hd) (Fin.init x)) :=
          BandExpansion.expandTerm_factorsWithin F _ _ hd _ parent inParents coefficient
            (List.mem_filter.mp selected).1 f inFactor
        rcases Finset.mem_union.mp source with zero | previous
        · obtain ⟨l, _, child⟩ := Finset.mem_biUnion.mp zero
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp child
          exact Or.inl (restrict_snoc before (0 : Space e) a)
        · obtain ⟨parentFactor, inFactors, child⟩ := Finset.mem_biUnion.mp previous
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp child
          simpa only [restrict_snoc before, restrict_init before] using
            ih e (Nat.lt_succ_self e) (Nat.le_of_succ_le hd) (Fin.init x) before parentFactor inFactors

/-- On the exponent path there are no Taylor factors. Every later factor
therefore has zero prefix at a depth where the output still agrees with it. -/
theorem labelTerms_factor_zero_on_path (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool)
    {r d : ℕ} (hd : d ≤ m) (x : Space d) (before : r ≤ d)
    (onPath : x ∘ Fin.castLE before = prefixOf γ r (before.trans hd))
    {f : Fin m × Space d} (mem : f ∈ termFactors (labelTerms C γ sign d hd x)) :
    f.2 ∘ Fin.castLE before = 0 := by
  rcases labelTerms_factor_restrict C γ sign r d hd x before f mem with zero | factor
  · exact zero
  · rw [onPath, labelTerms_onPath] at factor
    simp [termFactors, mainTerm] at factor

private theorem termFactors_displayedTerms_eq (C : PacketCore Tag F n b) (γ : Space m)
    (sign : Bool) (j : Fin m) (x : Space j.val) :
    termFactors (displayedTerms C γ sign j x) = termFactors (labelTerms C γ sign j.val j.isLt.le x) := by
  classical
  unfold displayedTerms
  split_ifs with root agrees
  · have path : x = prefixOf γ j.val j.isLt.le := by
      funext a
      exact (Nat.not_lt_zero _ (a.isLt.trans_le root.le)).elim
    rw [path, labelTerms_onPath]
    simp [termFactors, TaylorTerm.monomial, mainTerm]
  · have path : x = prefixOf γ j.val j.isLt.le := funext agrees
    rw [path, labelTerms_onPath]
    simp [termFactors, TaylorTerm.monomial, mainTerm]
  · rfl

/-- Restrict a displayed factor to an earlier band. Each nonzero restriction
is listed by the earlier output's actual finite Taylor expansion. -/
theorem displayedTerms_factor_restrict (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool)
    {i j : Fin m} (x : Space j.val) (before : i.val ≤ j.val)
    {f : Fin m × Space j.val} (mem : f ∈ termFactors (displayedTerms C γ sign j x)) :
    f.2 ∘ Fin.castLE before = 0 ∨
      (f.1, f.2 ∘ Fin.castLE before) ∈ termFactors (displayedTerms C γ sign i (x ∘ Fin.castLE before)) := by
  rw [termFactors_displayedTerms_eq] at mem ⊢
  exact labelTerms_factor_restrict C γ sign i.val j.val j.isLt.le x before f mem

#print axioms labelTerms_factor_restrict
#print axioms labelTerms_factor_zero_on_path
#print axioms displayedTerms_factor_restrict

end Hilbert16.ExponentialMonomial
