import Hilbert16.Blueprint.FlagCalculus.CoefficientAtomSupport
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.ImplicitFactory
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.ImplicitPolynomialRefinement
import Hilbert16.Blueprint.FlagCalculus.ImplicitSupportRefinement
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.ImplicitFiber
import Hilbert16.Retest.ImplicitReplay
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-! # Evaluation of owning coefficient polynomials with zero seed tensors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set

variable {q : ℕ} {S T : PositiveImplicitSeeds 1}

private theorem owningPolynomialReplay_absent (S : PositiveImplicitSeeds 1)
    (d : ℕ) {g : Retest.FlagExponent 1} (absent : g ∉ implicitPositiveClosure S) (i : Fin q) :
    owningPolynomialReplay S d g i = 0 := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [owningPolynomialReplay,owningPolynomialStep]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Set.Finite.mem_toFinset,positiveImplicitFiber_eq] at hp
    exact False.elim (absent (Retest.implicitCoefficientFiber_output_mem S.positive hp))

/-- The symbolic formula evaluated on the actual tensors is insensitive
to additional seed exponents whose complete tensor is zero. -/
theorem owningPolynomialReplay_eval₂_zeroSeeds {R : Type*} [CommRing R] (ρ : ℂ →+* R) (small : S.support ⊆ T.support)
    (value : OwningTaylorAtom q → R)
    (zero : ∀ a, owningExponent a ∉ insert 0 S.support →
      ∀ h color i, value (.tensor a h color i) = 0) :
    ∀ d g i, MvPolynomial.eval₂Hom ρ value (owningPolynomialReplay S d g i) =
      MvPolynomial.eval₂Hom ρ value (owningPolynomialReplay T d g i) := by
  classical
  intro d
  induction d with
  | zero => intro g i; rfl
  | succ d ih =>
    intro g i
    rw [owningPolynomialReplay,owningPolynomialReplay,owningPolynomialStep,owningPolynomialStep]
    simp only [map_sum,map_neg,map_mul,map_prod,MvPolynomial.eval₂Hom_X']
    have sub : (finite_positiveImplicitFiber (implicitSeedGeometry S) g).toFinset ⊆
        (finite_positiveImplicitFiber (implicitSeedGeometry T) g).toFinset := by
      intro p hp
      rw [Set.Finite.mem_toFinset] at hp ⊢
      exact positiveImplicitFiber_mono_below (S := S) (S' := T) (bound := g) (fun a _ h => small h) le_rfl hp
    -- Move all of the recursive evaluations to the same old formula.
    simp_rw [← ih]
    apply Finset.sum_subset sub
    intro p hp missing
    rw [Set.Finite.mem_toFinset] at hp missing
    have absent : p.1 ∉ insert 0 S.support ∨ ∃ a ∈ p.2, a ∉ implicitPositiveClosure S := by
      by_contra! h
      apply missing
      exact ⟨⟨h.1,h.2,hp.1.2.2⟩,hp.2⟩
    rw [neg_eq_zero]
    apply Finset.sum_eq_zero
    intro j _
    suffices inner : (∑ color : Fin p.2.length → Fin q,
        value (.tensor (ofLex p.1).1 p.2.length color j) *
          ∏ t, MvPolynomial.eval₂Hom ρ value (owningPolynomialReplay S d (p.2.get t) (color t))) = 0 by
      rw [inner,mul_zero]
    apply Finset.sum_eq_zero
    intro color _
    rcases absent with hr | ⟨a,ha,hout⟩
    · have hnot : owningExponent (ofLex p.1).1 ∉ insert 0 S.support := by
        rwa [owningExponent_head]
      rw [zero _ hnot,zero_mul]
    · obtain ⟨t,ht⟩ := List.mem_iff_get.mp ha
      have hnot : p.2.get t ∉ implicitPositiveClosure S := ht.symm ▸ hout
      have z := owningPolynomialReplay_absent S d hnot (color t)
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (by rw [z,map_zero]),mul_zero]

/-- Support-dependent replay depths can differ. The canonical finite
coefficient polynomials nevertheless have the same evaluated value. -/
theorem owningCoefficientPolynomial_eval₂_zeroSeeds {R : Type*} [CommRing R] (ρ : ℂ →+* R) (small : S.support ⊆ T.support)
    (value : OwningTaylorAtom q → R)
    (zero : ∀ a, owningExponent a ∉ insert 0 S.support →
      ∀ h color i, value (.tensor a h color i) = 0)
    (g : Retest.FlagExponent 1) (i : Fin q) :
    MvPolynomial.eval₂Hom ρ value (owningCoefficientPolynomial S g i) =
      MvPolynomial.eval₂Hom ρ value (owningCoefficientPolynomial T g i) := by
  let d := max (Retest.implicitReplayDepth S.prefixLeftFinite S.positive g)
    (Retest.implicitReplayDepth T.prefixLeftFinite T.positive g)
  have old := owningCoefficientPolynomial_replay S g d (le_max_left _ _) i
  have new := owningCoefficientPolynomial_replay T g d (le_max_right _ _) i
  rw [← old,← new]
  exact owningPolynomialReplay_eval₂_zeroSeeds ρ small value zero d g i

/-- Two sets of raw supports may contain different zero-weight children.
The original per-band coefficient formula is unchanged by that difference. -/
theorem owningCoefficientPolynomial_eval₂_compare {R : Type*} [CommRing R] (ρ : ℂ →+* R) (v w : OwningTaylorAtom q → R)
    (inverse : ∀ i j, v (.inverse i j) = w (.inverse i j))
    (same : ∀ a, owningExponent a ∈ insert 0 S.support → owningExponent a ∈ insert 0 T.support →
      ∀ h color i, v (.tensor a h color i) = w (.tensor a h color i))
    (leftZero : ∀ a, owningExponent a ∈ insert 0 S.support → owningExponent a ∉ insert 0 T.support →
      ∀ h color i, v (.tensor a h color i) = 0)
    (rightZero : ∀ a, owningExponent a ∉ insert 0 S.support → owningExponent a ∈ insert 0 T.support →
      ∀ h color i, w (.tensor a h color i) = 0)
    (g : Retest.FlagExponent 1) (i : Fin q) :
    MvPolynomial.eval₂Hom ρ v (owningCoefficientPolynomial S g i) =
      MvPolynomial.eval₂Hom ρ w (owningCoefficientPolynomial T g i) := by
  classical
  let U : PositiveImplicitSeeds 1 :=
    ⟨S.support ∪ T.support,S.prefixLeftFinite.union T.prefixLeftFinite,
      fun a ha => ha.elim (S.positive a) (T.positive a)⟩
  let value : OwningTaylorAtom q → R
    | .inverse r c => v (.inverse r c)
    | .tensor a h color r => if owningExponent a ∈ insert 0 S.support then v (.tensor a h color r) else 0
  have zeroS (a : ℝ) (ha : owningExponent a ∉ insert 0 S.support) (h : ℕ)
      (color : Fin h → Fin q) (row : Fin q) : value (.tensor a h color row) = 0 := by
    simp only [value,if_neg ha]
  have zeroT (a : ℝ) (ha : owningExponent a ∉ insert 0 T.support) (h : ℕ)
      (color : Fin h → Fin q) (row : Fin q) : value (.tensor a h color row) = 0 := by
    by_cases hs : owningExponent a ∈ insert 0 S.support
    · simp only [value,if_pos hs,leftZero a hs ha]
    · exact zeroS a hs h color row
  have readS (atom : OwningTaylorAtom q) (h : atom ∈ (owningCoefficientPolynomial S g i).vars) : v atom = value atom := by
    have allowed := owningCoefficientPolynomial_allowed S g i atom h
    cases atom with
    | inverse r c => rfl
    | tensor a h color r => simp only [value,if_pos allowed.1]
  have readT (atom : OwningTaylorAtom q) (h : atom ∈ (owningCoefficientPolynomial T g i).vars) : value atom = w atom := by
    have allowed := owningCoefficientPolynomial_allowed T g i atom h
    cases atom with
    | inverse r c => exact inverse r c
    | tensor a d color r =>
      by_cases hs : owningExponent a ∈ insert 0 S.support
      · simp only [value,if_pos hs,same a hs allowed.1]
      · rw [zeroS a hs,rightZero a hs allowed.1]
  calc
    _ = MvPolynomial.eval₂Hom ρ value (owningCoefficientPolynomial S g i) := by
      exact MvPolynomial.eval₂Hom_congr' rfl (fun a h _ => readS a h) rfl
    _ = MvPolynomial.eval₂Hom ρ value (owningCoefficientPolynomial U g i) :=
      owningCoefficientPolynomial_eval₂_zeroSeeds ρ Set.subset_union_left value zeroS g i
    _ = MvPolynomial.eval₂Hom ρ value (owningCoefficientPolynomial T g i) :=
      (owningCoefficientPolynomial_eval₂_zeroSeeds ρ Set.subset_union_right value zeroT g i).symm
    _ = _ := by
      exact MvPolynomial.eval₂Hom_congr' rfl (fun a h _ => readT a h) rfl

/-- Evaluation in the actual scalar coefficient ring is a special case. -/
theorem owningPolynomialReplay_eval_zeroSeeds (small : S.support ⊆ T.support)
    (value : OwningTaylorAtom q → ℂ)
    (zero : ∀ a, owningExponent a ∉ insert 0 S.support →
      ∀ h color i, value (.tensor a h color i) = 0) :
    ∀ d g i, MvPolynomial.eval value (owningPolynomialReplay S d g i) =
      MvPolynomial.eval value (owningPolynomialReplay T d g i) :=
  owningPolynomialReplay_eval₂_zeroSeeds (RingHom.id ℂ) small value zero

/-- The selected finite polynomial also preserves scalar evaluation. -/
theorem owningCoefficientPolynomial_eval_zeroSeeds (small : S.support ⊆ T.support)
    (value : OwningTaylorAtom q → ℂ)
    (zero : ∀ a, owningExponent a ∉ insert 0 S.support →
      ∀ h color i, value (.tensor a h color i) = 0)
    (g : Retest.FlagExponent 1) (i : Fin q) :
    MvPolynomial.eval value (owningCoefficientPolynomial S g i) =
      MvPolynomial.eval value (owningCoefficientPolynomial T g i) :=
  owningCoefficientPolynomial_eval₂_zeroSeeds (RingHom.id ℂ) small value zero g i

/-- Scalar values of unequal syntactic supports compare by the same
finite coefficient recursion. -/
theorem owningCoefficientPolynomial_eval_compare (v w : OwningTaylorAtom q → ℂ)
    (inverse : ∀ i j, v (.inverse i j) = w (.inverse i j))
    (same : ∀ a, owningExponent a ∈ insert 0 S.support → owningExponent a ∈ insert 0 T.support →
      ∀ h color i, v (.tensor a h color i) = w (.tensor a h color i))
    (leftZero : ∀ a, owningExponent a ∈ insert 0 S.support → owningExponent a ∉ insert 0 T.support →
      ∀ h color i, v (.tensor a h color i) = 0)
    (rightZero : ∀ a, owningExponent a ∉ insert 0 S.support → owningExponent a ∈ insert 0 T.support →
      ∀ h color i, w (.tensor a h color i) = 0)
    (g : Retest.FlagExponent 1) (i : Fin q) :
    MvPolynomial.eval v (owningCoefficientPolynomial S g i) =
      MvPolynomial.eval w (owningCoefficientPolynomial T g i) :=
  owningCoefficientPolynomial_eval₂_compare (RingHom.id ℂ) v w inverse same leftZero rightZero g i

#print axioms owningPolynomialReplay_eval₂_zeroSeeds
#print axioms owningCoefficientPolynomial_eval₂_compare
#print axioms owningCoefficientPolynomial_eval_compare

end Hilbert16.Blueprint
