import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.FramePolynomial.Atom
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductTree
/-! # Members of a list with trees pruned at their zero prefixes

The constant and the coordinates have the zero branch at every zero prefix, so their trees are pruned. A product is
always pruned at its zero prefixes: a child at the zero prefix of a band comes from a reachable pair of prefixes of the
factors with sum zero, and the earlier entries of that pair give the child zero of the product at every earlier zero
prefix (`rawProductTree_zeroPrefixPruned`). A sum of pruned trees is pruned (the children of a sum are those of both
terms), so a polynomial in pruned packets is pruned (`framePolyAtom_zeroPrefixPruned`). A monomial in the scales is
pruned: below a zero prefix without the child zero its band expansion has no terms, so no later zero prefix has a child
(`monomialAtom_zeroPrefixPruned`). Source: `04-calculus.tex:245–313,337–354,494–499,571–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FramePolynomial Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A product tree has the child zero at the zero prefix of every band before a band whose zero prefix has a child. -/
theorem rawProductTree_zero_reachable (T U : PacketTree m n b) (sign : Bool) (j : Fin m) {a : ℝ}
    (ha : a ∈ (rawProductTree T U).children sign j 0) :
    reachableRawPrefix (rawProductTree T U) sign j.isLt.le (0 : Space j.val) := by
  obtain ⟨p, ⟨hp1, hp2, hsum⟩, -⟩ := Set.mem_iUnion₂.mp ha
  intro i
  have hi : i.val < m := lt_of_lt_of_le i.isLt j.isLt.le
  -- the pair of prefixes of length `i` of the reachable pair
  let q : Space i.val × Space i.val :=
    (fun l => p.1 ⟨l.val, lt_trans l.isLt i.isLt⟩, fun l => p.2 ⟨l.val, lt_trans l.isLt i.isLt⟩)
  have hq : q ∈ rawPrefixProductFiber T U sign (Nat.le_of_lt hi) (0 : Space i.val) := by
    refine ⟨fun l => hp1 ⟨l.val, lt_trans l.isLt i.isLt⟩, fun l => hp2 ⟨l.val, lt_trans l.isLt i.isLt⟩, ?_⟩
    funext l
    exact congrFun hsum ⟨l.val, lt_trans l.isLt i.isLt⟩
  refine Set.mem_iUnion₂.mpr ⟨q, hq, p.1 i, hp1 i, p.2 i, hp2 i, ?_⟩
  exact congrFun hsum i

/-- A product tree is pruned at its zero prefixes. -/
theorem rawProductTree_zeroPrefixPruned (T U : PacketTree m n b) (sign : Bool) (j : Fin m) (a : ℝ)
    (ha : a ∈ (rawProductTree T U).children sign j 0) :
    reachableRawPrefix (rawProductTree T U) sign j.isLt.le (0 : Space j.val) :=
  rawProductTree_zero_reachable T U sign j ha

/-- A polynomial in packets pruned at their zero prefixes is pruned at its zero prefixes. -/
theorem framePolyAtom_zeroPrefixPruned (X : PacketTuple C s) (inputs : ∀ i, ZeroPrefixPruned (X.core i))
    (p : PacketPolynomial s) : ZeroPrefixPruned (framePolyAtom X p).core := by
  change ∀ sign (j : Fin m) (a : ℝ), a ∈ (polyRawFamily X p).tree.children sign j 0 →
    reachableRawPrefix (polyRawFamily X p).tree sign j.isLt.le (0 : Space j.val)
  induction p with
  | constant z => exact fun _ _ _ _ _ => Set.mem_singleton 0
  | input i => exact inputs i
  | add f g hf hg =>
    intro sign j a ha
    rcases ha with ha | ha
    · exact fun i => Or.inl (hf sign j a ha i)
    · exact fun i => Or.inr (hg sign j a ha i)
  | mul f g _ _ => exact fun sign j a ha => rawProductTree_zero_reachable _ _ sign j ha

/-- Below a zero prefix whose band expansion has no terms, no later zero prefix has terms. -/
theorem labelTerms_zero_nil (X : PacketCore Tag F n b) (γ : Space m) (sign : Bool) {i : ℕ} (hi : i ≤ m)
    (empty : labelTerms X γ sign i hi 0 = []) :
    ∀ (d : ℕ) (hd : d ≤ m), i ≤ d → labelTerms X γ sign d hd 0 = [] := by
  intro d
  induction d with
  | zero =>
    intro hd le
    obtain rfl : i = 0 := Nat.le_zero.mp le
    exact empty
  | succ d ih =>
    intro hd le
    rcases Nat.lt_or_ge d i with lt | ge
    · obtain rfl : i = d + 1 := by omega
      exact empty
    · rw [labelTerms]
      have init : (Fin.init (0 : Space (d + 1)) : Space d) = 0 := rfl
      rw [init, ih (Nat.le_of_succ_le hd) ge]
      rfl

/-- A monomial in the scales of a member is pruned at its zero prefixes. -/
theorem monomialAtom_zeroPrefixPruned (X : FrameAtom C) (γ : Space m) :
    ZeroPrefixPruned (monomialAtom X γ).core := by
  intro sign j a ha i
  change (0 : ℝ) ∈ taylorChildren X.core γ sign ⟨i.val, lt_of_lt_of_le i.isLt j.isLt.le⟩ 0
  change a ∈ taylorChildren X.core γ sign j 0 at ha
  by_contra missing
  have none : childTermsAt X.core γ sign ⟨i.val, lt_of_lt_of_le i.isLt j.isLt.le⟩ 0 0 = [] :=
    not_not.mp missing
  have next : labelTerms X.core γ sign (i.val + 1) (Nat.succ_le_of_lt (lt_of_lt_of_le i.isLt j.isLt.le)) 0 = [] := by
    rw [labelTerms]
    exact none
  have below : prefixTerms X.core γ sign j 0 = [] :=
    labelTerms_zero_nil X.core γ sign _ next j.val j.isLt.le (Nat.succ_le_of_lt i.isLt)
  apply ha
  change BandExpansion.childTerms F _ _ _ a (prefixTerms X.core γ sign j 0) = []
  rw [below]
  rfl

#print axioms rawProductTree_zeroPrefixPruned
#print axioms framePolyAtom_zeroPrefixPruned
#print axioms labelTerms_zero_nil
#print axioms monomialAtom_zeroPrefixPruned

end Hilbert16.CleanRoom.JointGrowth
