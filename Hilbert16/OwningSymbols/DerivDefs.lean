import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Independent derivatives of tails: raws and requests

Differentiating a transition `f_α = Σ_a W_j^a f_{α,a} + r` in an independent slot gives
`D f_α = Σ_a W_j^a (D f_{α,a} + a f_{α,a} D log W_j) + D r`. With the owning symbols
`D log W_q = Σ_μ W^μ s_{q,μ}` the derivative of a tail beginning at band `p` is the tail
whose raw at a label `α` of level `d` is
`D f_α + Σ_{p ≤ q < d} Σ_{λ + μ = α} λ_q f_λ s_{q,μ}`,
the inner sum over the finite raw product fiber. Only labels under the tail's prefix and
symbol labels with zero coordinates before their band contribute.
A request to the derivative asks the tail for the slot-extended words and for the
transitions at the fiber prefixes, one budget deeper and lowered by the other factor's
lowest child, and for the children of the derivative tree at the output transitions on
their parents' fringes; it asks each symbol for the matching fiber labels and transitions.
Source: 04-calculus.tex:245–313,356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Classical in
/-- The raws of an atlas under the prefix `π` of band `p`, zero elsewhere. -/
def prefixFamily (V : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) :
    RawCoefficientFamily Tag m n k b :=
  ⟨V.tree, fun sign α =>
    if UnderPrefix p π α then V.raw sign α else liftedConstant Tag (n + k) 0⟩

open Classical in
/-- The exponent weight at band `q`: the coordinate `λ_q` times the raw at the labels
beyond band `q` under the prefix, zero elsewhere. -/
def weightFamily (V : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) (q : Fin m) :
    RawCoefficientFamily Tag m n k b :=
  ⟨V.tree, fun sign α =>
    if h : q.val < α.1.val ∧ UnderPrefix p π α then
      liftedMul (liftedConstant Tag (n + k) ((α.2 ⟨q.val, h.1⟩ : ℝ) : ℂ)) (V.raw sign α)
    else liftedConstant Tag (n + k) 0⟩

/-- The bands from `p` on. -/
def bandsFrom (p : Fin m) : Finset (Fin m) := Finset.univ.filter fun q => p ≤ q

/-- The mixed part of a derivative raw: the finite sum over the bands `p ≤ q` below the
level of the
weighted raw products with the symbol atlases `S q`. -/
def mixedRaw (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m)
    (π : Space p.val) (sign : Bool) (α : PacketLabel m) : LiftedFunction Tag (n + k) :=
  ((bandsFrom p).toList.filter fun q => q.val < α.1.val).foldr
    (fun q acc => liftedAdd
      (liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2) acc)
    (liftedConstant Tag (n + k) 0)

open Classical in
/-- The slot derivative of the raw of a label whose prefix is a branch of the tail tree, and zero
at a label whose prefix is not (the formal derivative is formed from supported
terms; an absent branch is a zero packet). Source: 03-separation.tex:73–76; 04-calculus.tex:387–402. -/
def derivSlotTerm (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k)) (sign : Bool)
    (α : PacketLabel m) : LiftedFunction Tag (n + k) :=
  if Hilbert16.PacketCalculus.reachableRawPrefix V.tree sign (Nat.lt_succ_iff.mp α.1.isLt) α.2 then
    liftedIndependentJet (V.raw sign α) [slot]
  else liftedConstant Tag (n + k) 0

/-- The derivative raw: the slot derivative of the raw (on reachable prefixes, `derivSlotTerm`) plus,
beyond the owning band, the mixed part. -/
def derivRaw (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m)
    (π : Space p.val) (slot : ComplexDerivativeSlot (n + k)) (sign : Bool)
    (α : PacketLabel m) : LiftedFunction Tag (n + k) :=
  if α.1.val ≤ p.val then derivSlotTerm V slot sign α
  else liftedAdd (derivSlotTerm V slot sign α) (mixedRaw V S p π sign α)

/-- The children of the derivative tree: those of the tail and of the raw product trees. -/
def derivChildren (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) :
    Bool → (j : Fin m) → Space j.val → Set ℝ :=
  fun sign j α => V.tree.children sign j α ∪
    ⋃ q ∈ bandsFrom p, (rawProductTree V.tree (S q).tree).children sign j α

open Classical in
/-- The words of a request together with their slot extensions (closed under subwords
when the words are). -/
def slotWords (slot : ComplexDerivativeSlot (n + k))
    (D : Finset (List (ComplexDerivativeSlot (n + k)))) :
    Finset (List (ComplexDerivativeSlot (n + k))) :=
  D ∪ D.image fun w => w ++ [slot]

/-- A budget one deeper than `M`, lowered by a lowest child `lo`. -/
def lowBudget (M lo : ℝ) : ℝ := max 0 M - min 0 lo + 1

/-- The mixed fiber at band `q` of a derivative label. -/
abbrev mixedFiber (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m)
    (π : Space p.val) (q : Fin m) (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val) :
    Finset (Space d.val × Space d.val) :=
  rawProductFiberFinset (weightFamily V p π q) (prefixFamily (S q) q 0) sign d μ

open Classical in
/-- The tail transitions needed for one output transition: at the output prefix (paying
the band-`j` symbol), and at the tail side of every mixed fiber pair of the bands up to the
output band whose tail label lies under the prefix, also when its symbol factor vanishes there
(the raw product representative still needs the tail factor's children on the fringe; the
children's mixed parts include the output band itself). -/
def derivTailTransitions (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (t : TransitionRequest m) : List (TransitionRequest m) :=
  ⟨t.sign, t.band, t.prefixValues,
      lowBudget t.budget (childLowerBound (S t.band).tree t.sign t.band 0)⟩ ::
    ((bandsFrom p).toList.filter fun q => q ≤ t.band).flatMap fun q =>
      ((mixedFiber V S p π q t.sign t.band.castSucc t.prefixValues).toList.filter fun pr =>
          UnderPrefix p π ⟨t.band.castSucc, pr.1⟩).map
        fun pr => ⟨t.sign, t.band, pr.1,
          lowBudget t.budget (childLowerBound (S q).tree t.sign t.band pr.2)⟩

open Classical in
/-- The transitions of the symbol at band `q` needed for one output transition: its root
transition when `q` is the output band, and, when `q` is earlier, the symbol side of every
mixed fiber pair whose symbol label lies under the zero prefix of band `q`, also when its
tail factor vanishes there. -/
def derivSymbolTransitions (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (q : Fin m) (t : TransitionRequest m) :
    List (TransitionRequest m) :=
  (if q = t.band then
      [⟨t.sign, t.band, 0, lowBudget t.budget (childLowerBound V.tree t.sign t.band t.prefixValues)⟩]
    else []) ++
  (if q < t.band then
      ((mixedFiber V S p π q t.sign t.band.castSucc t.prefixValues).toList.filter fun pr =>
          UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩).map
        fun pr => ⟨t.sign, t.band, pr.2,
          lowBudget t.budget (childLowerBound V.tree t.sign t.band pr.1)⟩
    else [])

/-- The signed parent of a source transition. Its children are read through
the explicit owned fringe uses. -/
def derivTransitionParentLabels (t : TransitionRequest m) : List (Bool × PacketLabel m) :=
  [(t.sign, ⟨t.band.castSucc, t.prefixValues⟩)]

open Classical in
/-- The transition parent and the nonterminal children of its source
truncation. Terminal children are requested by their own fringe uses.
Source: 04-calculus.tex:291–313,356–402. -/
def transitionLabels (W : PacketAtlas Tag F n b) (t : TransitionRequest m) :
    List (Bool × PacketLabel m) :=
  (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) ::
    if t.band.val + 1 < m then
      (sourcePrefixTruncation W.tree t.sign t.band t.prefixValues t.budget).terms.toList.map
        fun a => (t.sign, (⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩ : PacketLabel m))
    else []

/-- A generated transition label names its parent or a child with a
nonterminal band. -/
theorem mem_transitionLabels (W : PacketAtlas Tag F n b) (t : TransitionRequest m)
    (x : Bool × PacketLabel m) :
    x ∈ transitionLabels W t ↔
      x = (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∨ ∃ a ∈
        (sourcePrefixTruncation W.tree t.sign t.band t.prefixValues t.budget).terms,
        t.band.val + 1 < m ∧ x = (t.sign, ⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩) := by
  classical
  rw [transitionLabels, List.mem_cons]
  split_ifs with below
  · simp only [List.mem_map, Finset.mem_toList, below, true_and, eq_comm]
  · simp [below]

/-- Fringe uses of the children of the source truncation of a transition. -/
def transitionChildUses (W : PacketAtlas Tag F n b) (t : TransitionRequest m) :
    List (PacketDomainUse m) :=
  (sourcePrefixTruncation W.tree t.sign t.band t.prefixValues t.budget).terms.toList.map
    fun a => ⟨t.sign, ⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩, none, t.band, .fringe⟩

open Classical in
/-- The children of the source truncation of the derivative tree at an output transition:
those of the tail tree and of the raw product trees of the bands from `p` on, below the
output cutoff (the derivative tree's children are their union, `derivChildren`). -/
def derivSourceChildren (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (t : TransitionRequest m) : Finset ℝ :=
  (sourcePrefixTruncation V.tree t.sign t.band t.prefixValues t.budget).terms ∪
    (bandsFrom p).biUnion fun q =>
      (sourcePrefixTruncation (rawProductTree V.tree (S q).tree) t.sign t.band t.prefixValues
        t.budget).terms

/-- Fringe uses of the derivative tree's children at the output transitions: the tail
raw at such a child has to be represented on the parent's fringe, also where the child is
only a raw product child. -/
def derivChildUses (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  R.transitions.flatMap fun t =>
    (derivSourceChildren V S p t).toList.map fun a =>
      ⟨t.sign, ⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩, none, t.band, .fringe⟩

open Classical in
/-- The nonterminal children at a derivative transition. Its terminal
children are read on the fringe from `derivChildUses`. -/
def derivTransitionChildLabels (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (t : TransitionRequest m) : List (Bool × PacketLabel m) :=
  if t.band.val + 1 < m then
    (derivSourceChildren V S p t).toList.map fun a =>
      (t.sign, (⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩ : PacketLabel m))
  else []

open Classical in
/-- The nonterminal derivative labels requested at output transitions. -/
def derivChildLabels (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  (R.transitions.flatMap (derivTransitionChildLabels V S p)).toFinset

open Classical in
/-- The tail labels of the mixed fibers of an output label: every fiber pair whose tail
label lies under the prefix, also when its symbol factor vanishes there, so that each
factor of the raw product has a representative on the output domain. -/
def derivTailFiberLabels (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (x : Bool × PacketLabel m) : List (Bool × PacketLabel m) :=
  ((bandsFrom p).toList.filter fun q => q.val < x.2.1.val).flatMap fun q =>
    ((mixedFiber V S p π q x.1 x.2.1 x.2.2).toList.filter fun pr =>
        UnderPrefix p π ⟨x.2.1, pr.1⟩).map
      fun pr => (x.1, (⟨x.2.1, pr.1⟩ : PacketLabel m))

open Classical in
/-- The labels of the symbol at band `q` in the mixed fibers of an output label: every
fiber pair whose symbol label lies under the zero prefix of band `q`, also when its tail
factor vanishes there. -/
def derivSymbolFiberLabels (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (q : Fin m) (x : Bool × PacketLabel m) :
    List (Bool × PacketLabel m) :=
  if q.val < x.2.1.val then
    ((mixedFiber V S p π q x.1 x.2.1 x.2.2).toList.filter fun pr =>
        UnderPrefix q 0 ⟨x.2.1, pr.2⟩).map
      fun pr => (x.1, (⟨x.2.1, pr.2⟩ : PacketLabel m))
  else []

open Classical in
/-- The tail request of a derivative request: the output labels and uses, their mixed
fiber labels and uses, slot-extended words, and the parents of the tail
transitions. The source truncations pay their children through fringe uses. -/
def derivTailRequest (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (slot : ComplexDerivativeSlot (n + k))
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    labels := R.labels ∪ (R.labels.toList.flatMap (derivTailFiberLabels V S p π)).toFinset ∪
      (R.transitions.flatMap fun t =>
        (derivTailTransitions V S p π t).flatMap derivTransitionParentLabels).toFinset
    domainUses := R.domainUses ++
      (R.domainUses.flatMap fun u =>
        match u.backgroundNode with
        | none => (derivTailFiberLabels V S p π (u.sign, u.label)).map fun x =>
            { u with label := x.2 }
        | some _ => []) ++
      (R.transitions.flatMap fun t =>
        (derivTailTransitions V S p π t).flatMap (transitionChildUses V)) ++
      derivChildUses V S p R
    derivatives := slotWords slot R.derivatives
    derivatives_sublist := by
      intro w hw v hv
      simp only [slotWords, Finset.mem_union, Finset.mem_image] at hw ⊢
      rcases hw with hw | ⟨u, hu, rfl⟩
      · exact Or.inl (R.derivatives_sublist w hw v hv)
      · rcases List.sublist_append_iff.mp hv with ⟨v₁, v₂, rfl, h₁, h₂⟩
        rcases List.sublist_singleton.mp h₂ with h | h
        · subst h
          rw [List.append_nil]
          exact Or.inl (R.derivatives_sublist u hu v₁ h₁)
        · subst h
          exact Or.inr ⟨v₁, R.derivatives_sublist u hu v₁ h₁, rfl⟩
    transitions := R.transitions.flatMap (derivTailTransitions V S p π) }

open Classical in
/-- The request to the symbol at band `q` of a derivative request. -/
def derivSymbolRequest (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (q : Fin m) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  { R with
    labels := (R.labels.toList.flatMap (derivSymbolFiberLabels V S p π q)).toFinset ∪
      (R.transitions.flatMap fun t =>
        (derivSymbolTransitions V S p π q t).flatMap derivTransitionParentLabels).toFinset
    domainUses :=
      (R.domainUses.flatMap fun u =>
        match u.backgroundNode with
        | none => (derivSymbolFiberLabels V S p π q (u.sign, u.label)).map fun x =>
            { u with label := x.2 }
        | some _ => []) ++
      (R.transitions.flatMap fun t =>
        (derivSymbolTransitions V S p π q t).flatMap (transitionChildUses (S q)))
    transitions := R.transitions.flatMap (derivSymbolTransitions V S p π q) }

/-- The symbol atlases of the bands from `p` on (the tail's own atlas elsewhere, unused). -/
def symAtlas {C : PacketCore Tag F n b} {p : Fin m} {slot : ComplexDerivativeSlot (n + k)}
    (V : PacketAtlas Tag F n b)
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) : Fin m → PacketAtlas Tag F n b :=
  fun q => if h : p ≤ q then (σ q h).atlas else V

end Hilbert16.OwningSymbols
