import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.ImplicitFactory
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.ImplicitPolynomialRefinement
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.ImplicitCorrection
import Hilbert16.Retest.ImplicitFiber
import Hilbert16.Retest.ImplicitReplay
import Hilbert16.Retest.PrefixSupport
/-! # Expansions in one extracted symbol

In a commutative ring with a decreasing filtration by real orders, let `symbol a` have order `a`. A finite sum of
products of symbols and coefficients of order zero is regrouped by the total exponent, up to any order. When a small
correction solves a regular equation up to every order, it agrees up to every order with the finite sums of its formal
coefficients, which are the polynomials of the implicit recursion. An element which is a finite Taylor sum in the
correction, up to every order, has the coefficients of the finite Taylor collisions.
Source: `04-calculus.tex:245–277,1018–1062,1086–1093`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint

/-- A commutative ring with a decreasing filtration by real orders and an extracted symbol.
Source: `04-calculus.tex:245–268,291–306`. -/
structure ScaleRing (A : Type*) [CommRing A] where
  order : ℝ → AddSubgroup A
  anti : ∀ {M M' : ℝ}, M' ≤ M → order M ≤ order M'
  mul_mem : ∀ {M M' : ℝ} {a b : A}, a ∈ order M → b ∈ order M' → a * b ∈ order (M + M')
  scalar : ℂ →+* A
  scalar_mem : ∀ c, scalar c ∈ order 0
  symbol : ℝ → A
  symbol_mem : ∀ a, symbol a ∈ order a
  symbol_zero : symbol 0 = 1
  symbol_add : ∀ a b, symbol (a + b) = symbol a * symbol b

namespace ScaleRing

variable {A : Type*} [CommRing A] (Q : ScaleRing A)

theorem one_mem : (1 : A) ∈ Q.order 0 := by
  have := Q.symbol_mem 0
  rwa [Q.symbol_zero] at this

theorem mul_zero_mem {M : ℝ} {a b : A} (ha : a ∈ Q.order M) (hb : b ∈ Q.order 0) : a * b ∈ Q.order M := by
  have := Q.mul_mem ha hb
  rwa [add_zero] at this

theorem zero_mul_mem {M : ℝ} {a b : A} (ha : a ∈ Q.order 0) (hb : b ∈ Q.order M) : a * b ∈ Q.order M := by
  have := Q.mul_mem ha hb
  rwa [zero_add] at this

theorem prod_mem {ι : Type*} (S : Finset ι) {f : ι → A} {c : ℝ} (h : ∀ t ∈ S, f t ∈ Q.order c) :
    ∏ t ∈ S, f t ∈ Q.order (S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Q.one_mem
  | insert t S ht ih =>
    rw [Finset.prod_insert ht, Finset.card_insert_of_notMem ht]
    have := Q.mul_mem (h t (Finset.mem_insert_self t S)) (ih fun s hs => h s (Finset.mem_insert_of_mem hs))
    convert this using 1
    push_cast
    ring_nf

/-- Two families of factors of order `c` which agree up to order `B` have products which agree up to order
`B + (h - 1) c`. Source: `04-calculus.tex:1038–1048`. -/
theorem prod_sub_mem {h : ℕ} {f g : Fin h → A} {c B : ℝ} (hf : ∀ t, f t ∈ Q.order c) (hg : ∀ t, g t ∈ Q.order c)
    (hfg : ∀ t, f t - g t ∈ Q.order B) : ∏ t, f t - ∏ t, g t ∈ Q.order (B + ((h : ℝ) - 1) * c) := by
  induction h with
  | zero => simp [(Q.order _).zero_mem]
  | succ h ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have split : f 0 * ∏ t : Fin h, f t.succ - g 0 * ∏ t : Fin h, g t.succ =
        (f 0 - g 0) * ∏ t : Fin h, f t.succ + g 0 * (∏ t : Fin h, f t.succ - ∏ t : Fin h, g t.succ) := by ring
    rw [split]
    refine (Q.order _).add_mem ?_ ?_
    · have p := Q.prod_mem Finset.univ (f := fun t : Fin h => f t.succ) (c := c) fun t _ => hf t.succ
      rw [Finset.card_univ, Fintype.card_fin] at p
      have := Q.mul_mem (hfg 0) p
      convert this using 2
      push_cast
      ring
    · have := Q.mul_mem (hg 0) (ih (fun t => hf t.succ) (fun t => hg t.succ) fun t => hfg t.succ)
      convert this using 2
      push_cast
      ring

/-! ### Regrouping -/

/-- The first entry of a one-scale exponent. -/
abbrev head (g : Retest.FlagExponent 1) : ℝ := (ofLex g).1

theorem head_add (g h : Retest.FlagExponent 1) : head (g + h) = head g + head h := rfl

theorem owningExponent_head' (g : Retest.FlagExponent 1) : owningExponent (head g) = g := owningExponent_head g

theorem owningExponent_add (a b : ℝ) : owningExponent (a + b) = owningExponent a + owningExponent b := rfl

theorem owningExponent_sum (l : List (Retest.FlagExponent 1)) :
    l.sum = owningExponent (l.map head).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons, owningExponent_add, ← ih, owningExponent_head']

end ScaleRing

/-- The exponents of a left finite set below a budget. -/
def below {S : Set ℝ} (fin : ∀ M : ℝ, (S ∩ Iic M).Finite) (B : ℝ) : Finset ℝ :=
  ((fin B).subset (inter_subset_inter_right S Iio_subset_Iic_self) : (S ∩ Iio B).Finite).toFinset

theorem mem_below {S : Set ℝ} (fin : ∀ M : ℝ, (S ∩ Iic M).Finite) {B a : ℝ} :
    a ∈ below fin B ↔ a ∈ S ∧ a < B := by
  simp only [below, Set.Finite.mem_toFinset, mem_inter_iff, mem_Iio]

/-- The positive exponents of the implicit recursion. -/
def closureValues (S : PositiveImplicitSeeds 1) : Set ℝ := {a : ℝ | owningExponent a ∈ implicitPositiveClosure S}

theorem closureValues_finite (S : PositiveImplicitSeeds 1) (M : ℝ) : (closureValues S ∩ Iic M).Finite :=
  ((implicitSeedGeometry S).prefixLeftFinite.1 M).subset fun a ha => ⟨⟨_, ha.1, rfl⟩, ha.2⟩

theorem closureValues_pos (S : PositiveImplicitSeeds 1) {a : ℝ} (ha : a ∈ closureValues S) : 0 < a :=
  (Prod.Lex.toLex_lt_toLex.mp ((implicitSeedGeometry S).positive _ ha)).elim id fun h => (lt_irrefl _ h.2).elim

/-- A finite Taylor collision: one seed and an ordered word of increments. -/
abbrev Collision := Retest.FlagExponent 1 × List (Retest.FlagExponent 1)

/-- The total exponent of a collision. -/
def Collision.total (p : Collision) : ℝ := (ofLex p.1).1 + (p.2.map ScaleRing.head).sum

theorem Collision.total_eq (p : Collision) (g : ℝ) : p.1 + p.2.sum = owningExponent g ↔ p.total = g := by
  have : p.1 + p.2.sum = owningExponent p.total := by
    rw [Collision.total, ScaleRing.owningExponent_add, ← ScaleRing.owningExponent_sum]
    exact congrArg (· + p.2.sum) (ScaleRing.owningExponent_head' p.1).symm
  rw [this]
  exact ⟨fun h => congrArg (fun v : Retest.FlagExponent 1 => (ofLex v).1) h, fun h => by rw [h]⟩

namespace ScaleRing

variable {A : Type*} [CommRing A] (Q : ScaleRing A) {q : ℕ}

/-- The finite Taylor sum of tensors `φ` in increments `δ`, over a finite list of seeds and below a finite degree,
restricted to the selected terms. Source: `04-calculus.tex:1020–1027`. -/
def taylorSum (φ : ℝ → (h : ℕ) → (Fin h → Fin q) → A) (sel : ℝ → ℕ → Prop) [∀ a h, Decidable (sel a h)]
    (seeds : Finset ℝ) (K : ℕ) (δ : Fin q → A) : A :=
  ∑ a ∈ seeds, ∑ h ∈ Finset.range K, if sel a h then
    Q.symbol a * ∑ color : Fin h → Fin q, φ a h color * ∏ t, δ (color t) else 0

/-- The coefficient of one collision. -/
def collisionWeight (φ : ℝ → (h : ℕ) → (Fin h → Fin q) → A) (d : ℝ → Fin q → A) (p : Collision) : A :=
  ∑ color : Fin p.2.length → Fin q, φ (ofLex p.1).1 p.2.length color * ∏ t, d (head (p.2.get t)) (color t)

theorem collisionWeight_mem (φ : ℝ → (h : ℕ) → (Fin h → Fin q) → A) (hφ : ∀ a h color, φ a h color ∈ Q.order 0)
    (d : ℝ → Fin q → A) (hd : ∀ g i, d g i ∈ Q.order 0) (p : Collision) : collisionWeight φ d p ∈ Q.order 0 := by
  refine (Q.order 0).sum_mem fun color _ => Q.mul_zero_mem (hφ _ _ _) ?_
  have := Q.prod_mem Finset.univ (f := fun t => d (head (p.2.get t)) (color t)) (c := 0) fun t _ => hd _ _
  rwa [mul_zero] at this

theorem collisionWeight_ofFn (φ : ℝ → (h : ℕ) → (Fin h → Fin q) → A) (d : ℝ → Fin q → A) (a : ℝ) {h : ℕ}
    (γ : Fin h → ℝ) :
    collisionWeight φ d (owningExponent a, List.ofFn fun t => owningExponent (γ t)) =
      ∑ color : Fin h → Fin q, φ a h color * ∏ t, d (γ t) (color t) := by
  have general (l : List (Retest.FlagExponent 1)) (h : ℕ) (e : l.length = h) :
      collisionWeight φ d (owningExponent a, l) =
        ∑ color : Fin h → Fin q, φ a h color * ∏ t : Fin h, d (head (l.get (Fin.cast e.symm t))) (color t) := by
    subst e
    rfl
  rw [general _ h (List.length_ofFn)]
  refine Finset.sum_congr rfl fun color _ => congrArg (φ a h color * ·) (Finset.prod_congr rfl fun t _ => ?_)
  rw [List.get_ofFn]
  rfl

theorem symbol_sum {h : ℕ} (γ : Fin h → ℝ) : Q.symbol (∑ t, γ t) = ∏ t, Q.symbol (γ t) := by
  induction h with
  | zero => simp [Q.symbol_zero]
  | succ h ih => rw [Fin.sum_univ_succ, Fin.prod_univ_succ, Q.symbol_add, ih]

theorem total_ofFn (a : ℝ) {h : ℕ} (γ : Fin h → ℝ) :
    Collision.total (owningExponent a, List.ofFn fun t => owningExponent (γ t)) = a + ∑ t, γ t := by
  simp only [Collision.total, List.map_ofFn, List.sum_ofFn]
  rfl

/-- One Taylor term in truncated increments is a sum over the words of its letters. -/
theorem taylorTerm_words (φ : ℝ → (h : ℕ) → (Fin h → Fin q) → A) (d : ℝ → Fin q → A) (G : Finset ℝ) (a : ℝ) (h : ℕ) :
    Q.symbol a * ∑ color : Fin h → Fin q, φ a h color * ∏ t, ∑ g ∈ G, Q.symbol g * d g (color t) =
      ∑ γ ∈ Fintype.piFinset fun _ : Fin h => G,
        Q.symbol (Collision.total (owningExponent a, List.ofFn fun t => owningExponent (γ t))) *
          collisionWeight φ d (owningExponent a, List.ofFn fun t => owningExponent (γ t)) := by
  simp only [collisionWeight_ofFn, total_ofFn, Q.symbol_add, Q.symbol_sum]
  rw [Finset.mul_sum]
  simp only [Finset.prod_univ_sum, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun color _ => ?_
  ring

/-- A finite Taylor sum in the truncated increments is the sum of its collisions, regrouped by the total exponent, up
to the budget. The fibers `fib g` contain exactly the selected collisions of total `g` with seeds in `T` and letters in
the closure. Source: `04-calculus.tex:245–277,1038–1048,1086–1093`. -/
theorem taylorSum_regroup (φ : ℝ → (h : ℕ) → (Fin h → Fin q) → A) (hφ : ∀ a h color, φ a h color ∈ Q.order 0)
    (sel : ℝ → ℕ → Prop) [∀ a h, Decidable (sel a h)] (S : PositiveImplicitSeeds 1) (d : ℝ → Fin q → A)
    (hd : ∀ g i, d g i ∈ Q.order 0) (T : Set ℝ) (fib : ℝ → Finset Collision)
    (mem_fib : ∀ g p, p ∈ fib g ↔ ((ofLex p.1).1 ∈ T ∧ (∀ a ∈ p.2, a ∈ implicitPositiveClosure S) ∧ p.total = g) ∧
      sel (ofLex p.1).1 p.2.length)
    (V : Set ℝ) (finV : ∀ M : ℝ, (V ∩ Iic M).Finite) (inV : ∀ g p, p ∈ fib g → g ∈ V)
    (seeds : Finset ℝ) (seedsT : ∀ a ∈ seeds, a ∈ T) (K : ℕ) (B B' : ℝ)
    (covers : ∀ g < B, ∀ p ∈ fib g, (ofLex p.1).1 ∈ seeds ∧ p.2.length < K ∧ ∀ a ∈ p.2, head a < B') :
    Q.taylorSum φ sel seeds K (fun i => ∑ g ∈ below (closureValues_finite S) B', Q.symbol g * d g i) -
      ∑ g ∈ below finV B, Q.symbol g * ∑ p ∈ fib g, collisionWeight φ d p ∈ Q.order B := by
  classical
  let G := below (closureValues_finite S) B'
  let words : Finset (Σ _ : ℝ, Σ h : ℕ, Fin h → ℝ) :=
    (seeds.sigma fun _ => (Finset.range K).sigma fun h => Fintype.piFinset fun _ : Fin h => G).filter
      fun x => sel x.1 x.2.1
  let read (x : Σ _ : ℝ, Σ h : ℕ, Fin h → ℝ) : Collision :=
    (owningExponent x.1, List.ofFn fun t => owningExponent (x.2.2 t))
  let Φ (p : Collision) : A := Q.symbol p.total * collisionWeight φ d p
  have inj : Function.Injective read := by
    rintro ⟨a, h, γ⟩ ⟨a', h', γ'⟩ e
    have e1 : a = a' := congrArg (fun p : Collision => (ofLex p.1).1) e
    have e2 : List.ofFn (fun t => owningExponent (γ t)) = List.ofFn fun t => owningExponent (γ' t) :=
      congrArg Prod.snd e
    have len : h = h' := by simpa using congrArg List.length e2
    subst e1 len
    have e3 := List.ofFn_injective e2
    have e4 : γ = γ' := funext fun t => congrArg (fun v : Retest.FlagExponent 1 => (ofLex v).1) (congrFun e3 t)
    rw [e4]
  have sum_eq : Q.taylorSum φ sel seeds K (fun i => ∑ g ∈ G, Q.symbol g * d g i) = ∑ p ∈ words.image read, Φ p := by
    rw [Finset.sum_image fun x _ y _ e => inj e, Finset.sum_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases ok : sel a h
    · simp only [ite_eq_left ok]
      exact Q.taylorTerm_words φ d G a h
    · simp only [ite_eq_right ok, Finset.sum_const_zero]
  have mem_box (p : Collision) : p ∈ words.image read ↔ (ofLex p.1).1 ∈ seeds ∧ p.2.length < K ∧
      (∀ a ∈ p.2, head a ∈ G) ∧ sel (ofLex p.1).1 p.2.length := by
    simp only [Finset.mem_image, words, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨a, h, γ⟩, ⟨⟨ha, hh, hγ⟩, ok⟩, rfl⟩
      refine ⟨ha, by simpa [read] using hh, ?_, by simp only [read, List.length_ofFn]; exact ok⟩
      intro v hv
      obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).mp hv
      exact hγ t
    · rintro ⟨ha, hh, hγ, ok⟩
      refine ⟨⟨(ofLex p.1).1, p.2.length, fun t => head (p.2.get t)⟩, ⟨⟨ha, hh, fun t => hγ _ (List.get_mem _ _)⟩, ok⟩, ?_⟩
      refine Prod.ext (owningExponent_head' p.1) ?_
      change List.ofFn (fun t => owningExponent (head (p.2.get t))) = p.2
      simp only [owningExponent_head']
      exact List.ofFn_get p.2
  have fibers : (words.image read).filter (fun p => p.total < B) = (below finV B).biUnion fib := by
    ext p
    rw [Finset.mem_filter, mem_box, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨ha, -, hγ, ok⟩, lt⟩
      have here : p ∈ fib p.total := (mem_fib _ p).mpr ⟨⟨seedsT _ ha, fun a h => by
        have := ((mem_below _).mp (hγ a h)).1
        rwa [closureValues, mem_ofPred_eq, owningExponent_head'] at this, rfl⟩, ok⟩
      exact ⟨p.total, (mem_below finV).mpr ⟨inV _ p here, lt⟩, here⟩
    · rintro ⟨g, hg, here⟩
      obtain ⟨-, lt⟩ := (mem_below finV).mp hg
      obtain ⟨⟨-, letters, total⟩, ok⟩ := (mem_fib g p).mp here
      obtain ⟨ha, hh, hlt⟩ := covers g lt p here
      refine ⟨⟨ha, hh, fun a h => (mem_below _).mpr ⟨?_, hlt a h⟩, ok⟩, total ▸ lt⟩
      rw [closureValues, mem_ofPred_eq, owningExponent_head']
      exact letters a h
  have regroup : ∑ p ∈ (words.image read).filter (fun p => p.total < B), Φ p =
      ∑ g ∈ below finV B, Q.symbol g * ∑ p ∈ fib g, collisionWeight φ d p := by
    rw [fibers, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Φ, ((mem_fib g p).mp hp).1.2.2]
    · intro g _ g' _ ne
      refine Finset.disjoint_left.mpr fun p hp hp' => ne ?_
      exact ((mem_fib g p).mp hp).1.2.2.symm.trans ((mem_fib g' p).mp hp').1.2.2
  rw [sum_eq, ← Finset.sum_filter_add_sum_filter_not (words.image read) fun p => p.total < B, regroup, add_sub_cancel_left]
  refine (Q.order B).sum_mem fun p hp => ?_
  have le : B ≤ p.total := not_lt.mp (Finset.mem_filter.mp hp).2
  exact Q.anti le (Q.mul_zero_mem (Q.symbol_mem _) (Q.collisionWeight_mem φ hφ d hd p))

/-- Finite Taylor sums in two families of increments which agree up to order `B'`.
Source: `04-calculus.tex:1038–1062`. -/
theorem taylorSum_sub_mem (φ : ℝ → (h : ℕ) → (Fin h → Fin q) → A) (hφ : ∀ a h color, φ a h color ∈ Q.order 0)
    (sel : ℝ → ℕ → Prop) [∀ a h, Decidable (sel a h)] (seeds : Finset ℝ) (K : ℕ) {δ δ' : Fin q → A} {c B B' : ℝ}
    (hδ : ∀ i, δ i ∈ Q.order c) (hδ' : ∀ i, δ' i ∈ Q.order c) (close : ∀ i, δ i - δ' i ∈ Q.order B')
    (enough : ∀ a ∈ seeds, ∀ h, h ≠ 0 → sel a h → B ≤ a + (B' + ((h : ℝ) - 1) * c)) :
    Q.taylorSum φ sel seeds K δ - Q.taylorSum φ sel seeds K δ' ∈ Q.order B := by
  unfold taylorSum
  rw [← Finset.sum_sub_distrib]
  refine (Q.order B).sum_mem fun a ha => ?_
  rw [← Finset.sum_sub_distrib]
  refine (Q.order B).sum_mem fun h _ => ?_
  by_cases ok : sel a h
  · rw [ite_eq_left ok, ite_eq_left ok, ← mul_sub, ← Finset.sum_sub_distrib]
    by_cases h0 : h = 0
    · subst h0
      simp [(Q.order B).zero_mem]
    · refine Q.anti (enough a ha h h0 ok) (Q.mul_mem (Q.symbol_mem a) ((Q.order _).sum_mem fun color _ => ?_))
      rw [← mul_sub]
      exact Q.zero_mul_mem (hφ a h color) (Q.prod_sub_mem (fun t => hδ _) (fun t => hδ' _) fun t => close _)
  · rw [ite_eq_right ok, ite_eq_right ok, sub_self]
    exact (Q.order B).zero_mem

/-- The letters of a word in the closure are at least the smallest one. -/
theorem letters_bound {S : PositiveImplicitSeeds 1} {c : ℝ} (low : ∀ g ∈ closureValues S, c ≤ g)
    (l : List (Retest.FlagExponent 1)) (letters : ∀ a ∈ l, a ∈ implicitPositiveClosure S) :
    l.length * c ≤ (l.map head).sum ∧ ∀ a ∈ l, head a + ((l.length : ℝ) - 1) * c ≤ (l.map head).sum := by
  induction l with
  | nil => simp
  | cons g l ih =>
    obtain ⟨len, each⟩ := ih fun a ha => letters a (List.mem_cons_of_mem g ha)
    have first : c ≤ head g := low _ (by
      rw [closureValues, mem_ofPred_eq, owningExponent_head']
      exact letters g List.mem_cons_self)
    rw [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    refine ⟨by linarith, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | h
    · linarith
    · linarith [each a h]

theorem truncated_mem {S : PositiveImplicitSeeds 1} {d : ℝ → Fin q → A} (hd : ∀ g i, d g i ∈ Q.order 0) {c : ℝ}
    (low : ∀ g ∈ closureValues S, c ≤ g) (B : ℝ) (i : Fin q) :
    ∑ g ∈ below (closureValues_finite S) B, Q.symbol g * d g i ∈ Q.order c :=
  (Q.order c).sum_mem fun g hg => Q.anti (low g ((mem_below _).mp hg).1) (Q.mul_zero_mem (Q.symbol_mem g) (hd g i))

/-- The polynomials of the coefficients satisfy the implicit recursion. Source: `04-calculus.tex:1033–1048`. -/
theorem owningCoefficientPolynomial_step (S : PositiveImplicitSeeds 1) (g : Retest.FlagExponent 1) (i : Fin q) :
    owningCoefficientPolynomial S g i =
      owningPolynomialStep S (implicitSeedGeometry S) (owningCoefficientPolynomial S) g i := by
  have fixed : owningCoefficientPolynomial (q := q) S =
      (Retest.implicitCorrection S.prefixLeftFinite S.positive (owningPolynomialWeight (q := q))).coeff := by
    funext g i
    unfold owningCoefficientPolynomial
    rw [owningPolynomialReplay_eq, Retest.implicitReplay_eq_correction S.prefixLeftFinite S.positive
      (owningPolynomialWeight (q := q)) 0 g _ le_rfl]
  rw [owningPolynomialStep_functional, fixed]
  exact congrFun (Retest.implicitCorrection_coeff_eq S.prefixLeftFinite S.positive (owningPolynomialWeight (q := q)) g) i

theorem eval_mem {τ : Type*} {atom : τ → A} (hatom : ∀ t, atom t ∈ Q.order 0) (p : MvPolynomial τ ℂ) :
    MvPolynomial.eval₂ Q.scalar atom p ∈ Q.order 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using Q.scalar_mem a
  | add p r hp hr => rw [MvPolynomial.eval₂_add]; exact (Q.order 0).add_mem hp hr
  | mul_X p t hp => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact Q.mul_zero_mem hp (hatom t)

/-- A small solution of a regular equation up to every order is, up to every order, the finite sum of its formal
coefficients. The atoms are the Taylor tensors and the entries of the inverse linear part, at the outer root; the
symbol is the current one. Source: `04-calculus.tex:1018–1073`. -/
theorem implicit_series (S : PositiveImplicitSeeds 1) (atom : OwningTaylorAtom q → A)
    (hatom : ∀ t, atom t ∈ Q.order 0) (constant : ∀ color i, atom (.tensor 0 0 color i) = 0)
    (inverse : ∀ B i l, ∑ j, atom (.inverse i j) * atom (.tensor 0 1 (fun _ => l) j) - (if i = l then 1 else 0) ∈ Q.order B)
    (δ : Fin q → A) {c : ℝ} (c0 : 0 < c) (low : ∀ g ∈ closureValues S, c ≤ g)
    (small : ∀ i, δ i ∈ Q.order c)
    (equation : ∀ B, ∃ (seeds : Finset ℝ) (K : ℕ), 0 ∈ seeds ∧ 1 < K ∧ B ≤ K * c ∧
      (∀ a ∈ seeds, a = 0 ∨ owningExponent a ∈ S.support) ∧ (∀ a, owningExponent a ∈ S.support → a < B → a ∈ seeds) ∧
      ∀ i, Q.taylorSum (fun a h color => atom (.tensor a h color i)) (fun _ _ => True) seeds K δ ∈ Q.order B)
    (B : ℝ) (i : Fin q) :
    δ i - ∑ g ∈ below (closureValues_finite S) B, Q.symbol g *
      MvPolynomial.eval₂ Q.scalar atom (owningCoefficientPolynomial S (owningExponent g) i) ∈ Q.order B := by
  classical
  let d (g : ℝ) (i : Fin q) : A := MvPolynomial.eval₂ Q.scalar atom (owningCoefficientPolynomial S (owningExponent g) i)
  have hd (g i) : d g i ∈ Q.order 0 := Q.eval_mem hatom _
  let D (B : ℝ) (i : Fin q) : A := ∑ g ∈ below (closureValues_finite S) B, Q.symbol g * d g i
  let sel (a : ℝ) (h : ℕ) : Prop := a ≠ 0 ∨ 2 ≤ h
  let T : Set ℝ := {a | owningExponent a ∈ insert 0 S.support}
  let fib (g : ℝ) : Finset Collision :=
    (finite_positiveImplicitFiber (implicitSeedGeometry S) (owningExponent g)).toFinset
  have headZero (g : Retest.FlagExponent 1) : g ≠ 0 ↔ head g ≠ 0 := by
    refine not_congr ⟨fun h => by rw [h]; rfl, fun h => ?_⟩
    rw [← owningExponent_head' g, h]
    rfl
  have mem_fib (g : ℝ) (p : Collision) : p ∈ fib g ↔ ((ofLex p.1).1 ∈ T ∧
      (∀ a ∈ p.2, a ∈ implicitPositiveClosure S) ∧ p.total = g) ∧ sel (ofLex p.1).1 p.2.length := by
    simp only [fib, Set.Finite.mem_toFinset, positiveImplicitFiber, Retest.taylorCoefficientFiber, mem_ofPred_eq, T,
      Collision.total_eq, headZero, sel]
    rw [show owningExponent (ofLex p.1).1 = p.1 from owningExponent_head' p.1]
  have inV (g : ℝ) (p : Collision) (hp : p ∈ fib g) : g ∈ closureValues S := by
    by_contra out
    have := Retest.implicitCoefficientFiber_eq_empty_of_not_mem S.positive out
    rw [← positiveImplicitFiber_eq] at this
    simp only [fib, Set.Finite.mem_toFinset, this] at hp
    exact hp
  have lowSeed (a : ℝ) (ha : a ∈ T) (ne : a ≠ 0) : c ≤ a := by
    rcases ha with e | h
    · exact (ne (congrArg (fun v : Retest.FlagExponent 1 => (ofLex v).1) e)).elim
    · exact low a ⟨AddSubmonoid.subset_closure h, fun e => ne (congrArg (fun v : Retest.FlagExponent 1 => (ofLex v).1) e)⟩
  -- one step of the induction gains the order `c`
  have step (B : ℝ) (B0 : 0 ≤ B) (hB : ∀ i, δ i - D B i ∈ Q.order B) (i : Fin q) :
      δ i - D (B + c) i ∈ Q.order (B + c) := by
    obtain ⟨seeds, K, zero, one, enough, sub, full, solved⟩ := equation (B + c)
    let φ (j : Fin q) (a : ℝ) (h : ℕ) (color : Fin h → Fin q) : A := atom (.tensor a h color j)
    have hφ (j a h color) : φ j a h color ∈ Q.order 0 := hatom _
    let N (j : Fin q) (δ : Fin q → A) : A := Q.taylorSum (φ j) sel seeds K δ
    have seedsT (a : ℝ) (ha : a ∈ seeds) : a ∈ T := (sub a ha).elim (fun e => by subst e; exact Or.inl rfl) Or.inr
    have split (j : Fin q) : Q.taylorSum (φ j) (fun _ _ => True) seeds K δ =
        ∑ l, atom (.tensor 0 1 (fun _ => l) j) * δ l + N j δ := by
      have linear : ∑ a ∈ seeds, ∑ h ∈ Finset.range K, (if a = 0 ∧ h < 2 then
          Q.symbol a * ∑ color : Fin h → Fin q, φ j a h color * ∏ t, δ (color t) else 0) =
            ∑ l, atom (.tensor 0 1 (fun _ => l) j) * δ l := by
        rw [Finset.sum_eq_single_of_mem 0 zero fun a _ ne => by simp [ne]]
        have two : Finset.range 2 ⊆ Finset.range K := Finset.range_subset_range.mpr one
        rw [← Finset.sum_subset two fun h _ out => by
          rw [Finset.mem_range] at out
          simp [out]]
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [true_and, Nat.zero_lt_two, Nat.one_lt_two, ite_true, Q.symbol_zero, one_mul]
        have none : ∑ color : Fin 0 → Fin q, φ j 0 0 color * ∏ t, δ (color t) = 0 :=
          Finset.sum_eq_zero fun color _ => by rw [show φ j 0 0 color = 0 from constant color j, zero_mul]
        rw [none, zero_add]
        refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin q)) _ _ fun color => ?_)
        rw [Fin.prod_univ_one]
        refine congrArg₂ (· * ·) (congrArg (fun f => atom (.tensor 0 1 f j)) ?_) rfl
        funext t
        rw [Subsingleton.elim t 0]
        rfl
      rw [← linear]
      change _ = _ + Q.taylorSum (φ j) sel seeds K δ
      unfold taylorSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases ok : sel a h
      · have : ¬(a = 0 ∧ h < 2) := fun ⟨e, l⟩ => ok.elim (fun ne => ne e) (fun g => by omega)
        rw [ite_eq_left trivial, ite_eq_right this, ite_eq_left ok, zero_add]
      · have : a = 0 ∧ h < 2 := by
          simp only [sel, not_or, not_not, not_le] at ok
          exact ok
        rw [ite_eq_left trivial, ite_eq_left this, ite_eq_right ok, add_zero]
    have normalized : δ i + ∑ j, atom (.inverse i j) * N j δ ∈ Q.order (B + c) := by
      have product : ∑ j, atom (.inverse i j) * Q.taylorSum (φ j) (fun _ _ => True) seeds K δ ∈ Q.order (B + c) :=
        (Q.order _).sum_mem fun j _ => Q.zero_mul_mem (hatom _) (solved j)
      have unit : ∑ l, (∑ j, atom (.inverse i j) * atom (.tensor 0 1 (fun _ => l) j) - if i = l then 1 else 0) * δ l ∈
          Q.order (B + c) :=
        (Q.order _).sum_mem fun l _ => Q.mul_zero_mem (inverse _ i l) (Q.anti c0.le (small l))
      have := (Q.order _).sub_mem product unit
      convert this using 1
      simp only [split, mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc]
      ring
    have replaced (j : Fin q) : N j δ - N j (D B) ∈ Q.order (B + c) := by
      refine Q.taylorSum_sub_mem (φ j) (hφ j) sel seeds K small (fun i => Q.truncated_mem hd low B i) hB
        fun a ha h h0 ok => ?_
      have one : (1 : ℝ) ≤ h := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      by_cases a0 : a = 0
      · have two : (2 : ℝ) ≤ h := by exact_mod_cast ok.resolve_left (not_not.mpr a0)
        have : 1 * c ≤ ((h : ℝ) - 1) * c := mul_le_mul_of_nonneg_right (by linarith) c0.le
        linarith
      · have := lowSeed a (seedsT a ha) a0
        have : 0 ≤ ((h : ℝ) - 1) * c := mul_nonneg (by linarith) c0.le
        linarith
    have regrouped (j : Fin q) : N j (D B) - ∑ g ∈ below (closureValues_finite S) (B + c), Q.symbol g *
        ∑ p ∈ fib g, collisionWeight (φ j) d p ∈ Q.order (B + c) := by
      refine Q.taylorSum_regroup (φ j) (hφ j) sel S d hd T fib mem_fib _ (closureValues_finite S) inV seeds seedsT K
        (B + c) B fun g lt p hp => ?_
      obtain ⟨⟨seed, letters, total⟩, ok⟩ := (mem_fib g p).mp hp
      obtain ⟨len, each⟩ := letters_bound low p.2 letters
      have pos : 0 ≤ (p.2.length : ℝ) * c := by positivity
      have value : (ofLex p.1).1 + (p.2.map head).sum = g := total
      have nonneg : 0 ≤ (ofLex p.1).1 := by
        by_cases e : (ofLex p.1).1 = 0
        · exact e.ge
        · exact c0.le.trans (lowSeed _ seed e)
      refine ⟨?_, ?_, fun a ha => ?_⟩
      · rcases seed with e | h
        · rw [show (ofLex p.1).1 = 0 from congrArg (fun v : Retest.FlagExponent 1 => (ofLex v).1) e]
          exact zero
        · exact full _ h (by linarith)
      · have : (p.2.length : ℝ) * c < K * c := by linarith
        exact_mod_cast lt_of_mul_lt_mul_right this c0.le
      · have one : (1 : ℝ) ≤ p.2.length := by exact_mod_cast List.length_pos_of_mem ha
        by_cases e : (ofLex p.1).1 = 0
        · have two : (2 : ℝ) ≤ p.2.length := by exact_mod_cast ok.resolve_left (not_not.mpr e)
          have : 1 * c ≤ ((p.2.length : ℝ) - 1) * c := mul_le_mul_of_nonneg_right (by linarith) c0.le
          linarith [each a ha]
        · have := lowSeed _ seed e
          have : 0 ≤ ((p.2.length : ℝ) - 1) * c := mul_nonneg (by linarith) c0.le
          linarith [each a ha]
    have formal (g : ℝ) : d g i = -∑ j, atom (.inverse i j) * ∑ p ∈ fib g, collisionWeight (φ j) d p := by
      change MvPolynomial.eval₂Hom Q.scalar atom (owningCoefficientPolynomial S (owningExponent g) i) = _
      rw [owningCoefficientPolynomial_step]
      simp only [owningPolynomialStep, map_sum, map_neg, map_mul, map_prod, MvPolynomial.eval₂Hom_X', Finset.mul_sum,
        Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_)
      rw [collisionWeight, Finset.mul_sum]
      refine Finset.sum_congr rfl fun color _ => ?_
      refine congrArg (fun v => atom (.inverse i j) * (atom (.tensor (ofLex p.1).1 p.2.length color j) * v))
        (Finset.prod_congr rfl fun t _ => ?_)
      change _ = MvPolynomial.eval₂ Q.scalar atom (owningCoefficientPolynomial S (owningExponent (head (p.2.get t))) (color t))
      rw [owningExponent_head']
      rfl
    have closed : D (B + c) i = -∑ j, atom (.inverse i j) * ∑ g ∈ below (closureValues_finite S) (B + c), Q.symbol g *
        ∑ p ∈ fib g, collisionWeight (φ j) d p := by
      simp only [D, formal, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun g _ =>
        Finset.sum_congr rfl fun p _ => ?_)
      ring
    have rest : ∑ j, atom (.inverse i j) * ((N j δ - N j (D B)) + (N j (D B) -
        ∑ g ∈ below (closureValues_finite S) (B + c), Q.symbol g * ∑ p ∈ fib g, collisionWeight (φ j) d p)) ∈
          Q.order (B + c) :=
      (Q.order _).sum_mem fun j _ => Q.zero_mul_mem (hatom _) ((Q.order _).add_mem (replaced j) (regrouped j))
    have := (Q.order _).sub_mem normalized rest
    convert this using 1
    rw [closed]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have multiples (N : ℕ) : ∀ i, δ i - D (N * c) i ∈ Q.order (N * c) := by
    induction N with
    | zero =>
      intro i
      have empty : D ((0 : ℕ) * c) i = 0 := Finset.sum_eq_zero fun g hg => by
        obtain ⟨h1, h2⟩ := (mem_below _).mp hg
        have := closureValues_pos S h1
        simp only [Nat.cast_zero, zero_mul] at h2
        linarith
      rw [empty, sub_zero]
      exact Q.anti (by simpa using c0.le) (small i)
    | succ N ih =>
      have := step (N * c) (by positivity) ih
      intro i
      convert this i using 2 <;> push_cast <;> ring_nf
  obtain ⟨N, hN⟩ := exists_nat_ge (B / c)
  have le : B ≤ N * c := (div_le_iff₀ c0).mp hN
  have tail : D (N * c) i - D B i ∈ Q.order B := by
    have sub : below (closureValues_finite S) B ⊆ below (closureValues_finite S) (N * c) := fun g hg =>
      (mem_below _).mpr ⟨((mem_below _).mp hg).1, ((mem_below _).mp hg).2.trans_le le⟩
    simp only [D]
    rw [← Finset.sum_sdiff sub, add_sub_cancel_right]
    refine (Q.order B).sum_mem fun g hg => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hg
    have : B ≤ g := not_lt.mp fun lt => h2 ((mem_below _).mpr ⟨((mem_below _).mp h1).1, lt⟩)
    exact Q.anti this (Q.mul_zero_mem (Q.symbol_mem g) (hd g i))
  have := (Q.order B).add_mem (Q.anti le (multiples N i)) tail
  convert this using 1
  ring

/-- An element which is, up to every order, a finite Taylor sum in the correction has the coefficients of the finite
Taylor collisions, up to every order. Its seeds may be negative. Source: `04-calculus.tex:1086–1093`. -/
theorem substitution_series (S : PositiveImplicitSeeds 1) (d : ℝ → Fin q → A) (hd : ∀ g i, d g i ∈ Q.order 0)
    (δ : Fin q → A) {c : ℝ} (c0 : 0 < c) (low : ∀ g ∈ closureValues S, c ≤ g)
    (small : ∀ i, δ i ∈ Q.order c)
    (series : ∀ B i, δ i - ∑ g ∈ below (closureValues_finite S) B, Q.symbol g * d g i ∈ Q.order B)
    (φ : ℝ → (h : ℕ) → (Fin h → Fin q) → A) (hφ : ∀ a h color, φ a h color ∈ Q.order 0)
    (T : Set ℝ) (finT : ∀ M : ℝ, (T ∩ Iic M).Finite) (fib : ℝ → Finset Collision)
    (mem_fib : ∀ g p, p ∈ fib g ↔ (ofLex p.1).1 ∈ T ∧ (∀ a ∈ p.2, a ∈ implicitPositiveClosure S) ∧ p.total = g)
    (V : Set ℝ) (finV : ∀ M : ℝ, (V ∩ Iic M).Finite) (inV : ∀ g p, p ∈ fib g → g ∈ V) (f : A)
    (taylor : ∀ B, ∃ (seeds : Finset ℝ) (K : ℕ), (∀ a ∈ seeds, a ∈ T) ∧ (∀ a ∈ T, a < B → a ∈ seeds) ∧
      (∀ a ∈ seeds, B ≤ a + K * c) ∧ B ≤ K * c ∧
      f - Q.taylorSum φ (fun _ _ => True) seeds K δ ∈ Q.order B) (B : ℝ) :
    f - ∑ g ∈ below finV B, Q.symbol g * ∑ p ∈ fib g, collisionWeight φ d p ∈ Q.order B := by
  classical
  obtain ⟨seeds, K, sub, full, enough, -, expansion⟩ := taylor B
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ a ∈ seeds, B - a ≤ L := by
    obtain ⟨L, h⟩ := (seeds.image fun a => B - a).finite_toSet.bddAbove
    exact ⟨L, fun a ha => h (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))⟩
  let D (i : Fin q) := ∑ g ∈ below (closureValues_finite S) L, Q.symbol g * d g i
  have second := Q.taylorSum_sub_mem φ hφ (fun _ _ => True) seeds K (B := B) (B' := L) small
    (fun i => Q.truncated_mem hd low L i) (fun i => series L i) fun a ha h h0 _ => by
      have one : (1 : ℝ) ≤ h := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have := hL a ha
      have : 0 ≤ ((h : ℝ) - 1) * c := mul_nonneg (by linarith) c0.le
      linarith
  have third := Q.taylorSum_regroup φ hφ (fun _ _ => True) S d hd T fib
    (fun g p => (mem_fib g p).trans (and_iff_left trivial).symm) V finV inV seeds sub K B L fun g lt p hp => by
      obtain ⟨seed, letters, total⟩ := (mem_fib g p).mp hp
      obtain ⟨len, each⟩ := letters_bound low p.2 letters
      have pos : 0 ≤ (p.2.length : ℝ) * c := by positivity
      have value : (ofLex p.1).1 + (p.2.map head).sum = g := total
      have here : (ofLex p.1).1 ∈ seeds := full _ seed (by linarith)
      refine ⟨here, ?_, fun a ha => ?_⟩
      · have : (p.2.length : ℝ) * c < K * c := by linarith [enough _ here]
        exact_mod_cast lt_of_mul_lt_mul_right this c0.le
      · have one : (1 : ℝ) ≤ p.2.length := by exact_mod_cast List.length_pos_of_mem ha
        have : 0 ≤ ((p.2.length : ℝ) - 1) * c := mul_nonneg (by linarith) c0.le
        linarith [each a ha, hL _ here]
  have all := (Q.order B).add_mem ((Q.order B).add_mem expansion second) third
  convert all using 1
  ring

#print axioms taylorSum_regroup
#print axioms implicit_series
#print axioms substitution_series

end ScaleRing

end Hilbert16.CleanRoom.Series
