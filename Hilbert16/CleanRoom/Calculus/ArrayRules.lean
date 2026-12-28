import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.ImplicitFactory
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.FormalChildren
import Hilbert16.CleanRoom.GraphArrays
import Hilbert16.PacketCalculus.RawProductCoefficients
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-! # The coefficient rules of a regular substitution over any ring

The re-expansion of an array along a solved sheet uses at each owning depth the slices of the array and of the
equations, their formal derivatives in the unknowns, the inverse of the linear part and the finite polynomials of the
implicit recursion. The rules make sense over every commutative ring with derivations; over the ring of ordinary
germs they are the formal graph array, over functions on the old chart they give the re-expanded raw functions. A
relation between arrays over two rings which is a subring, and is kept by the derivatives, the slices, the equations
and the inverses, is kept by the whole recursion.
Source: `04-calculus.tex:245–277,356–402,1018–1049,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent)

section Operations

variable {m : ℕ} {R : Type*} [CommRing R]

/-- The slice of an array at the exponent `a` of the node `j`, with zero exponents up to that node.
Source: `04-calculus.tex:1006–1017`. -/
def headSlice (j : Fin m) (a : ℝ) (X : CoefficientArray m R) : CoefficientArray m R where
  coeff ν := open Classical in if ∀ l : Fin m, l.val ≤ j.val → exponentCoordinates m ν l = 0 then
    X.coeff (exponentOfCoordinates m (Function.update (exponentCoordinates m ν) j a)) else 0
  prefixLeftFinite := by
    classical
    refine (CoefficientArray.shift (-exponentOfCoordinates m (Pi.single j a)) X).prefixLeftFinite.mono fun ν hν hz => hν ?_
    beta_reduce
    split_ifs with h
    · rw [CoefficientArray.coeff_shift, sub_neg_eq_add] at hz
      rw [← hz]
      congr 1
      conv_rhs => rw [← exponentOfCoordinates_coordinates m ν]
      rw [← PacketCalculus.exponentOfCoordinates_add]
      congr 1
      funext l
      by_cases e : l = j
      · subst e
        simp [h l le_rfl]
      · simp [Function.update_of_ne e, Pi.single_eq_of_ne e]
    · rfl

open Classical in
theorem headSlice_coeff (j : Fin m) (a : ℝ) (X : CoefficientArray m R) (ν : Space m) :
    (headSlice j a X).coeff (exponentOfCoordinates m ν) =
      if ∀ l : Fin m, l.val ≤ j.val → ν l = 0 then X.coeff (exponentOfCoordinates m (Function.update ν j a)) else 0 := by
  change (if ∀ l : Fin m, l.val ≤ j.val → exponentCoordinates m (exponentOfCoordinates m ν) l = 0 then _ else _) = _
  rw [exponentCoordinates_ofCoordinates]

theorem headSlice_zero (j : Fin m) (a : ℝ) : headSlice j a (0 : CoefficientArray m R) = 0 := by
  refine CoefficientArray.ext (funext fun ν => ?_)
  change (if _ then (0 : R) else 0) = 0
  split_ifs <;> rfl

/-- The exponents of the node `j` which occur with zero exponents before it. -/
def heads (j : Fin m) (X : CoefficientArray m R) : Set ℝ := {a | headSlice j a X ≠ 0}

theorem heads_finite (j : Fin m) (X : CoefficientArray m R) (M : ℝ) : (heads j X ∩ Iic M).Finite := by
  refine (Calculation.finite_children X.prefixLeftFinite j 0 M).subset fun a ha => ⟨?_, ha.2⟩
  by_contra out
  refine ha.1 (CoefficientArray.ext (funext fun ν => ?_))
  rw [← exponentOfCoordinates_coordinates m ν, headSlice_coeff]
  split_ifs with h
  · by_contra nz
    refine out ⟨Function.update (exponentCoordinates m ν) j a, nz, ?_, Function.update_self _ _ _⟩
    funext l
    have ne : (⟨l.val, l.isLt.trans j.isLt⟩ : Fin m) ≠ j := fun e => (Nat.ne_of_lt l.isLt) (congrArg Fin.val e)
    change Function.update (exponentCoordinates m ν) j a ⟨l.val, l.isLt.trans j.isLt⟩ = 0
    rw [Function.update_of_ne ne]
    exact h _ l.isLt.le
  · rfl

theorem headSlice_of_not_mem {j : Fin m} {a : ℝ} {X : CoefficientArray m R} (h : a ∉ heads j X) : headSlice j a X = 0 :=
  not_not.mp h

/-- Apply a map of the coefficients. -/
def mapArray {R' : Type*} [CommRing R'] (f : R → R') (f0 : f 0 = 0) (X : CoefficientArray m R) : CoefficientArray m R' where
  coeff ν := f (X.coeff ν)
  prefixLeftFinite := X.prefixLeftFinite.mono fun ν hν h => hν (by change f (X.coeff ν) = 0; rw [h, f0])

/-- Multiply each coefficient by its exponent at the node `j`. Source: `04-calculus.tex:387–402`. -/
def weightArray (s : ℂ →+* R) (j : Fin m) (X : CoefficientArray m R) : CoefficientArray m R where
  coeff ν := s (exponentCoordinates m ν j) * X.coeff ν
  prefixLeftFinite := X.prefixLeftFinite.mono fun ν hν h => hν (by
    change s (exponentCoordinates m ν j) * X.coeff ν = 0
    rw [h, mul_zero])

/-- The finite collisions with seeds in a left finite set and letters in the closure, of a given total exponent.
Source: `04-calculus.tex:245–277`. -/
def collisions {T : Set ℝ} (fin : ∀ M : ℝ, (T ∩ Iic M).Finite) (S : PositiveImplicitSeeds 1) (g : ℝ) : Finset Collision :=
  (Retest.finite_taylorCoefficientFiber (A := owningExponent '' T) ⟨fun M => (fin M).subset (by
    rintro a ⟨⟨_, ⟨v, hv, rfl⟩, rfl⟩, hM⟩
    exact ⟨hv, hM⟩), fun _ => trivial⟩ (implicitSeedGeometry S).prefixLeftFinite (implicitSeedGeometry S).positive
    (owningExponent g)).toFinset

theorem mem_collisions {T : Set ℝ} (fin : ∀ M : ℝ, (T ∩ Iic M).Finite) (S : PositiveImplicitSeeds 1) (g : ℝ)
    (p : Collision) : p ∈ collisions fin S g ↔
      (ofLex p.1).1 ∈ T ∧ (∀ a ∈ p.2, a ∈ implicitPositiveClosure S) ∧ p.total = g := by
  have seed : p.1 ∈ owningExponent '' T ↔ (ofLex p.1).1 ∈ T := by
    constructor
    · rintro ⟨a, ha, e⟩
      rw [← e]
      exact ha
    · exact fun h => ⟨_, h, ScaleRing.owningExponent_head' p.1⟩
  simp only [collisions, Set.Finite.mem_toFinset, Retest.taylorCoefficientFiber, mem_ofPred_eq, seed, Collision.total_eq]

end Operations

/-- Derivations in the unknowns, the derivative symbols of the extracted rates, the equations and the inverses of
their linear parts at each owning depth. Source: `04-calculus.tex:356–402,1018–1049`. -/
structure ArrayRules (m q : ℕ) (R : Type*) [CommRing R] where
  scalar : ℂ →+* R
  deriv : Fin q → R → R
  deriv_zero : ∀ i, deriv i 0 = 0
  symbol : Fin m → Fin q → CoefficientArray m R
  equation : Fin q → CoefficientArray m R
  inverse : Fin m → Fin q → Fin q → CoefficientArray m R
  seeds : Fin m → PositiveImplicitSeeds 1

namespace ArrayRules

variable {m q : ℕ} {R : Type*} [CommRing R] (ρ : ArrayRules m q R)

/-- A constant array. -/
def const (c : ℂ) : CoefficientArray m R := CoefficientArray.constantHom m R (ρ.scalar c)

/-- The formal derivative in an unknown. Source: `04-calculus.tex:387–402`. -/
def D (i : Fin q) (X : CoefficientArray m R) : CoefficientArray m R :=
  mapArray (ρ.deriv i) (ρ.deriv_zero i) X + ∑ j, weightArray ρ.scalar j X * ρ.symbol j i

theorem D_zero (i : Fin q) : ρ.D i 0 = 0 := by
  have h1 : mapArray (ρ.deriv i) (ρ.deriv_zero i) (0 : CoefficientArray m R) = 0 :=
    CoefficientArray.ext (funext fun _ => ρ.deriv_zero i)
  have h2 (j : Fin m) : weightArray ρ.scalar j (0 : CoefficientArray m R) = 0 :=
    CoefficientArray.ext (funext fun _ => mul_zero _)
  simp [D, h1, h2]

/-- Iterated derivatives. -/
def jet : List (Fin q) → CoefficientArray m R → CoefficientArray m R
  | [], X => X
  | i :: w, X => ρ.D i (jet w X)

theorem jet_zero (w : List (Fin q)) : ρ.jet w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [jet, ih, D_zero]

open Classical in
/-- The factors of the recursion at the node `j`. Source: `04-calculus.tex:1018–1049`. -/
def atom (j : Fin m) : OwningTaylorAtom q → CoefficientArray m R
  | .inverse r l => ρ.inverse j r l
  | .tensor a h color r => if a = 0 ∧ h = 0 then 0 else
      ρ.const (1 / (h.factorial : ℂ)) * ρ.jet (List.ofFn color) (headSlice j a (ρ.equation r))

theorem atom_constant (j : Fin m) {a : ℝ} {h : ℕ} (z : a = 0 ∧ h = 0) (color : Fin h → Fin q) (r : Fin q) :
    ρ.atom j (.tensor a h color r) = 0 := ite_eq_left z

theorem atom_tensor (j : Fin m) {a : ℝ} {h : ℕ} (z : ¬(a = 0 ∧ h = 0)) (color : Fin h → Fin q) (r : Fin q) :
    ρ.atom j (.tensor a h color r) =
      ρ.const (1 / (h.factorial : ℂ)) * ρ.jet (List.ofFn color) (headSlice j a (ρ.equation r)) := ite_eq_right z

/-- The coefficient of the correction at the node `j`. Source: `04-calculus.tex:1033–1049`. -/
def correction (j : Fin m) (g : ℝ) (r : Fin q) : CoefficientArray m R :=
  MvPolynomial.eval₂ ((CoefficientArray.constantHom m R).comp ρ.scalar) (ρ.atom j)
    (owningCoefficientPolynomial (ρ.seeds j) (owningExponent g) r)

/-- The weight of one collision. Source: `04-calculus.tex:1086–1093`. -/
def collision (j : Fin m) (X : CoefficientArray m R) (p : Collision) : CoefficientArray m R :=
  ScaleRing.collisionWeight (fun a h color => ρ.const (1 / (h.factorial : ℂ)) * ρ.jet (List.ofFn color) (headSlice j a X))
    (ρ.correction j) p

/-- One step of the re-expansion: the array at the exponent `a` of the node `j`.
Source: `04-calculus.tex:1086–1093`. -/
def step (j : Fin m) (a : ℝ) (X : CoefficientArray m R) : CoefficientArray m R :=
  ∑ p ∈ collisions (heads_finite j X) (ρ.seeds j) a, ρ.collision j X p

theorem collision_absent {j : Fin m} {X : CoefficientArray m R} {p : Collision} (h : (ofLex p.1).1 ∉ heads j X) :
    ρ.collision j X p = 0 := by
  refine Finset.sum_eq_zero fun color _ => ?_
  change ρ.const _ * ρ.jet _ (headSlice j (ofLex p.1).1 X) * _ = 0
  rw [headSlice_of_not_mem h, jet_zero, mul_zero, zero_mul]

/-- The step may use every larger left finite set of seeds. -/
theorem step_eq (j : Fin m) (a : ℝ) (X : CoefficientArray m R) {T : Set ℝ} (fin : ∀ M : ℝ, (T ∩ Iic M).Finite)
    (sub : heads j X ⊆ T) : ρ.step j a X = ∑ p ∈ collisions fin (ρ.seeds j) a, ρ.collision j X p := by
  refine Finset.sum_subset (fun p hp => ?_) fun p hp out => ?_
  · obtain ⟨h, rest⟩ := (mem_collisions _ _ _ _).mp hp
    exact (mem_collisions _ _ _ _).mpr ⟨sub h, rest⟩
  · refine ρ.collision_absent fun h => out ?_
    exact (mem_collisions _ _ _ _).mpr ⟨h, ((mem_collisions _ _ _ _).mp hp).2⟩

theorem step_zero (j : Fin m) (a : ℝ) : ρ.step j a 0 = 0 := by
  refine Finset.sum_eq_zero fun p _ => ρ.collision_absent ?_
  exact fun h => h (headSlice_zero _ _)

/-- `n` steps from the node `s`, at the exponents of `ν`. Source: `04-calculus.tex:1086–1105`. -/
def run (ν : Space m) : ℕ → ℕ → CoefficientArray m R → CoefficientArray m R
  | _, 0, X => X
  | s, n + 1, X => run ν (s + 1) n (if h : s < m then ρ.step ⟨s, h⟩ (ν ⟨s, h⟩) X else X)

theorem run_last (ν : Space m) (s n : ℕ) (X : CoefficientArray m R) :
    ρ.run ν s (n + 1) X = if h : s + n < m then ρ.step ⟨s + n, h⟩ (ν ⟨s + n, h⟩) (ρ.run ν s n X) else ρ.run ν s n X := by
  induction n generalizing s X with
  | zero => rfl
  | succ n ih =>
    change ρ.run ν (s + 1) (n + 1) _ = _
    rw [ih]
    have e : s + 1 + n = s + (n + 1) := by omega
    simp only [e]
    rfl

theorem run_congr {ν μ : Space m} (s n : ℕ) (X : CoefficientArray m R) (h : ∀ l : Fin m, s ≤ l.val → l.val < s + n → ν l = μ l) :
    ρ.run ν s n X = ρ.run μ s n X := by
  induction n generalizing s X with
  | zero => rfl
  | succ n ih =>
    change ρ.run ν (s + 1) n _ = ρ.run μ (s + 1) n _
    rw [ih (s + 1) _ fun l h1 h2 => h l (by omega) (by omega)]
    congr 1
    split_ifs with hs
    · rw [h ⟨s, hs⟩ le_rfl (by simp)]
    · rfl

theorem run_zero (ν : Space m) (s n : ℕ) : ρ.run ν s n 0 = 0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change ρ.run ν (s + 1) n _ = 0
    split_ifs with hs
    · rw [step_zero, ih]
    · exact ih _

end ArrayRules

/-! ### Relations between arrays over two rings -/

section Relation

variable {m q : ℕ} {R R' : Type*} [CommRing R] [CommRing R']

section Pairs

variable {A A' : Type*} [CommRing A] [CommRing A'] (E : Subring (A × A'))

theorem pair_add {a b : A} {a' b' : A'} (h : (a, a') ∈ E) (k : (b, b') ∈ E) : (a + b, a' + b') ∈ E := E.add_mem h k

theorem pair_mul {a b : A} {a' b' : A'} (h : (a, a') ∈ E) (k : (b, b') ∈ E) : (a * b, a' * b') ∈ E := E.mul_mem h k

theorem pair_sum {ι : Type*} (S : Finset ι) {f : ι → A} {f' : ι → A'} (h : ∀ i ∈ S, (f i, f' i) ∈ E) :
    (∑ i ∈ S, f i, ∑ i ∈ S, f' i) ∈ E := by
  classical
  induction S using Finset.induction_on with
  | empty => exact E.zero_mem
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact pair_add E (h i (Finset.mem_insert_self i S)) (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem pair_prod {ι : Type*} (S : Finset ι) {f : ι → A} {f' : ι → A'} (h : ∀ i ∈ S, (f i, f' i) ∈ E) :
    (∏ i ∈ S, f i, ∏ i ∈ S, f' i) ∈ E := by
  classical
  induction S using Finset.induction_on with
  | empty => exact E.one_mem
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact pair_mul E (h i (Finset.mem_insert_self i S)) (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem pair_eval {τ : Type*} {s : ℂ →+* A} {s' : ℂ →+* A'} {f : τ → A} {f' : τ → A'} (hs : ∀ c, (s c, s' c) ∈ E)
    (hf : ∀ t, (f t, f' t) ∈ E) (P : MvPolynomial τ ℂ) : (MvPolynomial.eval₂ s f P, MvPolynomial.eval₂ s' f' P) ∈ E := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
    exact hs c
  | add P Q hP hQ =>
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add]
    exact pair_add E hP hQ
  | mul_X P t hP =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
    exact pair_mul E hP (hf t)

end Pairs

/-- A relation between arrays which the rules keep up to the node `p`. Source: `04-calculus.tex:245–402`. -/
structure Kept (ρ : ArrayRules m q R) (ρ' : ArrayRules m q R') (p : ℕ)
    (E : Subring (CoefficientArray m R × CoefficientArray m R')) : Prop where
  seeds : ρ.seeds = ρ'.seeds
  const : ∀ c, (ρ.const c, ρ'.const c) ∈ E
  deriv : ∀ i X X', (X, X') ∈ E → (ρ.D i X, ρ'.D i X') ∈ E
  slice : ∀ (j : Fin m) a X X', j.val < p → (X, X') ∈ E → (headSlice j a X, headSlice j a X') ∈ E
  equation : ∀ i, (ρ.equation i, ρ'.equation i) ∈ E
  inverse : ∀ (j : Fin m) r l, j.val < p → (ρ.inverse j r l, ρ'.inverse j r l) ∈ E

namespace Kept

variable {ρ : ArrayRules m q R} {ρ' : ArrayRules m q R'} {p : ℕ}
  {E : Subring (CoefficientArray m R × CoefficientArray m R')} (K : Kept ρ ρ' p E)
include K

theorem jet (w : List (Fin q)) {X X'} (h : (X, X') ∈ E) : (ρ.jet w X, ρ'.jet w X') ∈ E := by
  induction w with
  | nil => exact h
  | cons i w ih => exact K.deriv i _ _ ih

theorem atom {j : Fin m} (hj : j.val < p) (t : OwningTaylorAtom q) : (ρ.atom j t, ρ'.atom j t) ∈ E := by
  cases t with
  | inverse r l => exact K.inverse j r l hj
  | tensor a h color r =>
    by_cases z : a = 0 ∧ h = 0
    · rw [ρ.atom_constant j z, ρ'.atom_constant j z]
      exact E.zero_mem
    · rw [ρ.atom_tensor j z, ρ'.atom_tensor j z]
      exact pair_mul E (K.const _) (K.jet _ (K.slice j a _ _ hj (K.equation r)))

theorem correction {j : Fin m} (hj : j.val < p) (g : ℝ) (r : Fin q) :
    (ρ.correction j g r, ρ'.correction j g r) ∈ E := by
  unfold ArrayRules.correction
  rw [← K.seeds]
  exact pair_eval E K.const (fun t => K.atom hj t) _

theorem collision {j : Fin m} (hj : j.val < p) {X X'} (h : (X, X') ∈ E) (c : Collision) :
    (ρ.collision j X c, ρ'.collision j X' c) ∈ E :=
  pair_sum E _ fun color _ => pair_mul E (pair_mul E (K.const _) (K.jet _ (K.slice j _ _ _ hj h)))
    (pair_prod E _ fun t _ => K.correction hj _ _)

theorem step {j : Fin m} (hj : j.val < p) (a : ℝ) {X X'} (h : (X, X') ∈ E) : (ρ.step j a X, ρ'.step j a X') ∈ E := by
  have fin (M : ℝ) : ((heads j X ∪ heads j X') ∩ Iic M).Finite := by
    rw [union_inter_distrib_right]
    exact (heads_finite j X M).union (heads_finite j X' M)
  rw [ρ.step_eq j a X fin subset_union_left, ρ'.step_eq j a X' fin subset_union_right, ← K.seeds]
  exact pair_sum E _ fun c _ => K.collision hj h c

/-- The whole recursion keeps the relation. Source: `04-calculus.tex:1086–1105`. -/
theorem run (ν : Space m) (s n : ℕ) (le : s + n ≤ p) {X X'} (h : (X, X') ∈ E) : (ρ.run ν s n X, ρ'.run ν s n X') ∈ E := by
  induction n generalizing s X X' with
  | zero => exact h
  | succ n ih =>
    change (ρ.run ν (s + 1) n _, ρ'.run ν (s + 1) n _) ∈ E
    refine ih (s + 1) (by omega) ?_
    split_ifs with hs
    · exact K.step (j := ⟨s, hs⟩) (by change s < p; omega) _ h
    · exact h

end Kept

end Relation

#print axioms ArrayRules.run
#print axioms Kept.run

end Hilbert16.CleanRoom.Series
