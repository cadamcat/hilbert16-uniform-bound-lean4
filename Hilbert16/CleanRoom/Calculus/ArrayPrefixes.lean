import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.FormalChildren
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-! # Prefixes of exponents and parts of arrays

An exponent is cut at a depth by setting its later coordinates to zero. The cut is additive and monotone. An array has
a depth when its exponents are cut there. Products are read at one exponent when their factors meet it once.
Source: `04-calculus.tex:101–158,245–277`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m : ℕ}

theorem coordinates_ext {μ ν : FlagExponent m} (h : ∀ l, exponentCoordinates m μ l = exponentCoordinates m ν l) : μ = ν :=
  (exponentCoordinateEquiv m).symm.injective (funext h)

theorem coordinates_add (μ ν : FlagExponent m) (l : Fin m) :
    exponentCoordinates m (μ + ν) l = exponentCoordinates m μ l + exponentCoordinates m ν l :=
  congrFun (Hilbert16.OwningSymbols.exponentCoordinates_add_exact μ ν) l

theorem coordinates_zero (l : Fin m) : exponentCoordinates m (0 : FlagExponent m) l = 0 := by
  rw [← exponentOfCoordinates_zero, exponentCoordinates_ofCoordinates]
  rfl

/-- The exponent with zero coordinates from the depth `p` on. -/
def cut (p : ℕ) (ν : FlagExponent m) : FlagExponent m :=
  exponentOfCoordinates m fun l => if l.val < p then exponentCoordinates m ν l else 0

theorem cut_coordinates (p : ℕ) (ν : FlagExponent m) (l : Fin m) :
    exponentCoordinates m (cut p ν) l = if l.val < p then exponentCoordinates m ν l else 0 := by
  rw [cut, exponentCoordinates_ofCoordinates]

/-- The exponent `a` at the node `p`. -/
def unit (p : Fin m) (a : ℝ) : FlagExponent m := exponentOfCoordinates m (Pi.single p a)

theorem unit_coordinates (p : Fin m) (a : ℝ) (l : Fin m) :
    exponentCoordinates m (unit p a) l = if l = p then a else 0 := by
  rw [unit, exponentCoordinates_ofCoordinates, Pi.single_apply]

theorem cut_add (p : ℕ) (μ ν : FlagExponent m) : cut p (μ + ν) = cut p μ + cut p ν :=
  coordinates_ext fun l => by
    simp only [coordinates_add, cut_coordinates]
    split_ifs <;> simp

theorem cut_zero (p : ℕ) : cut p (0 : FlagExponent m) = 0 :=
  coordinates_ext fun l => by simp only [cut_coordinates, coordinates_zero, ite_self]

theorem cut_cut (p : ℕ) (ν : FlagExponent m) : cut p (cut p ν) = cut p ν :=
  coordinates_ext fun l => by
    simp only [cut_coordinates]
    split_ifs <;> rfl

theorem cut_unit_ge {p : Fin m} {n : ℕ} (h : n ≤ p.val) (a : ℝ) : cut n (unit p a) = 0 :=
  coordinates_ext fun l => by
    simp only [cut_coordinates, unit_coordinates, coordinates_zero]
    split_ifs with h1 h2
    · subst h2
      omega
    · rfl
    · rfl

theorem cut_unit_lt {p : Fin m} {n : ℕ} (h : p.val < n) (a : ℝ) : cut n (unit p a) = unit p a :=
  coordinates_ext fun l => by
    simp only [cut_coordinates, unit_coordinates]
    split_ifs with h1 h2
    · rfl
    · rfl
    · subst_vars
      omega
    · rfl

theorem unit_add (p : Fin m) (a b : ℝ) : unit p (a + b) = unit p a + unit p b :=
  coordinates_ext fun l => by
    simp only [coordinates_add, unit_coordinates]
    split_ifs <;> simp

theorem unit_zero (p : Fin m) : unit p 0 = 0 :=
  coordinates_ext fun l => by simp only [unit_coordinates, coordinates_zero, ite_self]

/-- An exponent of depth `p + 1` is its part of depth `p` and its coordinate at the node `p`. -/
theorem cut_split (p : Fin m) {ν : FlagExponent m} (h : cut (p.val + 1) ν = ν) :
    cut p.val ν + unit p (exponentCoordinates m ν p) = ν := by
  refine coordinates_ext fun l => ?_
  simp only [coordinates_add, cut_coordinates, unit_coordinates]
  by_cases e : l = p
  · subst e
    simp
  · by_cases lt : l.val < p.val
    · simp [lt, e]
    · have := congrArg (fun μ => exponentCoordinates m μ l) h
      simp only [cut_coordinates] at this
      have ne : l.val ≠ p.val := fun h => e (Fin.ext h)
      rw [ite_eq_right (by omega)] at this
      simp [lt, e, this]

theorem cut_of_cut_succ {p : ℕ} {ν : FlagExponent m} (h : cut p ν = ν) : cut (p + 1) ν = ν := by
  refine coordinates_ext fun l => ?_
  have := congrArg (fun μ => exponentCoordinates m μ l) h
  simp only [cut_coordinates] at this ⊢
  split_ifs with h1
  · rfl
  · rw [ite_eq_right (by omega)] at this
    exact this

theorem coordinate_of_cut {p : ℕ} {ν : FlagExponent m} (h : cut p ν = ν) {l : Fin m} (hl : p ≤ l.val) :
    exponentCoordinates m ν l = 0 := by
  rw [← h, cut_coordinates, ite_eq_right (by omega)]

theorem unit_injective (p : Fin m) : Function.Injective (unit p) := fun a b h => by
  have := congrArg (fun μ => exponentCoordinates m μ p) h
  simpa only [unit_coordinates, ite_true] using this

/-- The first coordinate where two exponents differ. -/
theorem first_difference {μ ν : FlagExponent m} (h : μ < ν) : ∃ j : Fin m,
    (∀ i < j, exponentCoordinates m μ i = exponentCoordinates m ν i) ∧
      exponentCoordinates m μ j < exponentCoordinates m ν j := by
  classical
  have some : ∃ n, ∃ hn : n < m, exponentCoordinates m μ ⟨n, hn⟩ ≠ exponentCoordinates m ν ⟨n, hn⟩ := by
    by_contra none
    push_neg at none
    exact h.ne (coordinates_ext fun l => none l l.isLt)
  obtain ⟨lt, ne⟩ := Nat.find_spec some
  have before (i : Fin m) (hi : i.val < Nat.find some) : exponentCoordinates m μ i = exponentCoordinates m ν i := by
    by_contra out
    exact Nat.find_min some hi ⟨i.isLt, out⟩
  refine ⟨⟨_, lt⟩, fun i hi => before i hi, lt_of_le_of_ne (not_lt.mp fun gt => ?_) ne⟩
  have := exponentOfCoordinates_lt_of_first_difference (exponentCoordinates m ν) (exponentCoordinates m μ) ⟨_, lt⟩
    (fun i hi => (before i hi).symm) gt
  simp only [exponentOfCoordinates_coordinates] at this
  exact lt_asymm h this

theorem lt_of_first_difference {μ ν : FlagExponent m} (j : Fin m)
    (h : ∀ i < j, exponentCoordinates m μ i = exponentCoordinates m ν i)
    (lt : exponentCoordinates m μ j < exponentCoordinates m ν j) : μ < ν := by
  have := exponentOfCoordinates_lt_of_first_difference _ _ j h lt
  simpa only [exponentOfCoordinates_coordinates] using this

theorem cut_monotone (p : ℕ) : Monotone (cut (m := m) p) := by
  intro μ ν h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  obtain ⟨j, before, lt⟩ := first_difference h
  by_cases hj : j.val < p
  · refine (lt_of_first_difference j (fun i hi => ?_) ?_).le
    · simp only [cut_coordinates]
      rw [before i hi]
    · simpa only [cut_coordinates, ite_eq_left hj] using lt
  · refine le_of_eq (coordinates_ext fun l => ?_)
    simp only [cut_coordinates]
    split_ifs with hl
    · exact before l (Fin.lt_def.mpr (by omega))
    · rfl

theorem unit_nonneg {p : Fin m} {a : ℝ} (h : 0 ≤ unit p a) : 0 ≤ a := by
  by_contra neg
  refine absurd h (not_le.mpr (lt_of_first_difference p (fun i hi => ?_) ?_))
  · rw [unit_coordinates, coordinates_zero, ite_eq_right hi.ne]
  · rw [unit_coordinates, coordinates_zero, ite_eq_left rfl]
    exact not_le.mp neg

/-- The coordinate at the first node of a nonnegative exponent with zero part before it. -/
theorem coordinate_nonneg {p : Fin m} {ν : FlagExponent m} (h : 0 ≤ ν) (before : cut p.val ν = 0) :
    0 ≤ exponentCoordinates m ν p := by
  by_contra neg
  refine absurd h (not_le.mpr (lt_of_first_difference p (fun i hi => ?_) ?_))
  · have := congrArg (fun μ => exponentCoordinates m μ i) before
    simpa only [cut_coordinates, ite_eq_left (show i.val < p.val from hi)] using this
  · rw [coordinates_zero]
    exact not_le.mp neg

section Arrays

variable {A : Type*} [CommRing A]

theorem coeff_sum {ι : Type*} (S : Finset ι) (X : ι → CoefficientArray m A) (ν : FlagExponent m) :
    (∑ i ∈ S, X i).coeff ν = ∑ i ∈ S, (X i).coeff ν := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, CoefficientArray.coeff_add, Pi.add_apply, ih]

theorem coeff_sub (X Y : CoefficientArray m A) (ν : FlagExponent m) : (X - Y).coeff ν = X.coeff ν - Y.coeff ν := by
  rw [sub_eq_add_neg, CoefficientArray.coeff_add, CoefficientArray.coeff_neg, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]

/-- A coefficient of a product vanishes when no two factors meet it. -/
theorem coeff_mul_absent (X Y : CoefficientArray m A) (ν : FlagExponent m)
    (h : ∀ α β, α + β = ν → X.coeff α = 0 ∨ Y.coeff β = 0) : (X * Y).coeff ν = 0 := by
  rw [CoefficientArray.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rcases h p.1 p.2 (Finset.mem_antidiagonal.mp hp).2.2 with h | h <;> simp [h]

/-- Two factors which meet an exponent give a nonzero coefficient only where they are nonzero. -/
theorem coeff_mul_ne {X Y : CoefficientArray m A} {ν : FlagExponent m} (h : (X * Y).coeff ν ≠ 0) :
    ∃ α β, α + β = ν ∧ X.coeff α ≠ 0 ∧ Y.coeff β ≠ 0 := by
  by_contra none
  push_neg at none
  refine h (coeff_mul_absent X Y ν fun α β e => ?_)
  by_cases hx : X.coeff α = 0
  · exact Or.inl hx
  · exact Or.inr (none α β e hx)

/-- A coefficient of a product is read on every finite set of pairs which holds the pairs of nonzero factors. -/
theorem coeff_mul_on (X Y : CoefficientArray m A) (ν : FlagExponent m) (S : Finset (FlagExponent m × FlagExponent m))
    (sum : ∀ p ∈ S, p.1 + p.2 = ν) (all : ∀ α β, α + β = ν → X.coeff α ≠ 0 → Y.coeff β ≠ 0 → (α, β) ∈ S) :
    (X * Y).coeff ν = ∑ p ∈ S, X.coeff p.1 * Y.coeff p.2 := by
  rw [CoefficientArray.coeff_mul]
  refine Finset.sum_subset (fun p hp => ?_) fun p hp out => ?_
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.mp hp
    exact all p.1 p.2 h3 h1 h2
  · by_cases hx : X.coeff p.1 = 0
    · rw [hx, zero_mul]
    by_cases hy : Y.coeff p.2 = 0
    · rw [hy, mul_zero]
    exact (out (Finset.mem_antidiagonal.mpr ⟨hx, hy, sum p hp⟩)).elim

/-- A coefficient of a product with one pair of factors. -/
theorem coeff_mul_one (X Y : CoefficientArray m A) {ν α β : FlagExponent m} (e : α + β = ν)
    (only : ∀ α' β', α' + β' = ν → X.coeff α' ≠ 0 → Y.coeff β' ≠ 0 → α' = α ∧ β' = β) :
    (X * Y).coeff ν = X.coeff α * Y.coeff β := by
  rw [coeff_mul_on X Y ν {(α, β)} (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact e) fun α' β' e' hx hy => by
    obtain ⟨rfl, rfl⟩ := only α' β' e' hx hy
    exact Finset.mem_singleton_self _]
  exact Finset.sum_singleton _ _

theorem coeff_const_mul (c : A) (X : CoefficientArray m A) (ν : FlagExponent m) :
    (CoefficientArray.constantHom m A c * X).coeff ν = c * X.coeff ν := by
  change (CoefficientArray.constantHom m A c * X).toHahnSeries.coeff ν = _
  rw [CoefficientArray.toHahnSeries_mul]
  have e : (CoefficientArray.constantHom m A c).toHahnSeries = HahnSeries.single 0 c := by
    refine HahnSeries.ext (funext fun g => ?_)
    change (CoefficientArray.constantHom m A c).coeff g = _
    rw [CoefficientArray.coeff_constantHom, HahnSeries.coeff_single]
    split_ifs <;> rfl
  rw [e]
  exact HahnSeries.coeff_single_zero_mul

/-- The exponents of an array are cut at the depth `p`. -/
def Depth (p : ℕ) (X : CoefficientArray m A) : Prop := ∀ ν, X.coeff ν ≠ 0 → cut p ν = ν

/-- The part of an array on a set of exponents. -/
def part (P : Set (FlagExponent m)) (X : CoefficientArray m A) : CoefficientArray m A where
  coeff ν := open Classical in if ν ∈ P then X.coeff ν else 0
  prefixLeftFinite := X.prefixLeftFinite.mono fun ν hν h => hν (by
    beta_reduce
    rw [h, ite_self])

theorem part_of_mem {P : Set (FlagExponent m)} (X : CoefficientArray m A) {ν : FlagExponent m} (h : ν ∈ P) :
    (part P X).coeff ν = X.coeff ν := by
  classical
  exact ite_eq_left h

theorem part_of_notMem {P : Set (FlagExponent m)} (X : CoefficientArray m A) {ν : FlagExponent m} (h : ν ∉ P) :
    (part P X).coeff ν = 0 := by
  classical
  exact ite_eq_right h

/-- The array with one coefficient. -/
def monomial (μ : FlagExponent m) (r : A) : CoefficientArray m A where
  coeff ν := open Classical in if ν = μ then r else 0
  prefixLeftFinite := (PrefixLeftFinite.of_finite (Set.finite_singleton μ)).mono fun ν hν => by
    by_contra h
    exact hν (ite_eq_right h)

open Classical in
theorem monomial_coeff (μ : FlagExponent m) (r : A) (ν : FlagExponent m) :
    (monomial μ r).coeff ν = if ν = μ then r else 0 := rfl

theorem monomial_self (μ : FlagExponent m) (r : A) : (monomial μ r).coeff μ = r := by
  classical
  exact ite_eq_left rfl

theorem monomial_ne {μ ν : FlagExponent m} (r : A) (h : ν ≠ μ) : (monomial μ r).coeff ν = 0 := by
  classical
  exact ite_eq_right h

theorem monomial_zero_eq (r : A) : monomial (0 : FlagExponent m) r = CoefficientArray.constantHom m A r :=
  CoefficientArray.ext (funext fun ν => by
    classical
    rw [monomial_coeff, CoefficientArray.coeff_constantHom])

/-- The exponents of an array at the node `p` over a fixed exponent, below a budget. -/
theorem fiber_finite (X : CoefficientArray m A) (p : Fin m) (ν : FlagExponent m) (B : ℝ) :
    {a : ℝ | a < B ∧ X.coeff (ν + unit p a) ≠ 0}.Finite := by
  let c := exponentCoordinates m ν p
  have fin := Calculation.finite_children X.prefixLeftFinite p (PacketLabel.takePrefix (exponentCoordinates m ν) p) (c + B)
  refine (fin.preimage (f := fun a => c + a) fun a _ b _ h => add_left_cancel h).subset fun a ha => ⟨?_, ?_⟩
  · refine ⟨exponentCoordinates m (ν + unit p a), ?_, ?_, ?_⟩
    · rw [exponentOfCoordinates_coordinates]
      exact ha.2
    · funext l
      change exponentCoordinates m (ν + unit p a) ⟨l.val, l.isLt.trans p.isLt⟩ = exponentCoordinates m ν ⟨l.val, l.isLt.trans p.isLt⟩
      rw [coordinates_add, unit_coordinates, ite_eq_right fun h => absurd (congrArg Fin.val h) l.isLt.ne, add_zero]
    · rw [coordinates_add, unit_coordinates, ite_eq_left rfl]
  · exact (add_le_add_iff_left c).mpr ha.1.le

theorem headSlice_apply (j : Fin m) (a : ℝ) (X : CoefficientArray m A) (ν : FlagExponent m) [Decidable (cut (j.val + 1) ν = 0)] :
    (headSlice j a X).coeff ν = if cut (j.val + 1) ν = 0 then X.coeff (ν + unit j a) else 0 := by
  classical
  conv_lhs => rw [← exponentOfCoordinates_coordinates m ν]
  rw [headSlice_coeff]
  have same : (∀ l : Fin m, l.val ≤ j.val → exponentCoordinates m ν l = 0) ↔ cut (j.val + 1) ν = 0 := by
    constructor
    · intro h
      refine coordinates_ext fun l => ?_
      rw [cut_coordinates, coordinates_zero]
      split_ifs with hl
      · exact h l (by omega)
      · rfl
    · intro h l hl
      have := congrArg (fun μ => exponentCoordinates m μ l) h
      simpa only [cut_coordinates, coordinates_zero, ite_eq_left (show l.val < j.val + 1 by omega)] using this
  by_cases h : cut (j.val + 1) ν = 0
  · rw [ite_eq_left h, ite_eq_left (same.mpr h)]
    refine congrArg X.coeff (coordinates_ext fun l => ?_)
    rw [exponentCoordinates_ofCoordinates, coordinates_add, unit_coordinates]
    by_cases e : l = j
    · subst e
      rw [Function.update_self, ite_eq_left rfl, same.mpr h l le_rfl, zero_add]
    · rw [Function.update_of_ne e, ite_eq_right e, add_zero]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (same.mp h')]

end Arrays

#print axioms cut_monotone
#print axioms headSlice_apply

end Hilbert16.CleanRoom.Series
