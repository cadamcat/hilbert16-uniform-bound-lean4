import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.CleanRoom.Calculus.ArrayExpansion
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The coefficient rules keep expansions

A derivation of a filtered ring acts on the current symbol by its logarithmic derivative. When this derivative expands
in an array which starts at the current node, the formal derivatives of an array and of its expansion are again an
expansion. The slices at earlier nodes keep expansions. When the leading coefficient of a nonnegative array is
invertible, its inverse expands in every inverse of the expansion.
Source: `04-calculus.tex:356–402,1018–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m : ℕ} {A : Type*} [CommRing A] {Q : ScaleRing A} {p : Fin m}

/-- The pairs of an array and its expansion. -/
def expansions (Q : ScaleRing A) (p : Fin m) : AddSubgroup (CoefficientArray m A × CoefficientArray m A) where
  carrier := {X | Expands Q p X.1 X.2}
  zero_mem' := zero_expands
  add_mem' h k := Expands.add h k
  neg_mem' h := Expands.neg h

theorem Expands.sum {ι : Type*} (S : Finset ι) {X X' : ι → CoefficientArray m A} (h : ∀ i ∈ S, Expands Q p (X i) (X' i)) :
    Expands Q p (∑ i ∈ S, X i) (∑ i ∈ S, X' i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact zero_expands
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem const_expands {c : A} (hc : c ∈ Q.order 0) :
    Expands Q p (CoefficientArray.constantHom m A c) (CoefficientArray.constantHom m A c) := by
  have := monomial_expands (Q := Q) (p := p) (cut_zero p.val) 0 hc
  rwa [Q.symbol_zero, one_mul, unit_zero, add_zero, monomial_zero_eq] at this

/-- A finite sum in the symbol at one exponent. -/
theorem line_expands {ν : FlagExponent m} (hν : cut p.val ν = ν) (G : Finset ℝ) {c : ℝ → A} (hc : ∀ a, c a ∈ Q.order 0) :
    Expands Q p (monomial ν (∑ a ∈ G, Q.symbol a * c a)) (∑ a ∈ G, monomial (ν + unit p a) (c a)) := by
  have := Expands.sum (Q := Q) (p := p) G fun a _ => monomial_expands hν a (hc a)
  convert this using 1
  refine CoefficientArray.ext (funext fun μ => ?_)
  rw [coeff_sum]
  by_cases e : μ = ν
  · rw [e, monomial_self]
    exact Finset.sum_congr rfl fun a _ => (monomial_self _ _).symm
  · rw [monomial_ne _ e]
    exact (Finset.sum_eq_zero fun a _ => monomial_ne _ e).symm

theorem line_coeff (ν : FlagExponent m) (G : Finset ℝ) (c : ℝ → A) (a : ℝ) [Decidable (a ∈ G)] :
    (∑ a ∈ G, monomial (ν + unit p a) (c a)).coeff (ν + unit p a) = if a ∈ G then c a else 0 := by
  classical
  rw [coeff_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single a (fun b _ ne => monomial_ne _ fun e => ne (unit_injective p (add_left_cancel e)).symm)
      fun out => (out h).elim, monomial_self]
  · refine Finset.sum_eq_zero fun b hb => monomial_ne _ fun e => ?_
    rw [unit_injective p (add_left_cancel e)] at h
    exact h hb

theorem line_coeff_ne {ν : FlagExponent m} {G : Finset ℝ} {c : ℝ → A} {μ : FlagExponent m}
    (h : (∑ a ∈ G, monomial (ν + unit p a) (c a)).coeff μ ≠ 0) : ∃ a ∈ G, μ = ν + unit p a := by
  rw [coeff_sum] at h
  obtain ⟨a, ha, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨a, ha, ?_⟩
  by_contra ne
  exact nz (monomial_ne _ ne)

/-! ### Derivatives -/

/-- A derivation of the filtered ring, with the logarithmic derivative of the symbol.
Source: `04-calculus.tex:356–402`. -/
structure ScaleDeriv (Q : ScaleRing A) where
  map : A → A
  map_zero : map 0 = 0
  rate : A
  order : ∀ {B x}, x ∈ Q.order B → map x ∈ Q.order B
  add : ∀ {B x y}, x ∈ Q.order B → y ∈ Q.order B → map (x + y) - (map x + map y) ∈ Q.null
  symbol : ∀ a {x}, x ∈ Q.order 0 → map (Q.symbol a * x) - Q.symbol a * (map x + Q.scalar a * rate * x) ∈ Q.null

theorem ScaleDeriv.sum (δ : ScaleDeriv Q) (G : Finset ℝ) {c : ℝ → A} (hc : ∀ a, c a ∈ Q.order 0) :
    δ.map (∑ a ∈ G, Q.symbol a * c a) - ∑ a ∈ G, Q.symbol a * (δ.map (c a) + Q.scalar a * δ.rate * c a) ∈ Q.null := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, δ.map_zero, sub_zero]
    exact Q.null.zero_mem
  | insert a G ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨M, hM⟩ := Q.sum_order G hc
    have h1 := δ.add (Q.anti (min_le_left a M) (Q.symbol_mul_mem (hc a))) (Q.anti (min_le_right a M) hM)
    have := Q.null.add_mem h1 (Q.null.add_mem (δ.symbol a (hc a)) ih)
    convert this using 1
    ring

theorem weight_coeff (j : Fin m) (X : CoefficientArray m A) (ν : FlagExponent m) :
    (weightArray Q.scalar j X).coeff ν = Q.scalar (exponentCoordinates m ν j) * X.coeff ν := rfl

/-- The derivative at the current node. Source: `04-calculus.tex:387–402`. -/
theorem Expands.deriv (δ : ScaleDeriv Q) {Y : CoefficientArray m A}
    (hY : Expands Q p (CoefficientArray.constantHom m A δ.rate) Y)
    (first : ∀ μ, Y.coeff μ ≠ 0 → cut p.val μ = 0 ∧ 0 ≤ exponentCoordinates m μ p)
    {X X' : CoefficientArray m A} (E : Expands Q p X X') :
    Expands Q p (mapArray δ.map δ.map_zero X) (mapArray δ.map δ.map_zero X' + weightArray Q.scalar p X' * Y) := by
  classical
  have weightInner : Depth (p.val + 1) (weightArray Q.scalar p X') := fun ν hν =>
    E.inner ν fun h => hν (by rw [weight_coeff, h, mul_zero])
  have weightBound (μ : FlagExponent m) : (weightArray Q.scalar p X').coeff μ ∈ Q.order 0 :=
    Q.mul_zero_mem (Q.scalar_mem _) (E.bounded μ)
  have mapBound (μ : FlagExponent m) : (mapArray δ.map δ.map_zero X').coeff μ ∈ Q.order 0 := δ.order (E.bounded μ)
  refine Expands.of_finite (fun ν hν => E.outer ν fun h => hν ?_) (fun ν hν => ?_) (fun μ => ?_) fun ν hν B => ?_
  · change δ.map (X.coeff ν) = 0
    rw [h, δ.map_zero]
  · by_cases h : (mapArray δ.map δ.map_zero X').coeff ν = 0
    · refine (weightInner.mul hY.inner) ν fun h' => hν ?_
      rw [CoefficientArray.coeff_add, Pi.add_apply, h, h', add_zero]
    · refine E.inner ν fun h' => h ?_
      change δ.map (X'.coeff ν) = 0
      rw [h', δ.map_zero]
  · rw [CoefficientArray.coeff_add]
    exact (Q.order 0).add_mem (mapBound μ) (coeff_mul_order weightBound hY.bounded μ)
  let c : ℝ → A := fun a => X'.coeff (ν + unit p a)
  have hc (a : ℝ) : c a ∈ Q.order 0 := E.bounded _
  let G₁ : Finset ℝ := (fiber_finite X' p ν B).toFinset
  have all (a : ℝ) (lt : a < B) (nz : c a ≠ 0) : a ∈ G₁ := (Set.Finite.mem_toFinset _).mpr ⟨lt, nz⟩
  -- the derivative of the finite sum
  obtain ⟨M, hM⟩ := E.has_order ν
  obtain ⟨N, hN⟩ := Q.sum_order G₁ hc
  have near := E.on hν all
  have s1 : δ.map (X.coeff ν) - (∑ a ∈ G₁, Q.symbol a * δ.map (c a) + (∑ a ∈ G₁, Q.symbol a * (Q.scalar a * c a)) * δ.rate) ∈
      Q.order B := by
    have h1 := δ.add (Q.anti (min_le_left B N) near) (Q.anti (min_le_right B N) hN)
    rw [sub_add_cancel] at h1
    have h2 := δ.order near
    have h3 := δ.sum G₁ hc
    have := (Q.order B).add_mem (Q.mem_null.mp h1 B) ((Q.order B).add_mem h2 (Q.mem_null.mp h3 B))
    convert this using 1
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun a _ => show Q.symbol a * (Q.scalar a * c a) * δ.rate =
      Q.symbol a * (Q.scalar a * δ.rate * c a) by ring]
    ring
  -- the logarithmic derivative times the weighted sum
  have line := line_expands (Q := Q) (p := p) hν G₁ (c := fun a => Q.scalar a * c a) fun a =>
    Q.mul_zero_mem (Q.scalar_mem _) (hc a)
  have product := line.mul hY
  have same (g : ℝ) (lt : g < B) : ((∑ a ∈ G₁, monomial (ν + unit p a) (Q.scalar a * c a)) * Y).coeff (ν + unit p g) =
      (weightArray Q.scalar p X' * Y).coeff (ν + unit p g) := by
    rw [← sub_eq_zero, ← coeff_sub, ← sub_mul]
    refine coeff_mul_absent _ _ _ fun α β e => ?_
    by_cases hβ : Y.coeff β = 0
    · exact Or.inr hβ
    left
    obtain ⟨before, nonneg⟩ := first β hβ
    have splitβ := cut_split p (hY.inner β hβ)
    rw [before, zero_add] at splitβ
    have eα : α = ν + unit p (g - exponentCoordinates m β p) := by
      rw [← splitβ] at e
      rw [sub_eq_add_neg, unit_add, ← add_assoc, ← e, add_assoc, ← unit_add, add_neg_cancel, unit_zero, add_zero]
    rw [eα, coeff_sub, line_coeff, weight_coeff, coordinates_add, coordinate_of_cut hν le_rfl, unit_coordinates,
      ite_eq_left rfl, zero_add, sub_eq_zero]
    split_ifs with h
    · rfl
    · have : c (g - exponentCoordinates m β p) = 0 := by
        by_contra nz
        exact h (all _ (by linarith) nz)
      change X'.coeff _ = 0 at this
      rw [this, mul_zero]
  obtain ⟨G, big, h⟩ := ((eventually_ge_atTop (G₁ ∪ (fiber_finite
    (mapArray δ.map δ.map_zero X' + weightArray Q.scalar p X' * Y) p ν B).toFinset)).and (product.series ν hν B)).exists
  refine ⟨G, fun a lt nz => big (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ⟨lt, nz⟩)), ?_⟩
  have s2 : (monomial ν (∑ a ∈ G₁, Q.symbol a * (Q.scalar a * c a)) * CoefficientArray.constantHom m A δ.rate).coeff ν =
      (∑ a ∈ G₁, Q.symbol a * (Q.scalar a * c a)) * δ.rate := by
    rw [mul_comm, coeff_const_mul, monomial_self, mul_comm]
  rw [s2] at h
  -- the terms beyond the budget
  have s3 : ∑ g ∈ G, Q.symbol g * ((∑ a ∈ G₁, monomial (ν + unit p a) (Q.scalar a * c a)) * Y).coeff (ν + unit p g) -
      ∑ g ∈ G, Q.symbol g * (weightArray Q.scalar p X' * Y).coeff (ν + unit p g) ∈ Q.order B := by
    rw [← Finset.sum_sub_distrib]
    refine (Q.order B).sum_mem fun g _ => ?_
    rw [← mul_sub]
    by_cases lt : g < B
    · rw [same g lt, sub_self, mul_zero]
      exact (Q.order B).zero_mem
    · exact Q.symbol_mul_mem_of_le ((Q.order 0).sub_mem (coeff_mul_order line.bounded hY.bounded _)
        (coeff_mul_order weightBound hY.bounded _)) (not_lt.mp lt)
  have s4 : ∑ a ∈ G₁, Q.symbol a * δ.map (c a) - ∑ a ∈ G, Q.symbol a * δ.map (c a) ∈ Q.order B := by
    have none (a : ℝ) (lt : a < B) (nz : δ.map (c a) ≠ 0) : a ∈ G₁ := all a lt fun h => nz (by rw [h, δ.map_zero])
    exact Q.sum_agree (fun a => δ.order (hc a)) (fun a => δ.order (hc a)) (fun _ _ => rfl) none
      fun a lt nz => big (Finset.mem_union_left _ (none a lt nz))
  have := (Q.order B).add_mem ((Q.order B).add_mem s1 h) ((Q.order B).add_mem s3 s4)
  convert this using 1
  simp only [CoefficientArray.coeff_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  change δ.map (X.coeff ν) - (∑ a ∈ G, Q.symbol a * δ.map (c a) + _) = _
  ring

/-- The weights at an earlier node. -/
theorem Expands.weight {j : Fin m} (hj : j.val < p.val) {X X' : CoefficientArray m A} (E : Expands Q p X X') :
    Expands Q p (weightArray Q.scalar j X) (weightArray Q.scalar j X') where
  outer ν hν := E.outer ν fun h => hν (by rw [weight_coeff, h, mul_zero])
  inner ν hν := E.inner ν fun h => hν (by rw [weight_coeff, h, mul_zero])
  bounded μ := Q.mul_zero_mem (Q.scalar_mem _) (E.bounded μ)
  series ν hν B := by
    filter_upwards [E.series ν hν B] with G h
    have := Q.zero_mul_mem (Q.scalar_mem (exponentCoordinates m ν j)) h
    convert this using 1
    rw [weight_coeff, mul_sub, Finset.mul_sum]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun a _ => ?_)
    rw [weight_coeff, coordinates_add, unit_coordinates, ite_eq_right fun h => absurd (congrArg Fin.val h) hj.ne, add_zero]
    ring

/-- The formal derivative of the coefficient rules. Source: `04-calculus.tex:387–402`. -/
theorem Expands.rule_deriv (δ : ScaleDeriv Q) {Y Y' : Fin m → CoefficientArray m A}
    (earlier : ∀ j : Fin m, j.val < p.val → Expands Q p (Y j) (Y' j))
    (hY : Expands Q p (CoefficientArray.constantHom m A δ.rate) (Y' p))
    (first : ∀ μ, (Y' p).coeff μ ≠ 0 → cut p.val μ = 0 ∧ 0 ≤ exponentCoordinates m μ p)
    {X X' : CoefficientArray m A} (E : Expands Q p X X') :
    Expands Q p (mapArray δ.map δ.map_zero X + ∑ j, weightArray Q.scalar j X * Y j)
      (mapArray δ.map δ.map_zero X' + ∑ j, weightArray Q.scalar j X' * Y' j) := by
  classical
  have none {n : ℕ} {Z : CoefficientArray m A} (hZ : Depth n Z) {j : Fin m} (hj : n ≤ j.val) : weightArray Q.scalar j Z = 0 := by
    refine CoefficientArray.ext (funext fun ν => ?_)
    rw [weight_coeff]
    by_cases h : Z.coeff ν = 0
    · rw [h, mul_zero]
      rfl
    · rw [coordinate_of_cut (hZ ν h) hj, Complex.ofReal_zero, _root_.map_zero, zero_mul]
      rfl
  have left : ∑ j, weightArray Q.scalar j X * Y j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < p.val), weightArray Q.scalar j X * Y j := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ out => ?_).symm
    rw [none E.outer (not_lt.mp fun h => out (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)), zero_mul]
  have right : ∑ j, weightArray Q.scalar j X' * Y' j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < p.val), weightArray Q.scalar j X' * Y' j +
        weightArray Q.scalar p X' * Y' p := by
    have sub : insert p (Finset.univ.filter (fun j : Fin m => j.val < p.val)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset sub fun j _ out => ?_, Finset.sum_insert (by simp), add_comm]
    have : p.val + 1 ≤ j.val := by
      by_contra h
      refine out ?_
      by_cases e : j = p
      · exact Finset.mem_insert.mpr (Or.inl e)
      · have : j.val ≠ p.val := fun h => e (Fin.ext h)
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
    rw [none E.inner this, zero_mul]
  have main := (Expands.deriv δ hY first E).add (Expands.sum (Finset.univ.filter fun j : Fin m => j.val < p.val) fun j hj =>
    (E.weight (Finset.mem_filter.mp hj).2).mul (earlier j (Finset.mem_filter.mp hj).2))
  rw [left, right]
  convert main using 1
  abel

/-- The slices at an earlier node. Source: `04-calculus.tex:1006–1017`. -/
theorem Expands.slice {j : Fin m} (hj : j.val < p.val) (a : ℝ) {X X' : CoefficientArray m A} (E : Expands Q p X X') :
    Expands Q p (headSlice j a X) (headSlice j a X') := by
  classical
  have deep {n : ℕ} (hn : j.val < n) {Z : CoefficientArray m A} (hZ : Depth n Z) : Depth n (headSlice j a Z) := by
    intro ν hν
    rw [headSlice_apply] at hν
    split_ifs at hν with h
    · have := hZ _ hν
      rw [cut_add, cut_unit_lt hn] at this
      exact add_right_cancel this
    · exact (hν rfl).elim
  refine ⟨deep hj E.outer, deep (Nat.lt_succ_of_lt hj) E.inner, fun μ => ?_, fun ν hν B => ?_⟩
  · rw [headSlice_apply]
    split_ifs
    · exact E.bounded _
    · exact (Q.order 0).zero_mem
  · have shift (g : ℝ) : cut (j.val + 1) (ν + unit p g) = cut (j.val + 1) ν := by rw [cut_add, cut_unit_ge hj, add_zero]
    by_cases h : cut (j.val + 1) ν = 0
    · have hν' : cut p.val (ν + unit j a) = ν + unit j a := by rw [cut_add, hν, cut_unit_lt hj]
      filter_upwards [E.series _ hν' B] with G hG
      convert hG using 1
      rw [headSlice_apply, ite_eq_left h]
      refine congrArg (_ - ·) (Finset.sum_congr rfl fun g _ => ?_)
      rw [headSlice_apply, shift, ite_eq_left h]
      congr 2
      abel
    · refine Eventually.of_forall fun G => ?_
      rw [headSlice_apply, ite_eq_right h, Finset.sum_eq_zero fun g _ => ?_, sub_zero]
      · exact (Q.order B).zero_mem
      · rw [headSlice_apply, shift, ite_eq_right h, mul_zero]

#print axioms Expands.rule_deriv
#print axioms Expands.slice

end Hilbert16.CleanRoom.Series
