import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.CleanRoom.Calculus.ArrayExpansion
import Hilbert16.CleanRoom.Calculus.ArrayExpansionRules
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The inverse of an expanded array

Let a nonnegative array at depth `p` with invertible leading coefficient expand in a nonnegative array at depth
`p + 1`. If both have inverses up to every order, the inverse at depth `p` expands in the inverse at depth `p + 1`. The
proof is by induction on the exponent: the terms of the product with a smaller exponent of the inverse expand, and the
remaining term is the leading coefficient times the coefficient in question.
Source: `04-calculus.tex:291–313,1018–1049`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m : ℕ} {A : Type*} [CommRing A] {Q : ScaleRing A} {p : Fin m}

/-- The inverse of an expanded array expands. Source: `04-calculus.tex:291–313,1018–1049`. -/
theorem Expands.inverse {d d' e e' : CoefficientArray m A} (E : Expands Q p d d')
    (pos : ∀ ν, d.coeff ν ≠ 0 → 0 ≤ ν) (pos' : ∀ ν, d'.coeff ν ≠ 0 → 0 ≤ ν)
    (outer : Depth p.val e) (inner : Depth (p.val + 1) e') (bounded : ∀ μ, e'.coeff μ ∈ Q.order 0)
    (left : ∀ ν, (d * e - 1).coeff ν ∈ Q.null) (right : ∀ ν, (d' * e' - 1).coeff ν ∈ Q.null)
    {v : A} (hv : v ∈ Q.order 0) (hinv : v * d.coeff 0 - 1 ∈ Q.null) (hproj : ∀ ν, v * d.coeff 0 * e.coeff ν = e.coeff ν) :
    Expands Q p e e' := by
  classical
  let P (ν : FlagExponent m) : Prop := ∀ B, ∃ G : Finset ℝ, (∀ a < B, e'.coeff (ν + unit p a) ≠ 0 → a ∈ G) ∧
    e.coeff ν - ∑ a ∈ G, Q.symbol a * e'.coeff (ν + unit p a) ∈ Q.order B
  suffices main : ∀ ν, cut p.val ν = ν → P ν from Expands.of_finite outer inner bounded main
  let T : Set (FlagExponent m) := Function.support e.coeff ∪ cut p.val '' Function.support e'.coeff
  have wf : T.IsWF := (e.prefixLeftFinite.isPWO.union
    (e'.prefixLeftFinite.isPWO.image_of_monotone (cut_monotone p.val))).isWF
  have outside (ν : FlagExponent m) (hν : cut p.val ν = ν) (out : ν ∉ T) : P ν := by
    intro B
    have zero (a : ℝ) : e'.coeff (ν + unit p a) = 0 := by
      by_contra nz
      refine out (Or.inr ⟨_, nz, ?_⟩)
      rw [cut_add, hν, cut_unit_ge le_rfl, add_zero]
    have zero' : e.coeff ν = 0 := by
      by_contra nz
      exact out (Or.inl nz)
    refine ⟨∅, fun a _ nz => (nz (zero a)).elim, ?_⟩
    rw [zero', Finset.sum_empty, sub_zero]
    exact (Q.order B).zero_mem
  intro ν hν
  by_cases hT : ν ∈ T
  swap
  · exact outside ν hν hT
  refine wf.induction (P := fun ν => cut p.val ν = ν → P ν) hT ?_ hν
  clear hT hν ν
  intro ν _ ih hν
  have smaller (β : FlagExponent m) (hβ : cut p.val β = β) (lt : β < ν) : P β := by
    by_cases h : β ∈ T
    · exact ih β h lt hβ
    · exact outside β hβ h
  -- the smaller part of the inverses
  let s := part {β | β < ν} e
  let s' := part {β | cut p.val β < ν} e'
  have small : Expands Q p s s' := by
    refine Expands.of_finite (fun β hβ => ?_) (fun β hβ => ?_) (fun β => ?_) fun β hβ B => ?_
    · by_cases h : β ∈ {β | β < ν}
      · rw [show s.coeff β = _ from part_of_mem e h] at hβ
        exact outer β hβ
      · exact (hβ (part_of_notMem e h)).elim
    · by_cases h : β ∈ {β | cut p.val β < ν}
      · rw [show s'.coeff β = _ from part_of_mem e' h] at hβ
        exact inner β hβ
      · exact (hβ (part_of_notMem e' h)).elim
    · by_cases h : β ∈ {β | cut p.val β < ν}
      · rw [show s'.coeff β = _ from part_of_mem e' h]
        exact bounded β
      · rw [show s'.coeff β = _ from part_of_notMem e' h]
        exact (Q.order 0).zero_mem
    · have same (a : ℝ) : cut p.val (β + unit p a) = β := by rw [cut_add, hβ, cut_unit_ge le_rfl, add_zero]
      by_cases h : β < ν
      · have eq (a : ℝ) : s'.coeff (β + unit p a) = e'.coeff (β + unit p a) :=
          part_of_mem e' (by rw [mem_ofPred_eq, same]; exact h)
        obtain ⟨G, all, near⟩ := smaller β hβ h B
        refine ⟨G, fun a lt nz => all a lt (by rwa [eq] at nz), ?_⟩
        rw [show s.coeff β = _ from part_of_mem e h, Finset.sum_congr rfl fun a _ => by rw [eq]]
        exact near
      · have eq (a : ℝ) : s'.coeff (β + unit p a) = 0 := part_of_notMem e' (by rw [mem_ofPred_eq, same]; exact h)
        refine ⟨∅, fun a _ nz => (nz (eq a)).elim, ?_⟩
        rw [show s.coeff β = 0 from part_of_notMem e h, Finset.sum_empty, sub_zero]
        exact (Q.order B).zero_mem
  intro B
  let G : Finset ℝ := (fiber_finite e' p ν B).toFinset
  have all (a : ℝ) (lt : a < B) (nz : e'.coeff (ν + unit p a) ≠ 0) : a ∈ G := (Set.Finite.mem_toFinset _).mpr ⟨lt, nz⟩
  refine ⟨G, all, ?_⟩
  let y : A := ∑ a ∈ G, Q.symbol a * e'.coeff (ν + unit p a)
  let l : CoefficientArray m A := ∑ a ∈ G, monomial (ν + unit p a) (e'.coeff (ν + unit p a))
  have line : Expands Q p (monomial ν y) l := line_expands hν G fun a => bounded _
  -- the product with the smaller part and with the line
  have total := E.mul (small.add line)
  have one : Expands Q p (1 : CoefficientArray m A) 1 := by
    have := const_expands (Q := Q) (p := p) Q.one_mem
    rwa [_root_.map_one] at this
  have e1 : (d * s).coeff ν = (d * e).coeff ν - d.coeff 0 * e.coeff ν := by
    have h : (d * (e - s)).coeff ν = d.coeff 0 * (e - s).coeff ν := by
      refine coeff_mul_one d (e - s) (zero_add ν) fun α β sum hα hβ => ?_
      have ge : ν ≤ β := by
        by_contra lt
        refine hβ ?_
        rw [coeff_sub, show s.coeff β = _ from part_of_mem e (not_le.mp lt), sub_self]
      have le : β ≤ ν := by
        rw [← sum]
        exact le_add_of_nonneg_left (pos α hα)
      obtain rfl := le_antisymm ge le
      exact ⟨by simpa using sum, rfl⟩
    rw [coeff_sub, show s.coeff ν = 0 from part_of_notMem e (lt_irrefl ν), sub_zero, mul_sub, coeff_sub] at h
    rw [← h]
    ring
  have e2 : (d * monomial ν y).coeff ν = d.coeff 0 * y := by
    rw [coeff_mul_one d (monomial ν y) (zero_add ν) fun α β sum hα hβ => ?_, monomial_self]
    have : β = ν := by
      by_contra ne
      exact hβ (monomial_ne _ ne)
    subst this
    exact ⟨by simpa using sum, rfl⟩
  have e3 (g : ℝ) (lt : g < B) : (d' * (s' + l)).coeff (ν + unit p g) = (d' * e').coeff (ν + unit p g) := by
    rw [← sub_eq_zero, ← coeff_sub, ← mul_sub]
    refine coeff_mul_absent _ _ _ fun α β sum => ?_
    by_cases hα : d'.coeff α = 0
    · exact Or.inl hα
    right
    have nonneg : 0 ≤ cut p.val α := by
      rw [← cut_zero p.val]
      exact cut_monotone p.val (pos' α hα)
    have parts : cut p.val α + cut p.val β = ν := by
      rw [← cut_add, sum, cut_add, hν, cut_unit_ge le_rfl, add_zero]
    have le : cut p.val β ≤ ν := by
      rw [← parts]
      exact le_add_of_nonneg_left nonneg
    rw [coeff_sub, CoefficientArray.coeff_add, Pi.add_apply]
    rcases le.lt_or_eq with less | equal
    · have h : l.coeff β = 0 := by
        by_contra nz
        obtain ⟨a, _, rfl⟩ := line_coeff_ne nz
        rw [cut_add, hν, cut_unit_ge le_rfl, add_zero] at less
        exact lt_irrefl _ less
      rw [h, show s'.coeff β = _ from part_of_mem e' less, add_zero, sub_self]
    · rw [show s'.coeff β = 0 from part_of_notMem e' (by rw [mem_ofPred_eq, equal]; exact lt_irrefl ν), zero_add]
      have zero : cut p.val α = 0 := by
        rw [equal] at parts
        simpa using parts
      have splitα := cut_split p (E.inner α hα)
      rw [zero, zero_add] at splitα
      have nonnegα := coordinate_nonneg (pos' α hα) zero
      have eβ : β = ν + unit p (g - exponentCoordinates m α p) := by
        rw [← splitα] at sum
        rw [sub_eq_add_neg, unit_add, ← add_assoc, ← sum, add_comm (unit p _) β, add_assoc, ← unit_add, add_neg_cancel,
          unit_zero, add_zero]
      rw [eβ, line_coeff ν G fun a => e'.coeff (ν + unit p a)]
      split_ifs with h
      · exact sub_self _
      · have : e'.coeff (ν + unit p (g - exponentCoordinates m α p)) = 0 := by
          by_contra nz
          exact h (all _ (by linarith) nz)
        rw [this, sub_zero]
  obtain ⟨H, h1, h2⟩ := ((total.series ν hν B).and (one.series ν hν B)).exists
  have h3 : ∑ g ∈ H, Q.symbol g * (d' * (s' + l)).coeff (ν + unit p g) -
      ∑ g ∈ H, Q.symbol g * (1 : CoefficientArray m A).coeff (ν + unit p g) ∈ Q.order B := by
    rw [← Finset.sum_sub_distrib]
    refine (Q.order B).sum_mem fun g _ => ?_
    rw [← mul_sub]
    by_cases lt : g < B
    · rw [e3 g lt, ← coeff_sub, mul_comm]
      exact Q.mem_null.mp (Q.null_mul (right _) (Q.symbol_mem g)) B
    · exact Q.symbol_mul_mem_of_le ((Q.order 0).sub_mem (total.bounded _) (one.bounded _)) (not_lt.mp lt)
  have h4 := Q.mem_null.mp (left ν) B
  have near : d.coeff 0 * (e.coeff ν - y) ∈ Q.order B := by
    have := (Q.order B).sub_mem ((Q.order B).add_mem h4 h2) ((Q.order B).add_mem h1 h3)
    convert this using 1
    rw [mul_add, CoefficientArray.coeff_add, Pi.add_apply, e1, e2, coeff_sub]
    ring
  obtain ⟨M, hM⟩ := Q.sum_order G (c := fun a => e'.coeff (ν + unit p a)) fun a => bounded _
  have := (Q.order B).add_mem (Q.zero_mul_mem hv near) (Q.mem_null.mp (Q.null_mul hinv hM) B)
  convert this using 1
  change e.coeff ν - y = v * (d.coeff 0 * (e.coeff ν - y)) + (v * d.coeff 0 - 1) * y
  linear_combination -hproj ν

#print axioms Expands.inverse

end Hilbert16.CleanRoom.Series
