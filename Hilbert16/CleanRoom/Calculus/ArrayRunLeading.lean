import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The first exponent of a re-expanded array

When all coefficients of an array below an exponent vanish, the same holds for its re-expansion, and the two have the
same coefficient at that exponent: the increments have positive exponents, so the first collision is the one without
increments. In particular the re-expansion of a nonnegative array is nonnegative and keeps the coefficient at zero.
Source: `04-calculus.tex:233–236,1033–1049,1068–1076,1086–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m q : ℕ} {R : Type*} [CommRing R] (ρ : ArrayRules m q R)

namespace ArrayRules

theorem letters_pos {S : PositiveImplicitSeeds 1} {l : List (FlagExponent 1)} (h : ∀ a ∈ l, a ∈ implicitPositiveClosure S) :
    0 ≤ (l.map ScaleRing.head).sum ∧ ((l.map ScaleRing.head).sum = 0 → l = []) := by
  induction l with
  | nil => exact ⟨le_rfl, fun _ => rfl⟩
  | cons a l ih =>
    obtain ⟨h1, _⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    have pos : 0 < ScaleRing.head a := closureValues_pos S (a := ScaleRing.head a) (by
      change owningExponent (ScaleRing.head a) ∈ implicitPositiveClosure S
      rw [ScaleRing.owningExponent_head']
      exact h a List.mem_cons_self)
    rw [List.map_cons, List.sum_cons]
    exact ⟨by linarith, fun e => by linarith⟩

theorem step_below {j : Fin m} {X : CoefficientArray m R} {a₀ : ℝ} (below : ∀ a < a₀, headSlice j a X = 0) {a : ℝ}
    (ha : a < a₀) : ρ.step j a X = 0 := by
  refine Finset.sum_eq_zero fun c hc => ?_
  obtain ⟨seed, letters, total⟩ := (mem_collisions _ _ _ _).mp hc
  have ge : a₀ ≤ (ofLex c.1).1 := by
    by_contra lt
    exact seed (below _ (not_le.mp lt))
  have := (letters_pos letters).1
  unfold Collision.total at total
  linarith

/-- The step at the first exponent is the slice. Source: `04-calculus.tex:1086–1093`. -/
theorem step_first {j : Fin m} {X : CoefficientArray m R} {a₀ : ℝ} (below : ∀ a < a₀, headSlice j a X = 0) :
    ρ.step j a₀ X = headSlice j a₀ X := by
  classical
  have fin (M : ℝ) : ((heads j X ∪ {a₀}) ∩ Iic M).Finite := by
    rw [union_inter_distrib_right]
    exact (heads_finite j X M).union ((Set.finite_singleton a₀).subset inter_subset_left)
  rw [ρ.step_eq j a₀ X fin subset_union_left]
  have only : collisions fin (ρ.seeds j) a₀ = {(owningExponent a₀, [])} := by
    ext c
    rw [mem_collisions, Finset.mem_singleton]
    constructor
    · rintro ⟨seed, letters, total⟩
      have ge : a₀ ≤ (ofLex c.1).1 := by
        rcases seed with h | h
        · by_contra lt
          exact h (below _ (not_le.mp lt))
        · exact (show (ofLex c.1).1 = a₀ from h).ge
      obtain ⟨h1, h2⟩ := letters_pos letters
      unfold Collision.total at total
      have e1 : (ofLex c.1).1 = a₀ := by linarith
      refine Prod.ext ?_ (h2 (by linarith))
      rw [← e1]
      exact (ScaleRing.owningExponent_head' c.1).symm
    · rintro rfl
      refine ⟨Or.inr rfl, fun a ha => (List.not_mem_nil ha).elim, ?_⟩
      change a₀ + (List.map ScaleRing.head []).sum = a₀
      rw [List.map_nil, List.sum_nil, add_zero]
  rw [only, Finset.sum_singleton, collision, ScaleRing.collisionWeight]
  change ∑ color : Fin 0 → Fin q, ρ.const (1 / ((0 : ℕ).factorial : ℂ)) * ρ.jet (List.ofFn color) (headSlice j a₀ X) *
    ∏ t : Fin 0, _ = _
  rw [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, mul_one, Nat.factorial_zero, Nat.cast_one, one_div_one,
    const, _root_.map_one, _root_.map_one, one_mul, List.ofFn_zero]
  rfl

theorem coordinates_lt {μ ν : FlagExponent m} {j : Fin m} (before : ∀ i < j, exponentCoordinates m μ i = exponentCoordinates m ν i)
    (h : μ < ν) : exponentCoordinates m μ j ≤ exponentCoordinates m ν j := by
  obtain ⟨i, h1, h2⟩ := first_difference h
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact absurd (before i lt) h2.ne
  · exact h2.le
  · exact (h1 j gt).le

/-- The first exponent of a re-expanded array. Source: `04-calculus.tex:233–236,1086–1105`. -/
theorem run_leading (r : ℕ) : ∀ (s : ℕ) (X : CoefficientArray m R) (ν : FlagExponent m), s + r ≤ m → cut s ν = 0 →
    cut (s + r) ν = ν → (∀ μ < ν, X.coeff μ = 0) →
    (∀ μ : FlagExponent m, cut s μ = 0 → cut (s + r) μ = μ → μ < ν → (ρ.run (exponentCoordinates m μ) s r X).coeff 0 = 0) ∧
      (ρ.run (exponentCoordinates m ν) s r X).coeff 0 = X.coeff ν := by
  induction r with
  | zero =>
    intro s X ν _ h1 h2 _
    have zero : ν = 0 := h2.symm.trans h1
    refine ⟨fun μ k1 k2 lt => ?_, by rw [zero]; rfl⟩
    rw [zero, show μ = 0 from k2.symm.trans k1] at lt
    exact (lt_irrefl _ lt).elim
  | succ r ih =>
    intro s X ν le h1 h2 below
    have lt : s < m := by omega
    let j : Fin m := ⟨s, lt⟩
    let a₀ := exponentCoordinates m ν j
    have early {μ : FlagExponent m} (h : cut s μ = 0) (i : Fin m) (hi : i < j) : exponentCoordinates m μ i = 0 := by
      have := congrArg (fun κ => exponentCoordinates m κ i) h
      simpa only [cut_coordinates, coordinates_zero, ite_eq_left (show i.val < s from hi)] using this
    have lower (a : ℝ) (ha : a < a₀) : headSlice j a X = 0 := by
      classical
      refine CoefficientArray.ext (funext fun κ => ?_)
      rw [headSlice_apply]
      split_ifs with h
      · refine below _ (lt_of_first_difference j (fun i hi => ?_) ?_)
        · rw [coordinates_add, unit_coordinates, ite_eq_right hi.ne, add_zero, early h1 i hi]
          have := congrArg (fun κ => exponentCoordinates m κ i) h
          simpa only [cut_coordinates, coordinates_zero, ite_eq_left (show i.val < j.val + 1 from Nat.lt_succ_of_lt hi)] using this
        · have := congrArg (fun κ => exponentCoordinates m κ j) h
          simp only [cut_coordinates, coordinates_zero, ite_eq_left (Nat.lt_succ_self j.val)] at this
          rw [coordinates_add, unit_coordinates, ite_eq_left rfl, this, zero_add]
          exact ha
      · rfl
    -- the tail of an exponent after the node
    have rest {μ : FlagExponent m} (k1 : cut s μ = 0) (k2 : cut (s + (r + 1)) μ = μ) :
        ∃ μ', cut (s + 1) μ' = 0 ∧ cut (s + 1 + r) μ' = μ' ∧ μ' + unit j (exponentCoordinates m μ j) = μ ∧
          ∀ l : Fin m, s + 1 ≤ l.val → exponentCoordinates m μ l = exponentCoordinates m μ' l := by
      refine ⟨μ - unit j (exponentCoordinates m μ j), ?_, ?_, sub_add_cancel _ _, fun l hl => ?_⟩
      · have split : μ = (μ - unit j (exponentCoordinates m μ j)) + unit j (exponentCoordinates m μ j) := (sub_add_cancel _ _).symm
        refine coordinates_ext fun i => ?_
        rw [cut_coordinates, coordinates_zero]
        split_ifs with hi
        · have e := congrArg (fun κ => exponentCoordinates m κ i) split
          simp only [coordinates_add, unit_coordinates] at e
          by_cases ij : i = j
          · rw [ite_eq_left ij, ij] at e
            rw [ij]
            linarith
          · rw [ite_eq_right ij, add_zero, early k1 i (by
              have : i.val ≠ s := fun h => ij (Fin.ext h)
              exact Fin.lt_def.mpr (show i.val < s by omega))] at e
            exact e.symm
        · rfl
      · have add := cut_add (s + 1 + r) (μ - unit j (exponentCoordinates m μ j)) (unit j (exponentCoordinates m μ j))
        rw [sub_add_cancel, cut_unit_lt (show j.val < s + 1 + r by change s < _; omega),
          show s + 1 + r = s + (r + 1) by omega, k2] at add
        rw [show s + 1 + r = s + (r + 1) by omega]
        exact eq_sub_of_add_eq add.symm
      · have e := congrArg (fun κ => exponentCoordinates m κ l) (sub_add_cancel μ (unit j (exponentCoordinates m μ j)))
        simp only [coordinates_add, unit_coordinates] at e
        rw [ite_eq_right fun h => by rw [h] at hl; exact absurd hl (by change ¬(s + 1 ≤ s); omega), add_zero] at e
        exact e.symm
    have unfold (μ : FlagExponent m) : ρ.run (exponentCoordinates m μ) s (r + 1) X =
        ρ.run (exponentCoordinates m μ) (s + 1) r (ρ.step j (exponentCoordinates m μ j) X) := by
      change ρ.run _ (s + 1) r (if h : s < m then ρ.step ⟨s, h⟩ _ X else X) = _
      rw [dite_eq_left lt]
    obtain ⟨ν', n1, n2, n3, n4⟩ := rest h1 h2
    have next := ih (s + 1) (headSlice j a₀ X) ν' (by omega) n1 n2 fun μ hμ => by
      classical
      rw [headSlice_apply]
      split_ifs
      · refine below _ ?_
        rw [← n3]
        exact add_lt_add_left hμ _
      · rfl
    refine ⟨fun μ k1 k2 less => ?_, ?_⟩
    · rw [unfold]
      rcases (coordinates_lt (j := j) (fun i hi => (early k1 i hi).trans (early h1 i hi).symm) less).lt_or_eq with h | h
      · rw [ρ.step_below lower h, run_zero]
        rfl
      · obtain ⟨μ', l1, l2, l3, l4⟩ := rest k1 k2
        rw [h, ρ.step_first lower, ρ.run_congr (s + 1) r _ fun l hl _ => l4 l hl]
        refine next.1 μ' l1 l2 ?_
        have : μ' + unit j a₀ < ν' + unit j a₀ := by
          rw [n3]
          have e := l3
          rw [h] at e
          rw [e]
          exact less
        exact lt_of_add_lt_add_right this
    · classical
      rw [unfold, ρ.step_first lower, ρ.run_congr (s + 1) r _ fun l hl _ => n4 l hl, next.2, headSlice_apply, ite_eq_left n1, n3]

/-- The re-expansion of a nonnegative array. Source: `04-calculus.tex:233–236,1086–1105`. -/
theorem run_nonneg {X : CoefficientArray m R} (hX : ∀ ν, X.coeff ν ≠ 0 → 0 ≤ ν) {p : ℕ} (hp : p ≤ m) :
    (∀ μ : FlagExponent m, cut p μ = μ → μ < 0 → (ρ.run (exponentCoordinates m μ) 0 p X).coeff 0 = 0) ∧
      (ρ.run (exponentCoordinates m (0 : FlagExponent m)) 0 p X).coeff 0 = X.coeff 0 := by
  have first (μ : FlagExponent m) : cut 0 μ = 0 := coordinates_ext fun l => by
    rw [cut_coordinates, ite_eq_right (Nat.not_lt_zero _), coordinates_zero]
  have key := ρ.run_leading p 0 X 0 (by omega) (cut_zero _) (cut_zero _) fun μ hμ => by
    by_contra nz
    exact absurd (hX μ nz) (not_le.mpr hμ)
  rw [zero_add] at key
  exact ⟨fun μ h lt => key.1 μ (first μ) h lt, key.2⟩

#print axioms run_leading
#print axioms run_nonneg

end ArrayRules

end Hilbert16.CleanRoom.Series
