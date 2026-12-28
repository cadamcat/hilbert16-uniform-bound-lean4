import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.DerivativeSupport
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.IncrementAlphabet
import Hilbert16.Retest.MixedTaylorCoefficients
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.TaylorAlgebra
import Hilbert16.Retest.TaylorContraction
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.TaylorGerm
import Hilbert16.Retest.TupleRegrouping
import Hilbert16.Retest.WordSeries
/-!
# Homogeneous Taylor arrays and finite coefficient degrees

Each homogeneous Taylor term is an actual finite polynomial in positive
increment arrays and embedded ambient derivative germs. Its coefficient
is the complete fixed-length word sum. The actual finite word fiber gives
a natural bound on all degrees contributing to any requested coefficient.
-/

noncomputable section

open scoped BigOperators Pointwise

namespace Hilbert16.Retest

universe u v

variable {n k : ℕ}

namespace CoefficientArray

variable {R : Type u} [CommRing R]

/-- Finite products retain any additive submonoid enclosing the supports
of all their factors, including the exponent-zero empty product. -/
theorem support_prod_fin_submonoid (M : AddSubmonoid (FlagExponent n))
    (a : Fin k → CoefficientArray n R) (ha : ∀ j, Function.support (a j).coeff ⊆ M) :
    Function.support (∏ j, a j).coeff ⊆ M := by
  induction k with
  | zero =>
      intro g hg
      by_cases hz : g = 0
      · simpa [hz] using M.zero_mem
      · exact False.elim (hg (by simp [hz]))
  | succ k ih =>
      rw [Fin.prod_univ_succ]
      intro g hg
      rcases support_mul_subset (a 0) (∏ j : Fin k, a j.succ) hg with
        ⟨left, hl, right, hr, rfl⟩
      exact M.add_mem (ha 0 hl) (ih (fun j => a j.succ) (fun j => ha j.succ) hr)

/-- A finite product coefficient is the complete finite ordered tuple
sum on a common positive alphabet. Repeated exponents remain ordered. -/
theorem coeff_prod_fin {H : Set (FlagExponent n)}
    (hH : PrefixLeftFinite H) (hpos : ∀ b ∈ H, 0 < b)
    (a : Fin k → CoefficientArray n R) (ha : ∀ j, Function.support (a j).coeff ⊆ H)
    (g : FlagExponent n) :
    (∏ j, a j).coeff g =
      ∑ tuple ∈ (finite_coefficientTuples hH.isPWO hpos k g).toFinset,
        ∏ j, (a j).coeff (tuple j) := by
  classical
  induction k generalizing g with
  | zero =>
      simp only [Fin.prod_univ_zero, coeff_one]
      by_cases hg : g = 0
      · subst g
        rw [if_pos rfl]
        have hS : (finite_coefficientTuples hH.isPWO hpos 0 0).toFinset =
            {fun j : Fin 0 => Fin.elim0 j} := by
          ext tuple
          simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]
          constructor
          · intro _
            exact Subsingleton.elim _ _
          · intro _
            exact ⟨fun j => Fin.elim0 j, by simp⟩
        rw [hS, Finset.sum_singleton]
      · rw [if_neg hg]
        symm
        apply Finset.sum_eq_zero
        intro tuple ht
        have ht' : tuple ∈ coefficientTuples H 0 g := by simpa using ht
        have hz : 0 = g := by simpa using ht'.2
        exact False.elim (hg hz.symm)
  | succ k ih =>
      have htail : Function.support (∏ j : Fin k, a j.succ).coeff ⊆ AddSubmonoid.closure H :=
        support_prod_fin_submonoid (AddSubmonoid.closure H) (fun j => a j.succ)
          (fun j _ hg => AddSubmonoid.subset_closure (ha j.succ hg))
      rw [Fin.prod_univ_succ,
        coeff_mul_of_support_subset (a 0) (∏ j : Fin k, a j.succ)
          hH (hH.addSubmonoid_closure hpos) (ha 0) htail g]
      simp_rw [ih (fun j => a j.succ) (fun j => ha j.succ), Finset.mul_sum]
      let K := Finset.antidiagonal hH.isPWO (hH.addSubmonoid_closure hpos).isPWO g
      let T (p : FlagExponent n × FlagExponent n) :=
        (finite_coefficientTuples hH.isPWO hpos k p.2).toFinset
      change (∑ p ∈ K, ∑ tuple ∈ T p, _) = _
      rw [Finset.sum_sigma']
      apply Finset.sum_bij (fun p _ => Fin.cons p.1.1 p.2)
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hpair, htuple⟩
        have hpair' : p.1.1 ∈ H ∧ p.1.2 ∈ AddSubmonoid.closure H ∧
            p.1.1 + p.1.2 = g := Finset.mem_antidiagonal.mp hpair
        have htuple' : p.2 ∈ coefficientTuples H k p.1.2 := by simpa [T] using htuple
        have ht : Fin.cons p.1.1 p.2 ∈ coefficientTuples H (k + 1) g := by
          refine ⟨fun j => Fin.cases hpair'.1 (fun i => htuple'.1 i) j, ?_⟩
          simpa [Fin.sum_univ_succ, htuple'.2] using hpair'.2.2
        simpa using ht
      · intro p hp q hq heq
        have hp' : p.2 ∈ coefficientTuples H k p.1.2 := by
          simpa [T] using (Finset.mem_sigma.mp hp).2
        have hq' : q.2 ∈ coefficientTuples H k q.1.2 := by
          simpa [T] using (Finset.mem_sigma.mp hq).2
        have hhead : p.1.1 = q.1.1 := congrArg (fun f => f 0) heq
        have htuple : p.2 = q.2 :=
          funext (fun j : Fin k => congrArg (fun f => f j.succ) heq)
        have hsum : p.1.2 = q.1.2 :=
          hp'.2.symm.trans ((congrArg (fun tuple => ∑ j, tuple j) htuple).trans hq'.2)
        exact Sigma.ext (Prod.ext hhead hsum) (heq_of_eq htuple)
      · intro tuple ht
        have ht' : tuple ∈ coefficientTuples H (k + 1) g := by simpa using ht
        let p : FlagExponent n × FlagExponent n := (tuple 0, ∑ j : Fin k, tuple j.succ)
        have hp : p ∈ K := by
          apply Finset.mem_antidiagonal.mpr
          refine ⟨ht'.1 0, ?_, ?_⟩
          · change (∑ j : Fin k, tuple j.succ) ∈ AddSubmonoid.closure H
            exact (AddSubmonoid.closure H).sum_mem
              (fun j _ => AddSubmonoid.subset_closure (ht'.1 j.succ))
          · simpa [p, Fin.sum_univ_succ] using ht'.2
        have htail' : (fun j : Fin k => tuple j.succ) ∈ T p := by
          have hmem : (fun j : Fin k => tuple j.succ) ∈ coefficientTuples H k p.2 :=
            ⟨fun j => ht'.1 j.succ, rfl⟩
          simpa [T] using hmem
        refine ⟨⟨p, fun j => tuple j.succ⟩, Finset.mem_sigma.mpr ⟨hp, htail'⟩, ?_⟩
        funext j
        exact Fin.cases rfl (fun _ => rfl) j
      · intro p _
        simp [Fin.prod_univ_succ]

/-- A surviving finite product coefficient has an actual ordered
support tuple of exactly the number of factors. -/
theorem coefficientTuples_nonempty_of_prod_ne_zero {H : Set (FlagExponent n)}
    (hH : PrefixLeftFinite H) (hpos : ∀ b ∈ H, 0 < b)
    (a : Fin k → CoefficientArray n R) (ha : ∀ j, Function.support (a j).coeff ⊆ H)
    {g : FlagExponent n} (hg : (∏ j, a j).coeff g ≠ 0) :
    (coefficientTuples H k g).Nonempty := by
  classical
  by_contra hn
  apply hg
  rw [coeff_prod_fin hH hpos a ha g]
  apply Finset.sum_eq_zero
  intro tuple ht
  exact False.elim (hn ⟨tuple, by simpa using ht⟩)

/-- An embedded ordinary coefficient multiplies every array coefficient
by that same germ, without changing its exponent. -/
theorem coeff_constantHom_mul (r : R) (a : CoefficientArray n R) (g : FlagExponent n) :
    (constantHom n R r * a).coeff g = r * a.coeff g := by
  rw [← single_zero_exponent, coeff_single_mul, sub_zero]

end CoefficientArray

/-- One greater than the largest degree in the actual finite output
word fiber; an empty fiber gives the harmless bound one. -/
def coefficientDegreeBound {H : Set (FlagExponent n)} (hH : PrefixLeftFinite H)
    (hpos : ∀ b ∈ H, 0 < b) (g : FlagExponent n) : ℕ := by
  classical
  exact (finite_coefficientWords hH.isPWO hpos g).toFinset.sup List.length + 1

/-- Every word contributing to a requested output is shorter than its
constructed degree bound. -/
theorem coefficientWord_length_lt_bound {H : Set (FlagExponent n)}
    (hH : PrefixLeftFinite H) (hpos : ∀ b ∈ H, 0 < b) {g : FlagExponent n}
    {word : List (FlagExponent n)} (hw : word ∈ coefficientWords H g) :
    word.length < coefficientDegreeBound hH hpos g := by
  classical
  exact Nat.lt_succ_of_le (Finset.le_sup (f := List.length) (by simpa using hw))

variable {Context : Type v} {c d : OrdinaryChart Context}

namespace OrdinaryChartMap

/-- The actual degree-k Taylor polynomial term, using finite products of
increment arrays and ordinary embedded ambient derivative germs. -/
def homogeneousTaylor (φ : OrdinaryChartMap c d) (Δ : PositiveChartIncrements n c d)
    (k : ℕ) (f : ChartGerm d) : CoefficientArray n (ChartGerm c) :=
  ∑ assignment : Fin k → Fin d.dimension,
    CoefficientArray.constantHom n (ChartGerm c)
        (ChartGerm.taylorNormalization c k *
          φ.pullback (ChartGerm.iteratedJet (List.ofFn assignment) f)) *
      ∏ j, Δ.value (assignment j)

/-- Its coefficient is the complete fixed-length tuple sum of genuine
multilinear Taylor contractions, including all repeated exponents. -/
theorem homogeneousTaylor_coeff (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) {H : Set (FlagExponent n)}
    (hH : PrefixLeftFinite H) (hpos : ∀ b ∈ H, 0 < b) (hΔ : Δ.support ⊆ H)
    (k : ℕ) (f : ChartGerm d) (g : FlagExponent n) :
    (φ.homogeneousTaylor Δ k f).coeff g =
      ∑ tuple ∈ (finite_coefficientTuples hH.isPWO hpos k g).toFinset,
        φ.taylorContraction k f (fun j i => (Δ.value i).coeff (tuple j)) := by
  classical
  have hslot (assignment : Fin k → Fin d.dimension) (j : Fin k) :
      Function.support (Δ.value (assignment j)).coeff ⊆ H :=
    fun _ hg => hΔ (Set.mem_iUnion.mpr ⟨assignment j, hg⟩)
  rw [homogeneousTaylor, CoefficientArray.coeff_sum]
  simp_rw [CoefficientArray.coeff_constantHom_mul,
    CoefficientArray.coeff_prod_fin hH hpos _ (hslot _), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro tuple _
  rw [taylorContraction_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  ac_rfl

/-- Equivalently, the homogeneous term is the complete actual Taylor
word sum at its fixed degree. -/
theorem homogeneousTaylor_coeff_words (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) {H : Set (FlagExponent n)}
    (hH : PrefixLeftFinite H) (hpos : ∀ b ∈ H, 0 < b) (hΔ : Δ.support ⊆ H)
    (k : ℕ) (f : ChartGerm d) (g : FlagExponent n) :
    (φ.homogeneousTaylor Δ k f).coeff g =
      ∑ word ∈ (finite_coefficientWords hH.isPWO hpos g).toFinset with word.length = k,
        φ.taylorJet Δ word f := by
  rw [homogeneousTaylor_coeff φ Δ hH hpos hΔ k f g]
  have h := sum_coefficientWords_length_eq_tuples hH.isPWO hpos g k
    (fun degree tuple => φ.taylorContraction degree f (fun j i => (Δ.value i).coeff (tuple j)))
  simpa only [tupleWordWeight, taylorContraction_eq_taylorJet] using h.symm

/-- Each nonzero homogeneous coefficient has a support word of exactly
its Taylor degree; this is proved from its actual coefficient formula. -/
theorem homogeneousTaylor_support_word (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) {H : Set (FlagExponent n)}
    (hH : PrefixLeftFinite H) (hpos : ∀ b ∈ H, 0 < b) (hΔ : Δ.support ⊆ H)
    (k : ℕ) (f : ChartGerm d) {g : FlagExponent n}
    (hg : (φ.homogeneousTaylor Δ k f).coeff g ≠ 0) :
    ∃ word ∈ coefficientWords H g, word.length = k := by
  classical
  rw [homogeneousTaylor_coeff_words φ Δ hH hpos hΔ k f g] at hg
  obtain ⟨word, hw, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  exact ⟨word, by simpa using (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩

/-- Any bound enclosing the complete actual word fiber gives an exact
finite polynomial replay of the full ordinary analytic Taylor coefficient. -/
theorem taylorGermRingHom_coeff_eq_homogeneous_sum (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) {H : Set (FlagExponent n)}
    (hH : PrefixLeftFinite H) (hpos : ∀ b ∈ H, 0 < b) (hΔ : Δ.support ⊆ H)
    (f : ChartGerm d) (g : FlagExponent n) (N : ℕ)
    (hN : ∀ word ∈ coefficientWords H g, word.length < N) :
    (φ.taylorGermRingHom Δ f).coeff g =
      (∑ k ∈ Finset.range N, φ.homogeneousTaylor Δ k f).coeff g := by
  classical
  let W := (finite_coefficientWords hH.isPWO hpos g).toFinset
  have hmap (word : List (FlagExponent n)) (hw : word ∈ W) :
      word.length ∈ Finset.range N :=
    Finset.mem_range.mpr (hN word (by simpa [W] using hw))
  rw [CoefficientArray.coeff_sum]
  simp_rw [homogeneousTaylor_coeff_words φ Δ hH hpos hΔ]
  rw [Finset.sum_fiberwise_of_maps_to hmap (fun word => φ.taylorJet Δ word f)]
  exact φ.taylorGermRingHom_coeff_upperAlphabet Δ hH hpos hΔ f g

/-- The finite replay bound is constructed from the actual coefficient
fiber and requires no separate depth assumption. -/
theorem taylorGermRingHom_coeff_degreeBound (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) {H : Set (FlagExponent n)}
    (hH : PrefixLeftFinite H) (hpos : ∀ b ∈ H, 0 < b) (hΔ : Δ.support ⊆ H)
    (f : ChartGerm d) (g : FlagExponent n) :
    (φ.taylorGermRingHom Δ f).coeff g =
      (∑ k ∈ Finset.range (coefficientDegreeBound hH hpos g), φ.homogeneousTaylor Δ k f).coeff g :=
  φ.taylorGermRingHom_coeff_eq_homogeneous_sum Δ hH hpos hΔ f g _
    (fun _ hw => coefficientWord_length_lt_bound hH hpos hw)

/-- A further positive Taylor extraction cannot make a homogeneous term
of degree above the actual output word bound contribute a coefficient. -/
theorem taylorTransportHom_homogeneous_coeff_zero {b : OrdinaryChart Context}
    (ψ : OrdinaryChartMap b c) (Δ : PositiveChartIncrements n b c)
    (φ : OrdinaryChartMap c d) (Θ : PositiveChartIncrements n c d)
    {H : Set (FlagExponent n)} (hH : PrefixLeftFinite H) (hpos : ∀ a ∈ H, 0 < a)
    (hΔ : Δ.support ⊆ H) (hΘ : Θ.support ⊆ H)
    (f : ChartGerm d) (g : FlagExponent n) (k : ℕ)
    (hk : coefficientDegreeBound hH hpos g ≤ k) :
    (ψ.taylorTransportHom Δ (φ.homogeneousTaylor Θ k f)).coeff g = 0 := by
  by_contra hne
  rcases ψ.support_taylorTransportHom_subset Δ (φ.homogeneousTaylor Θ k f) hne with
    ⟨raw, hraw, inc, hinc, houtput⟩
  obtain ⟨word, hword, hlength⟩ := φ.homogeneousTaylor_support_word Θ hH hpos hΘ k f hraw
  rw [AddSubmonoid.closure_eq_image_sum] at hinc
  rcases hinc with ⟨tail, htail, hsum⟩
  have hcombined : word ++ tail ∈ coefficientWords H g := by
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with hleft | hright
      · exact hword.1 a hleft
      · exact hΔ (htail a hright)
    · rw [List.sum_append, hword.2, hsum]
      exact houtput
  have hbound := coefficientWord_length_lt_bound hH hpos hcombined
  rw [List.length_append, hlength] at hbound
  exact (not_lt_of_ge hk) (lt_of_le_of_lt (Nat.le_add_right _ _) hbound)

end OrdinaryChartMap

#print axioms CoefficientArray.support_prod_fin_submonoid
#print axioms CoefficientArray.coeff_prod_fin
#print axioms CoefficientArray.coefficientTuples_nonempty_of_prod_ne_zero
#print axioms CoefficientArray.coeff_constantHom_mul
#print axioms coefficientDegreeBound
#print axioms coefficientWord_length_lt_bound
#print axioms OrdinaryChartMap.homogeneousTaylor
#print axioms OrdinaryChartMap.homogeneousTaylor_coeff
#print axioms OrdinaryChartMap.homogeneousTaylor_coeff_words
#print axioms OrdinaryChartMap.homogeneousTaylor_support_word
#print axioms OrdinaryChartMap.taylorGermRingHom_coeff_eq_homogeneous_sum
#print axioms OrdinaryChartMap.taylorGermRingHom_coeff_degreeBound
#print axioms OrdinaryChartMap.taylorTransportHom_homogeneous_coeff_zero

end Hilbert16.Retest
