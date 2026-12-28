import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# Summability of charge families
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite headSupport tailSupport)
open scoped Topology Pointwise
set_option maxHeartbeats 2000000

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem exponentCoordinates_add_local (x y : FlagExponent m) :
    exponentCoordinates m (x + y) = exponentCoordinates m x + exponentCoordinates m y := by
  induction m with
  | zero => exact funext (fun j => Fin.elim0 j)
  | succ m ih =>
    have hhead : (ofLex (x + y)).1 = (ofLex x).1 + (ofLex y).1 := rfl
    have htail : (ofLex (x + y)).2 = (ofLex x).2 + (ofLex y).2 := rfl
    funext j
    refine Fin.cases ?_ ?_ j
    · simp only [exponentCoordinates, Fin.cons_zero, Pi.add_apply, hhead]
    · intro j
      simp only [exponentCoordinates, Fin.cons_succ, Pi.add_apply, htail, ih]

private theorem exponentCoordinates_zero (m : ℕ) :
    exponentCoordinates m (0 : FlagExponent m) = 0 := by
  have h := exponentCoordinates_add_local (0 : FlagExponent m) 0
  have hz : exponentCoordinates m 0 + 0 = exponentCoordinates m 0 + exponentCoordinates m 0 := by
    simpa only [add_zero] using h
  have hzero : (0 : Space m) = exponentCoordinates m 0 := add_left_cancel hz
  exact hzero.symm

private theorem exponentCoordinates_nsmul (q : ℕ) (ν : FlagExponent m) :
    exponentCoordinates m (q • ν) = q • exponentCoordinates m ν := by
  induction q with
  | zero => simp [exponentCoordinates_zero]
  | succ q ih =>
    rw [succ_nsmul, exponentCoordinates_add_local, ih]
    ext j
    simp [Nat.cast_succ]
    ring

private theorem support_pow_subset_singleton (x : FlagArray m n b) (q : ℕ)
    (ν : FlagExponent m) (hx : Function.support x.coeff ⊆ {ν}) :
    Function.support (x ^ q).coeff ⊆ {q • ν} := by
  induction q with
  | zero =>
    intro γ hγ
    have hne : (1 : FlagArray m n b).coeff γ ≠ 0 := by simpa using hγ
    have hγ0 : γ = 0 := by
      by_contra hγ0
      exact hne (by simp [CoefficientArray.coeff_one, hγ0])
    simp [hγ0]
  | succ q ih =>
    intro γ hγ
    rw [pow_succ] at hγ
    rcases CoefficientArray.support_mul_subset (x ^ q) x hγ with
      ⟨a, ha, c, hc, rfl⟩
    have ha' : a = q • ν := by
      have h := ih ha
      simpa only [Set.mem_singleton_iff] using h
    have hc' : c = ν := by
      have h := hx hc
      simpa only [Set.mem_singleton_iff] using h
    rw [ha', hc']
    simp [succ_nsmul]

private theorem support_pow_word (x : FlagArray m n b) (q : ℕ)
    {A : Set (FlagExponent m)} (hx : Function.support x.coeff ⊆ A) :
    ∀ ν ∈ Function.support (x ^ q).coeff,
      ∃ word : List (FlagExponent m), (∀ a ∈ word, a ∈ A) ∧
        word.sum = ν ∧ word.length = q := by
  induction q with
  | zero =>
    intro ν hν
    have hne : (1 : FlagArray m n b).coeff ν ≠ 0 := by simpa using hν
    have hν0 : ν = 0 := by
      by_contra hν0
      exact hne (by simp [CoefficientArray.coeff_one, hν0])
    subst ν
    exact ⟨[], by simp, by simp, by simp⟩
  | succ q ih =>
    intro ν hν
    rw [pow_succ] at hν
    rcases CoefficientArray.support_mul_subset (x ^ q) x hν with
      ⟨a, ha, b, hb, rfl⟩
    obtain ⟨word, hword, hsum, hlen⟩ := ih a ha
    refine ⟨word ++ [b], ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hword c hc
      · simp only [List.mem_singleton] at hc
        subst c
        exact hx hb
    · simp [List.sum_append, hsum]
    · simp [hlen]

private theorem support_prod_powers_word (y : Fin k → FlagArray m n b)
    (q : Fin k → ℕ) {A : Set (FlagExponent m)}
    (hy : ∀ g, Function.support (y g).coeff ⊆ A) :
    ∀ ν ∈ Function.support (∏ g, y g ^ q g).coeff,
      ∃ word : List (FlagExponent m), (∀ a ∈ word, a ∈ A) ∧
        word.sum = ν ∧ word.length = ∑ g, q g := by
  classical
  have hprod : ∀ s : Finset (Fin k), ∀ ν ∈
      Function.support (s.prod (fun g => y g ^ q g)).coeff,
      ∃ word : List (FlagExponent m), (∀ a ∈ word, a ∈ A) ∧
        word.sum = ν ∧ word.length = s.sum q := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ν hν
      have hne : (1 : FlagArray m n b).coeff ν ≠ 0 := by simpa using hν
      have hν0 : ν = 0 := by
        by_contra hν0
        exact hne (by simp [CoefficientArray.coeff_one, hν0])
      subst ν
      exact ⟨[], by simp, by simp, by simp⟩
    | @insert g s hgs ih =>
      intro ν hν
      rw [Finset.prod_insert hgs] at hν
      rcases CoefficientArray.support_mul_subset (y g ^ q g)
          (s.prod (fun j => y j ^ q j)) hν with ⟨a, ha, b, hb, rfl⟩
      obtain ⟨left, hleft, hleftsum, hleftlen⟩ :=
        support_pow_word (y g) (q g) (hy g) a ha
      obtain ⟨right, hright, hrightsum, hrightlen⟩ := ih b hb
      refine ⟨left ++ right, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hleft c hc
        · exact hright c hc
      · simp [List.sum_append, hleftsum, hrightsum]
      · simp [hleftlen, hrightlen, Finset.sum_insert, hgs]
  intro ν hν
  exact hprod Finset.univ ν (by simpa using hν)

private theorem coeff_constantHom_mul_local (r : ComplexOrdinaryGerm b)
    (a : FlagArray m n b) (ν : FlagExponent m) :
    (CoefficientArray.constantHom m _ r * a).coeff ν = r * a.coeff ν := by
  rw [← CoefficientArray.single_zero_exponent, CoefficientArray.coeff_single_mul, sub_zero]

private theorem PrefixLeftFinite.chargeSlices {i : Fin m} {w : ℝ} (hw : 0 < w)
    (A : ℕ → Set (FlagExponent m)) (hA : ∀ N, PrefixLeftFinite (A N))
    (hcoord : ∀ N ν, ν ∈ A N → (∀ j, j < i → exponentCoordinates m ν j = 0) ∧
      exponentCoordinates m ν i = (N : ℝ) * w) :
    PrefixLeftFinite (⋃ N, A N) := by
  revert i w hw A hA hcoord
  induction m with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ m ih =>
    intro i w hw A hA hcoord
    cases i using Fin.cases with
    | zero =>
      constructor
      · intro M
        have hbound : {N : ℕ | (N : ℝ) * w ≤ M}.Finite := by
          obtain ⟨K, hK⟩ := exists_nat_gt (M / w)
          refine (Set.finite_Iio K).subset ?_
          intro N hN
          have hN' : (N : ℝ) ≤ M / w := (le_div_iff₀ hw).2 hN
          exact_mod_cast hN'.trans_lt hK
        have hhead : headSupport (⋃ N, A N) ⊆ Set.range (fun N : ℕ => (N : ℝ) * w) := by
          rintro a ⟨ν, hν, hval⟩
          rcases Set.mem_iUnion.mp hν with ⟨N, hν⟩
          have hi := (hcoord N ν hν).2
          have heq : (N : ℝ) * w = a := by
            simpa [exponentCoordinates] using hi.symm.trans hval
          exact ⟨N, heq⟩
        refine (hbound.image (fun N : ℕ => (N : ℝ) * w)).subset ?_
        intro a ha
        rcases hhead ha.1 with ⟨N, hEq⟩
        exact ⟨N, by simpa [hEq] using ha.2, hEq⟩
      · intro a
        by_cases hex : ∃ N : ℕ, a = (N : ℝ) * w
        · obtain ⟨N, hN⟩ := hex
          have hsub : tailSupport (⋃ N, A N) a ⊆ tailSupport (A N) a := by
            intro ν hν
            change toLex (a, ν) ∈ ⋃ N', A N' at hν
            rcases Set.mem_iUnion.mp hν with ⟨N', hν⟩
            have hhead := (hcoord N' (toLex (a, ν)) hν).2
            have heq : (N' : ℝ) * w = (N : ℝ) * w := by
              simpa [exponentCoordinates, hN] using hhead.symm
            have hcast : (N' : ℝ) = (N : ℝ) := by nlinarith
            have hN' : N' = N := by exact_mod_cast hcast
            subst N'
            exact hν
          exact ((hA N).2 a).mono hsub
        · have hempty : tailSupport (⋃ N, A N) a = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro ν hν
            change toLex (a, ν) ∈ ⋃ N, A N at hν
            rcases Set.mem_iUnion.mp hν with ⟨N, hν⟩
            have hhead := (hcoord N (toLex (a, ν)) hν).2
            have heq : a = (N : ℝ) * w := by
              simpa [exponentCoordinates] using hhead
            exact hex ⟨N, heq⟩
          rw [hempty]
          exact PrefixLeftFinite.of_finite Set.finite_empty
    | succ i =>
      have hhead : headSupport (⋃ N, A N) ⊆ {0} := by
        rintro a ⟨ν, hν, hval⟩
        rcases Set.mem_iUnion.mp hν with ⟨N, hν⟩
        have hz := (hcoord N ν hν).1 0 (by simp)
        have heq : (ofLex ν).1 = 0 := by
          simpa [exponentCoordinates] using hz
        change a = 0
        rw [← hval]
        exact heq
      constructor
      · intro M
        refine (Set.finite_singleton (0 : ℝ)).subset ?_
        intro a ha
        exact hhead ha.1
      · intro a
        by_cases ha : a = 0
        · subst a
          have htail : tailSupport (⋃ N, A N) 0 = ⋃ N, tailSupport (A N) 0 := by
            ext ν
            constructor
            · intro hν
              change toLex (0, ν) ∈ ⋃ N, A N at hν
              rcases Set.mem_iUnion.mp hν with ⟨N, hN⟩
              apply Set.mem_iUnion.mpr
              refine ⟨N, ?_⟩
              change toLex (0, ν) ∈ A N
              exact hN
            · intro hν
              rcases Set.mem_iUnion.mp hν with ⟨N, hN⟩
              change toLex (0, ν) ∈ A N at hN
              change toLex (0, ν) ∈ ⋃ N, A N
              exact Set.mem_iUnion.mpr ⟨N, hN⟩
          rw [htail]
          apply ih (i := i) (w := w) hw (fun N => tailSupport (A N) 0)
          · intro N
            exact (hA N).2 0
          · intro N ν hν
            change toLex (0, ν) ∈ A N at hν
            have hν' := hcoord N (toLex (0, ν)) hν
            constructor
            · intro j hj
              have h := hν'.1 (Fin.succ j) (Fin.succ_lt_succ_iff.mpr hj)
              simpa [exponentCoordinates] using h
            · simpa [exponentCoordinates] using hν'.2
        · have hempty : tailSupport (⋃ N, A N) a = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro ν hν
            change toLex (a, ν) ∈ ⋃ N, A N at hν
            rcases Set.mem_iUnion.mp hν with ⟨N, hν⟩
            have hz := (hcoord N (toLex (a, ν)) hν).1 0 (by simp)
            have heq : a = 0 := by simpa [exponentCoordinates] using hz
            exact ha heq
          rw [hempty]
          exact PrefixLeftFinite.of_finite Set.finite_empty

private theorem finite_bounded_fin_functions {r : ℕ} (L : ℕ) :
    {q : Fin r → ℕ | ∀ g, q g ≤ L}.Finite := by
  classical
  let encode : (Fin r → Fin (L + 1)) → (Fin r → ℕ) := fun f g => (f g).val
  have hrange : Set.range encode |>.Finite := by
    simpa only [Set.image_univ] using
      (Set.toFinite (Set.univ : Set (Fin r → Fin (L + 1)))).image encode
  apply hrange.subset
  intro q hq
  refine ⟨fun g => ⟨q g, ?_⟩, ?_⟩
  · exact Nat.lt_succ_of_le (hq g)
  · funext g
    rfl

/- Proof sketch. Write `Y κ = ∏ g, y g ^ κ g`. Supports: `supp (z ^ N) ⊆ {N • μ}` with
`μ = exponentOfCoordinates m w`; `supp (Y κ)` lies in `AddSubmonoid.closure B`, `B = ⋃ g, supp (y g)`,
which is prefix left finite and positive (`PrefixLeftFinite.biUnion`, `addSubmonoid_closure`);
`supp (u π)` is prefix left finite. Every exponent of a member at `(N, π, κ)` has coordinates
`0` before `i` and `N * w i` at `i` (`hu`, `hyl`, coordinate additivity), so `N` is fixed by
the exponent, and only the finitely many `π` of `hc N` have nonzero coefficient germ. For fixed
`N, π` and exponent `ν`, the decompositions `ν = N • μ + α + β` with `α ∈ supp (u π)`,
`β ∈ closure B` are finitely many (`Set.IsPWO` antidiagonals, `Finset.antidiagonal`), and each
`β` is `∑ g, κ g • (words)` for finitely many `κ` (`Retest.finite_coefficientWords`). The union
of supports: for each `N` a finite union of sums of prefix-left-finite sets (`PrefixLeftFinite.add`,
`.biUnion`); across `N` the head coordinates up to `i` are `0, …, 0, N * w i`, finitely many below
any ceiling, and the tail at `N * w i` is the prefix-left-finite set of that `N`. -/
/-- A family of germ multiples of charge powers, late prefactors and monomials in
strictly positive late small arguments is summable when only finitely many prefactors
carry nonzero coefficients at each charge. -/
theorem arraySummable_charge_family {Pref : Type*} {r : ℕ} (i : Fin m) (w : Space m)
    (hw0 : ∀ j, j < i → w j = 0) (hwi : 0 < w i) (z : FlagArray m n b)
    (hz : Function.support z.coeff ⊆ {exponentOfCoordinates m w})
    (u : Pref → FlagArray m n b) (hu : ∀ π, ArrayLate i (u π))
    (y : Fin r → FlagArray m n b) (hy : ∀ g, ArrayPositive (y g)) (hyl : ∀ g, ArrayLate i (y g))
    (c : ℕ × Pref × (Fin r → ℕ) → ComplexOrdinaryGerm b)
    (hc : ∀ N, {π | ∃ κ, c (N, π, κ) ≠ 0}.Finite) :
    ArraySummable fun p : ℕ × Pref × (Fin r → ℕ) =>
      CoefficientArray.constantHom m _ (c p) * (z ^ p.1 * u p.2.1 * ∏ g, y g ^ p.2.2 g) := by
  classical
  let μ : FlagExponent m := exponentOfCoordinates m w
  let B : Set (FlagExponent m) := ⋃ g, Function.support (y g).coeff
  have hB : PrefixLeftFinite B :=
    by
      simpa only [Set.biUnion_univ] using
        (PrefixLeftFinite.biUnion (Set.finite_univ : (Set.univ : Set (Fin r)).Finite)
          (by intro g hg; exact (y g).prefixLeftFinite))
  have hBpos : ∀ β ∈ B, 0 < β := by
    intro β hβ
    rcases Set.mem_iUnion.mp hβ with ⟨g, hβ⟩
    exact hy g β hβ
  have hBlate : ∀ β, β ∈ AddSubmonoid.closure B →
      ∀ j, j ≤ i → exponentCoordinates m β j = 0 := by
    intro β hβ
    induction hβ using AddSubmonoid.closure_induction with
    | mem β hβ =>
      rcases Set.mem_iUnion.mp hβ with ⟨g, hβ⟩
      exact hyl g β hβ
    | zero =>
      intro j hj
      simp [exponentCoordinates_zero]
    | add a b ha hb iha ihb =>
      intro j hj
      simp only [exponentCoordinates_add_local, Pi.add_apply, iha j hj, ihb j hj, add_zero]
  let P (N : ℕ) : Set Pref := {π | ∃ κ, c (N, π, κ) ≠ 0}
  let A (N : ℕ) : Set (FlagExponent m) := ⋃ π ∈ P N,
    Function.support (u π).coeff
  have hA : ∀ N, PrefixLeftFinite (A N) := by
    intro N
    exact PrefixLeftFinite.biUnion (hc N)
      (by intro π hπ; exact (u π).prefixLeftFinite)
  have hAlate : ∀ N α, α ∈ A N → ∀ j, j ≤ i → exponentCoordinates m α j = 0 := by
    intro N α hα j hj
    rcases Set.mem_iUnion₂.mp hα with ⟨π, hπ, hα⟩
    exact hu π α hα j hj
  have hC : PrefixLeftFinite (AddSubmonoid.closure B : Set (FlagExponent m)) :=
    hB.addSubmonoid_closure hBpos
  have hChargeCoord (N : ℕ) :
      exponentCoordinates m (N • μ) = N • w := by
    simpa [μ] using exponentCoordinates_nsmul N (exponentOfCoordinates m w)
  have hS (N : ℕ) : Hilbert16.Retest.PrefixLeftFinite (({N • μ} : Set (FlagExponent m)) + A N +
      (AddSubmonoid.closure B : Set (FlagExponent m))) := by
    exact ((Hilbert16.Retest.PrefixLeftFinite.of_finite
      (Set.finite_singleton (N • μ : FlagExponent m))).add (hA N)).add hC
  have hScoord : ∀ N : ℕ, ∀ ν, ν ∈ (({N • μ} : Set (FlagExponent m)) + A N +
      (AddSubmonoid.closure B : Set (FlagExponent m))) →
      (∀ j, j < i → exponentCoordinates m ν j = 0) ∧
        exponentCoordinates m ν i = (N : ℝ) * w i := by
    intro N ν hν
    rcases hν with ⟨e, he, β, hβ, rfl⟩
    rcases he with ⟨q, hq, α, hα, rfl⟩
    have hq' : q = N • μ := by simpa only [Set.mem_singleton_iff] using hq
    subst q
    constructor
    · intro j hj
      have hcharge := congrArg (fun x : Space m => x j) (hChargeCoord N)
      simp only [exponentCoordinates_add_local, Pi.add_apply]
      rw [hcharge, hAlate N α hα j (hj.le), hBlate β hβ j (hj.le)]
      simp [nsmul_eq_mul, hw0 j hj]
    · have hcharge := congrArg (fun x : Space m => x i) (hChargeCoord N)
      simp only [exponentCoordinates_add_local, Pi.add_apply]
      rw [hcharge, hAlate N α hα i le_rfl, hBlate β hβ i le_rfl]
      simp [nsmul_eq_mul]
  have hUnion : Hilbert16.Retest.PrefixLeftFinite (⋃ N : ℕ,
      (({N • μ} : Set (FlagExponent m)) + A N +
        (AddSubmonoid.closure B : Set (FlagExponent m)))) :=
    PrefixLeftFinite.chargeSlices hwi
      (fun N => ({N • μ} : Set (FlagExponent m)) + A N +
        (AddSubmonoid.closure B : Set (FlagExponent m))) hS hScoord
  have hyB : ∀ g, Function.support (y g).coeff ⊆ B := by
    intro g β hβ
    exact Set.mem_iUnion.mpr ⟨g, hβ⟩
  let K (β : FlagExponent m) : Set (Fin r → ℕ) :=
    {κ | ∃ word ∈ Retest.coefficientWords B β,
      (∑ g, κ g) = word.length}
  have hKfinite (β : FlagExponent m) : (K β).Finite := by
    let words := Retest.finite_coefficientWords hB.isPWO hBpos β
    let L := words.toFinset.sum List.length
    have hKbound : K β ⊆ {κ : Fin r → ℕ | ∀ g, κ g ≤ L} := by
      intro κ hκ
      rcases hκ with ⟨word, hword, hlen⟩
      have hword' : word ∈ words.toFinset := by simpa [words] using hword
      have hlenle : word.length ≤ L :=
        Finset.single_le_sum (fun q hq => Nat.zero_le (List.length q)) hword'
      intro g
      have hgle : κ g ≤ ∑ j, κ j :=
        Finset.single_le_sum (fun j hj => Nat.zero_le (κ j)) (Finset.mem_univ g)
      have hsumle : (∑ j, κ j) ≤ L := by rw [hlen]; exact hlenle
      exact hgle.trans hsumle
    exact (finite_bounded_fin_functions L).subset hKbound
  have htermSupport : ∀ N π κ ν,
      ν ∈ Function.support
        (CoefficientArray.constantHom m _ (c (N, π, κ)) *
          (z ^ N * u π * ∏ g, y g ^ κ g)).coeff →
      ν ∈ {N • μ} + A N + (AddSubmonoid.closure B : Set (FlagExponent m)) := by
    intro N π κ ν hν
    have hne : (CoefficientArray.constantHom m _ (c (N, π, κ)) *
        (z ^ N * u π * ∏ g, y g ^ κ g)).coeff ν ≠ 0 := by
      simpa only [Function.mem_support] using hν
    rw [coeff_constantHom_mul_local] at hne
    have hcoeff : (c (N, π, κ) *
        (z ^ N * u π * ∏ g, y g ^ κ g).coeff ν) ≠ 0 := hne
    have hprod : (z ^ N * u π * ∏ g, y g ^ κ g).coeff ν ≠ 0 := by
      intro hz
      exact hcoeff (by rw [hz]; simp)
    rw [mul_assoc] at hprod
    have hprodmem : ν ∈ Function.support (z ^ N * (u π * ∏ g, y g ^ κ g)).coeff := by
      simpa only [Function.mem_support] using hprod
    rcases CoefficientArray.support_mul_subset (z ^ N)
        (u π * ∏ g, y g ^ κ g) hprodmem with ⟨γ, hγ, δ, hδ, hγδ⟩
    rcases CoefficientArray.support_mul_subset (u π) (∏ g, y g ^ κ g) hδ with
      ⟨α, hα, β, hβ, hαβ⟩
    have hγeq : γ = N • μ := by
      have h := support_pow_subset_singleton z N μ hz hγ
      simpa only [Set.mem_singleton_iff] using h
    obtain ⟨word, hword, hwordsum, hwordlen⟩ := support_prod_powers_word y κ hyB β hβ
    have hβclosure : β ∈ (AddSubmonoid.closure B : Set (FlagExponent m)) := by
      rw [AddSubmonoid.closure_eq_image_sum]
      exact ⟨word, hword, hwordsum⟩
    have hP : π ∈ P N := by
      refine ⟨κ, ?_⟩
      intro hc0
      exact hcoeff (by rw [hc0]; simp)
    have hαA : α ∈ A N := Set.mem_biUnion hP hα
    change α + β = δ at hαβ
    change γ + δ = ν at hγδ
    have htotal : (N • μ + α) + β = ν := by
      calc
        (N • μ + α) + β = N • μ + (α + β) := by ac_rfl
        _ = N • μ + δ := by rw [hαβ]
        _ = ν := by rw [hγeq] at hγδ; exact hγδ
    exact ⟨N • μ + α, ⟨N • μ, by simp, α, hαA, rfl⟩,
      β, hβclosure, htotal⟩
  have hSupportUnion :
      (⋃ p : ℕ × Pref × (Fin r → ℕ), Function.support
        (CoefficientArray.constantHom m _ (c p) *
          (z ^ p.1 * u p.2.1 * ∏ g, y g ^ p.2.2 g)).coeff) ⊆
        ⋃ N, {N • μ} + A N + (AddSubmonoid.closure B : Set (FlagExponent m)) := by
    intro ν hν
    rcases Set.mem_iUnion.mp hν with ⟨p, hp⟩
    exact Set.mem_iUnion.mpr ⟨p.1, htermSupport p.1 p.2.1 p.2.2 ν hp⟩
  have hsliceN (ν : FlagExponent m) (p : ℕ × Pref × (Fin r → ℕ))
      (hp : (CoefficientArray.constantHom m _ (c p) *
        (z ^ p.1 * u p.2.1 * ∏ g, y g ^ p.2.2 g)).coeff ν ≠ 0) :
      exponentCoordinates m ν i = (p.1 : ℝ) * w i := by
    have hmem : ν ∈ Function.support
        (CoefficientArray.constantHom m _ (c p) *
          (z ^ p.1 * u p.2.1 * ∏ g, y g ^ p.2.2 g)).coeff := by
      simpa only [Function.mem_support] using hp
    exact (hScoord p.1 ν (htermSupport p.1 p.2.1 p.2.2 ν hmem)).2
  have hNfinite (ν : FlagExponent m) :
      {N : ℕ | exponentCoordinates m ν i = (N : ℝ) * w i}.Finite := by
    by_cases hne : {N : ℕ | exponentCoordinates m ν i = (N : ℝ) * w i}.Nonempty
    · obtain ⟨N₀, hN₀⟩ := hne
      apply (Set.finite_singleton N₀).subset
      intro N hN
      have hprod : (N : ℝ) * w i = (N₀ : ℝ) * w i := hN.symm.trans hN₀
      have hEq : (N : ℝ) = (N₀ : ℝ) :=
        mul_right_cancel₀ (ne_of_gt hwi) hprod
      exact Set.mem_singleton_iff.mpr (by exact_mod_cast hEq)
    · exact Set.finite_empty.subset (by
        intro N hN
        exact (hne ⟨N, hN⟩).elim)
  have hCoeffFinite (ν : FlagExponent m) :
      {p : ℕ × Pref × (Fin r → ℕ) |
        (CoefficientArray.constantHom m _ (c p) *
          (z ^ p.1 * u p.2.1 * ∏ g, y g ^ p.2.2 g)).coeff ν ≠ 0}.Finite := by
    let Ns := {N : ℕ | exponentCoordinates m ν i = (N : ℝ) * w i}
    let Fiber (N : ℕ) (π : Pref) :=
      ⋃ q ∈ Set.antidiagonal (Function.support (u π).coeff)
        (AddSubmonoid.closure B : Set (FlagExponent m)) (ν - N • μ),
        (fun κ : Fin r → ℕ => (q, κ)) '' K q.2
    let Candidate (N : ℕ) (π : Pref) :=
      (fun x : (FlagExponent m × FlagExponent m) × (Fin r → ℕ) => (N, π, x.2)) '' Fiber N π
    let Slice (N : ℕ) := ⋃ π ∈ P N, Candidate N π
    let Bound := ⋃ N ∈ Ns, Slice N
    have hFiber (N : ℕ) (π : Pref) : (Fiber N π).Finite := by
      exact (Set.AddAntidiagonal.finite_of_isPWO
        ((u π).prefixLeftFinite.isPWO) hC.isPWO (ν - N • μ)).biUnion
        (fun q hq => (hKfinite q.2).image (fun κ => (q, κ)))
    have hCandidate (N : ℕ) (π : Pref) : (Candidate N π).Finite :=
      (hFiber N π).image _
    have hSlice (N : ℕ) : (Slice N).Finite :=
      (hc N).biUnion (fun π hπ => hCandidate N π)
    have hBound : Bound.Finite := (hNfinite ν).biUnion (fun N hN => hSlice N)
    apply hBound.subset
    intro p hp
    have hN : p.1 ∈ Ns := by
      change exponentCoordinates m ν i = (p.1 : ℝ) * w i
      exact hsliceN ν p hp
    have hpCoeff : (CoefficientArray.constantHom m _ (c p) *
        (z ^ p.1 * u p.2.1 * ∏ g, y g ^ p.2.2 g)).coeff ν ≠ 0 := by
      simpa only [Set.mem_setOf_eq] using hp
    have hp' : p.2.1 ∈ P p.1 := by
      have hcoef := coeff_constantHom_mul_local (c p)
        (z ^ p.1 * u p.2.1 * ∏ g, y g ^ p.2.2 g) ν
      have hcne : c p ≠ 0 := by
        intro hc0
        apply hpCoeff
        rw [hcoef, hc0]
        simp
      exact ⟨p.2.2, hcne⟩
    -- Construct one finite-fiber witness for the remaining prefactor and powers.
    have hne : (z ^ p.1 * u p.2.1 * ∏ g, y g ^ p.2.2 g).coeff ν ≠ 0 := by
      have hh := coeff_constantHom_mul_local (c p)
        (z ^ p.1 * u p.2.1 * ∏ g, y g ^ p.2.2 g) ν
      rw [hh] at hpCoeff
      intro hz
      exact hpCoeff (by rw [hz]; simp)
    rw [mul_assoc] at hne
    have hneSupport : ν ∈ Function.support
        (z ^ p.1 * (u p.2.1 * ∏ g, y g ^ p.2.2 g)).coeff := by
      simpa only [Function.mem_support] using hne
    rcases CoefficientArray.support_mul_subset (z ^ p.1)
        (u p.2.1 * ∏ g, y g ^ p.2.2 g) hneSupport with
      ⟨γ, hγ, δ, hδ, hγδ⟩
    rcases CoefficientArray.support_mul_subset (u p.2.1) (∏ g, y g ^ p.2.2 g) hδ with
      ⟨α, hα, β, hβ, hαβ⟩
    have hγeq : γ = p.1 • μ := by
      have hh := support_pow_subset_singleton z p.1 μ hz hγ
      simpa only [Set.mem_singleton_iff] using hh
    have hword := support_prod_powers_word y p.2.2 hyB β hβ
    rcases hword with ⟨word, hletters, hwordsum, hwordlen⟩
    have hβcl : β ∈ (AddSubmonoid.closure B : Set (FlagExponent m)) := by
      rw [AddSubmonoid.closure_eq_image_sum]
      exact ⟨word, hletters, hwordsum⟩
    change α + β = δ at hαβ
    change γ + δ = ν at hγδ
    have htotal : (p.1 • μ + α) + β = ν := by
      calc
        (p.1 • μ + α) + β = p.1 • μ + (α + β) := by ac_rfl
        _ = p.1 • μ + δ := by rw [hαβ]
        _ = ν := by rw [hγeq] at hγδ; exact hγδ
    have hpair : (α, β) ∈ Set.antidiagonal (Function.support (u p.2.1).coeff)
        (AddSubmonoid.closure B : Set (FlagExponent m)) (ν - p.1 • μ) := by
      refine ⟨hα, hβcl, ?_⟩
      rw [← htotal]
      abel
    have hwordmem : word ∈ Retest.coefficientWords B β :=
      ⟨hletters, hwordsum⟩
    have hκ : p.2.2 ∈ K β := ⟨word, hwordmem, hwordlen.symm⟩
    have hfiber : ((α, β), p.2.2) ∈ Fiber p.1 p.2.1 := by
      apply Set.mem_iUnion.mpr
      refine ⟨(α, β), ?_⟩
      apply Set.mem_iUnion.mpr
      exact ⟨hpair, ⟨p.2.2, hκ, rfl⟩⟩
    have hcand : p ∈ Candidate p.1 p.2.1 := by
      exact ⟨((α, β), p.2.2), hfiber, rfl⟩
    change p ∈ ⋃ N ∈ Ns, Slice N
    exact Set.mem_biUnion hN (Set.mem_biUnion hp' hcand)
  exact ⟨hCoeffFinite, hUnion.mono hSupportUnion⟩

end Hilbert16.AdditiveA
