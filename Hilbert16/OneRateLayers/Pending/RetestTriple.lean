import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.RetestAdd
import Hilbert16.OneRateLayers.Pending.RetestConstant
import Hilbert16.OneRateLayers.Pending.RetestMul
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayTransport
import Hilbert16.Retest.ArrayTransportAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# The retest transport commutes with the formal triple series
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Pointwise
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

private theorem power_support_word (a : FlagArray m n b) (d : ℕ) (ν : FlagExponent m)
    (hν : ν ∈ Function.support (a ^ d).coeff) :
    ∃ w : List (FlagExponent m), w.length = d ∧
      (∀ x ∈ w, x ∈ Function.support a.coeff) ∧ w.sum = ν := by
  induction d generalizing ν with
  | zero =>
      have hzero : ν = 0 := by
        simpa [Function.mem_support, CoefficientArray.coeff_one] using hν
      subst ν
      exact ⟨[], by simp, by simp, by simp⟩
  | succ d ih =>
      have hpow : a ^ (d + 1) = a ^ d * a := by rw [pow_succ]
      rw [hpow] at hν
      obtain ⟨x, hx, y, hy, rfl⟩ := CoefficientArray.support_mul_subset (a ^ d) a hν
      obtain ⟨w, hlen, hletters, hsum⟩ := ih x hx
      refine ⟨w ++ [y], ?_, ?_, ?_⟩
      · simp [hlen]
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hletters z hz
        · simp only [List.mem_singleton] at hz
          subst z
          exact hy
      · simp [List.sum_append, hsum]

private theorem triplePower_support_word
    (ζ Q y : FlagArray m n b) (p : ℕ × ℕ × ℕ) (ν : FlagExponent m)
    (hν : ν ∈ Function.support (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff) :
    ∃ w : List (FlagExponent m), w.length = p.1 + p.2.1 + p.2.2 ∧
      (∀ x ∈ w, x ∈ Function.support ζ.coeff ∪
        (Function.support Q.coeff ∪ Function.support y.coeff)) ∧ w.sum = ν := by
  obtain ⟨x, hx, z, hz, hsum⟩ :=
    CoefficientArray.support_mul_subset (ζ ^ p.1 * Q ^ p.2.1) (y ^ p.2.2) hν
  obtain ⟨xζ, hxζ, xQ, hxQ, hsum₁⟩ :=
    CoefficientArray.support_mul_subset (ζ ^ p.1) (Q ^ p.2.1) hx
  change xζ + xQ = x at hsum₁
  obtain ⟨wζ, hlenζ, hlettersζ, hsumζ⟩ := power_support_word ζ p.1 xζ hxζ
  obtain ⟨wQ, hlenQ, hlettersQ, hsumQ⟩ := power_support_word Q p.2.1 xQ hxQ
  obtain ⟨wy, hleny, hlettersy, hsumy⟩ := power_support_word y p.2.2 z hz
  refine ⟨wζ ++ wQ ++ wy, ?_, ?_, ?_⟩
  · simp [List.length_append, hlenζ, hlenQ, hleny, Nat.add_assoc]
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · exact Set.mem_union_left _ (hlettersζ t ht)
      · exact Set.mem_union_right _ (Set.mem_union_left _ (hlettersQ t ht))
    · exact Set.mem_union_right _ (Set.mem_union_right _ (hlettersy t ht))
  · simp only [List.sum_append, hsumζ, hsumQ, hsumy]
    calc
      xζ + xQ + z = (xζ + xQ) + z := rfl
      _ = x + z := by rw [hsum₁]
      _ = ν := hsum

private theorem triplePower_term_hasFiniteSupport
    (ζ Q y : FlagArray m n b) (hζ : ArrayPositive ζ) (hQ : ArrayPositive Q)
    (hy : ArrayPositive y) (ν : FlagExponent m) :
    {p : ℕ × ℕ × ℕ | (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν ≠ 0}.Finite := by
  let A : Set (FlagExponent m) := Function.support ζ.coeff ∪
    (Function.support Q.coeff ∪ Function.support y.coeff)
  have hA : PrefixLeftFinite A := ζ.prefixLeftFinite.union (Q.prefixLeftFinite.union y.prefixLeftFinite)
  have hApos : ∀ x ∈ A, 0 < x := by
    intro x hx
    rcases Set.mem_or_mem_of_mem_union hx with hx | hx
    · exact hζ x hx
    · rcases Set.mem_or_mem_of_mem_union hx with hx | hx
      · exact hQ x hx
      · exact hy x hx
  let W := (Retest.finite_coefficientWords hA.isPWO hApos ν).toFinset
  let S := W.image List.length
  let N := S.sup id
  have hcube :
      ({p : ℕ × ℕ × ℕ | p.1 ≤ N ∧ p.2.1 ≤ N ∧ p.2.2 ≤ N} : Set (ℕ × ℕ × ℕ)).Finite := by
    have h := (Set.finite_Iic N).prod ((Set.finite_Iic N).prod (Set.finite_Iic N))
    refine h.subset ?_
    intro p hp
    change p.1 ≤ N ∧ p.2.1 ≤ N ∧ p.2.2 ≤ N at hp
    exact hp
  apply hcube.subset
  intro p hp
  change p.1 ≤ N ∧ p.2.1 ≤ N ∧ p.2.2 ≤ N
  have hν : ν ∈ Function.support (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff := by
    simpa [Function.mem_support] using hp
  obtain ⟨w, hlen, hletters, hsum⟩ := triplePower_support_word ζ Q y p ν hν
  have hword : w ∈ Retest.coefficientWords A ν := ⟨hletters, hsum⟩
  have hwordW : w ∈ W := by simpa [W] using hword
  have hmem : p.1 + p.2.1 + p.2.2 ∈ S := by
    apply Finset.mem_image.mpr
    exact ⟨w, hwordW, hlen⟩
  have hbound : p.1 + p.2.1 + p.2.2 ≤ N := by
    exact Finset.le_sup (f := id) hmem
  exact ⟨by omega, by omega, by omega⟩

private theorem tripleTerm_coefficient_hasFiniteSupport
    (ζ Q y : FlagArray m n b) (hζ : ArrayPositive ζ) (hQ : ArrayPositive Q)
    (hy : ArrayPositive y) (c : ℕ → ℕ → ℕ → ComplexOrdinaryGerm b)
    (ν : FlagExponent m) :
    (fun p : ℕ × ℕ × ℕ => c p.1 p.2.1 p.2.2 *
      (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν).HasFiniteSupport := by
  have h := triplePower_term_hasFiniteSupport ζ Q y hζ hQ hy ν
  exact h.subset (by
    intro p hp
    simp only [Function.mem_support, ne_eq] at hp ⊢
    intro hz
    simp [hz] at hp)

private def tripleTerm (c : ℕ → ℕ → ℕ → ComplexOrdinaryGerm b)
    (ζ Q y : FlagArray m n b) (p : ℕ × ℕ × ℕ) : FlagArray m n b :=
  CoefficientArray.constantHom m _ (c p.1 p.2.1 p.2.2) *
    (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2)

private theorem coeff_constantHom_mul_local (r : ComplexOrdinaryGerm b)
    (a : FlagArray m n b) (ν : FlagExponent m) :
    (CoefficientArray.constantHom m _ r * a).coeff ν = r * a.coeff ν := by
  rw [← CoefficientArray.single_zero_exponent, CoefficientArray.coeff_single_mul]
  simp

private theorem tripleTerm_coeff (c : ℕ → ℕ → ℕ → ComplexOrdinaryGerm b)
    (ζ Q y : FlagArray m n b) (p : ℕ × ℕ × ℕ) (ν : FlagExponent m) :
    (tripleTerm c ζ Q y p).coeff ν =
      c p.1 p.2.1 p.2.2 * (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν :=
  coeff_constantHom_mul_local _ _ _

private theorem tripleTerm_support_subset_closure
    (c : ℕ → ℕ → ℕ → ComplexOrdinaryGerm b) (ζ Q y : FlagArray m n b)
    (p : ℕ × ℕ × ℕ) :
    Function.support (tripleTerm c ζ Q y p).coeff ⊆
      AddSubmonoid.closure
        (Function.support ζ.coeff ∪ (Function.support Q.coeff ∪ Function.support y.coeff)) := by
  intro ν hν
  have hcoeff := tripleTerm_coeff c ζ Q y p ν
  change (tripleTerm c ζ Q y p).coeff ν ≠ 0 at hν
  rw [hcoeff] at hν
  have hprod : (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν ≠ 0 := by
    intro hz
    simp [hz] at hν
  obtain ⟨w, _, hw, hwsum⟩ := triplePower_support_word ζ Q y p ν
    (by simpa [Function.mem_support] using hprod)
  rw [AddSubmonoid.closure_eq_image_sum]
  exact ⟨w, hw, hwsum⟩

private theorem tripleSubstitution_coeff
    (c : ℕ → ℕ → ℕ → ComplexOrdinaryGerm b) (ζ Q y : FlagArray m n b)
    (hζ : ArrayPositive ζ) (hQ : ArrayPositive Q) (hy : ArrayPositive y)
    (ν : FlagExponent m) :
    (tripleSubstitution c ζ Q y).coeff ν =
      ∑ᶠ p : ℕ × ℕ × ℕ, c p.1 p.2.1 p.2.2 *
        (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν := by
  let A : Set (FlagExponent m) := Function.support ζ.coeff ∪
    (Function.support Q.coeff ∪ Function.support y.coeff)
  have hA : PrefixLeftFinite A := ζ.prefixLeftFinite.union (Q.prefixLeftFinite.union y.prefixLeftFinite)
  have hApos : ∀ x ∈ A, 0 < x := by
    intro x hx
    rcases Set.mem_or_mem_of_mem_union hx with hx | hx
    · exact hζ x hx
    · rcases Set.mem_or_mem_of_mem_union hx with hx | hx
      · exact hQ x hx
      · exact hy x hx
  let H : AddSubmonoid (FlagExponent m) := AddSubmonoid.closure A
  have hH : PrefixLeftFinite (H : Set (FlagExponent m)) := hA.addSubmonoid_closure hApos
  have hfs :
      (fun p : ℕ × ℕ × ℕ => c p.1 p.2.1 p.2.2 *
        (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν).HasFiniteSupport :=
    tripleTerm_coefficient_hasFiniteSupport ζ Q y hζ hQ hy c ν
  have hsupport : Function.support
      (fun μ : FlagExponent m => ∑ᶠ p : ℕ × ℕ × ℕ,
        c p.1 p.2.1 p.2.2 * (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff μ) ⊆ H := by
    intro μ hμ
    have hμ' : (∑ᶠ p : ℕ × ℕ × ℕ,
        c p.1 p.2.1 p.2.2 * (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff μ) ≠ 0 := hμ
    rw [finsum_eq_sum _ (tripleTerm_coefficient_hasFiniteSupport ζ Q y hζ hQ hy c μ)] at hμ'
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ'
    have hprod : (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff μ ≠ 0 := by
      intro hzero
      simp [hzero] at hpne
    obtain ⟨w, _, hw, hwsum⟩ := triplePower_support_word ζ Q y p μ
      (by simpa [Function.mem_support] using hprod)
    change μ ∈ (AddSubmonoid.closure A : Set (FlagExponent m))
    rw [AddSubmonoid.closure_eq_image_sum]
    exact ⟨w, hw, hwsum⟩
  have hcoeffSupport : PrefixLeftFinite (Function.support
      (fun μ : FlagExponent m => ∑ᶠ p : ℕ × ℕ × ℕ,
        c p.1 p.2.1 p.2.2 * (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff μ)) :=
    hH.mono hsupport
  simp [tripleSubstitution, arrayOfCoeff, hcoeffSupport]

private theorem tripleSubstitution_support_subset_closure
    (c : ℕ → ℕ → ℕ → ComplexOrdinaryGerm b) (ζ Q y : FlagArray m n b)
    (hζ : ArrayPositive ζ) (hQ : ArrayPositive Q) (hy : ArrayPositive y) :
    Function.support (tripleSubstitution c ζ Q y).coeff ⊆
      AddSubmonoid.closure
        (Function.support ζ.coeff ∪ (Function.support Q.coeff ∪ Function.support y.coeff)) := by
  intro ν hν
  change (tripleSubstitution c ζ Q y).coeff ν ≠ 0 at hν
  rw [tripleSubstitution_coeff c ζ Q y hζ hQ hy ν] at hν
  rw [finsum_eq_sum _ (tripleTerm_coefficient_hasFiniteSupport ζ Q y hζ hQ hy c ν)] at hν
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
  apply tripleTerm_support_subset_closure c ζ Q y p
  rw [Function.mem_support, tripleTerm_coeff]
  exact hpne

private theorem coeff_finset_sum {ι : Type*} (I : Finset ι)
    (a : ι → FlagArray m n b) (ν : FlagExponent m) :
    (∑ i ∈ I, a i).coeff ν = ∑ i ∈ I, (a i).coeff ν := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih => simp [hi, ih, CoefficientArray.coeff_add]

private theorem tripleSubstitution_coeff_eq_partial
    (c : ℕ → ℕ → ℕ → ComplexOrdinaryGerm b) (ζ Q y : FlagArray m n b)
    (hζ : ArrayPositive ζ) (hQ : ArrayPositive Q) (hy : ArrayPositive y)
    (I : Finset (ℕ × ℕ × ℕ)) (ν : FlagExponent m)
    (hcover : ∀ p, c p.1 p.2.1 p.2.2 *
      (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν ≠ 0 → p ∈ I) :
    (tripleSubstitution c ζ Q y).coeff ν =
      (∑ p ∈ I, tripleTerm c ζ Q y p).coeff ν := by
  rw [tripleSubstitution_coeff c ζ Q y hζ hQ hy ν]
  let f (p : ℕ × ℕ × ℕ) := c p.1 p.2.1 p.2.2 *
    (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν
  have hf : f.HasFiniteSupport := tripleTerm_coefficient_hasFiniteSupport ζ Q y hζ hQ hy c ν
  have hsubset : hf.toFinset ⊆ I := by
    intro p hp
    apply hcover
    exact hf.mem_toFinset.mp hp
  calc
    ∑ᶠ p, f p = ∑ p ∈ hf.toFinset, f p := finsum_eq_sum _ hf
    _ = ∑ p ∈ I, f p := by
      apply Finset.sum_subset hsubset
      intro p hp hnot
      have hzero : f p = 0 := by
        by_contra hne
        exact hnot (hf.mem_toFinset.2 hne)
      simp [hzero]
    _ = (∑ p ∈ I, tripleTerm c ζ Q y p).coeff ν := by
      rw [coeff_finset_sum]
      simp [f, tripleTerm_coeff]

private theorem complexChartWrap_support
    {Context : Type*} {chart : Retest.OrdinaryChart Context}
    (f : FlagExponent m → ComplexOrdinaryGerm chart.point) :
    Function.support (fun α => (⟨f α⟩ : ComplexChartGerm chart)) =
      Function.support f := by
  ext α
  change (⟨f α⟩ : ComplexChartGerm chart) ≠ 0 ↔ f α ≠ 0
  constructor
  · intro h hz
    exact h (ComplexChartGerm.ext hz)
  · intro h hz
    have hg := congrArg ComplexChartGerm.germ hz
    exact h hg

private theorem complexChartGerm_germ_sum
    (chart : Retest.OrdinaryChart Unit) {ι : Type*}
    (I : Finset ι) (f : ι → ComplexChartGerm chart) :
    (∑ i ∈ I, f i).germ = ∑ i ∈ I, (f i).germ := by
  change (ComplexChartGerm.ringEquiv chart) (∑ i ∈ I, f i) = _
  exact (ComplexChartGerm.ringEquiv chart).map_sum f I

private theorem positiveClosure_nonneg {r : ℕ} {A : Set (FlagExponent r)}
    (hpos : ∀ x ∈ A, 0 < x) {x : FlagExponent r}
    (hx : x ∈ AddSubmonoid.closure A) : 0 ≤ x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => exact (hpos x hx).le
  | zero => exact le_rfl
  | add x y _ _ ihx ihy => exact add_nonneg ihx ihy

private theorem retestTaylor_rawSupport_eq
    (R : RetestCoordinates D D') (sign : Bool) (a : FlagArray m n b) :
    (retestTaylor R (fun _ => a)).rawSupport sign =
      R.insertion.map '' Function.support a.coeff := by
  classical
  let d : Retest.OrdinaryChart Unit := { context := (), dimension := n, point := b }
  let T := retestTaylor R (fun _ => a)
  calc
    T.rawSupport sign = R.insertion.map ''
        Function.support (fun α => (⟨a.coeff α⟩ : ComplexChartGerm d)) := by
      change Function.support (R.insertion.seriesRingHom
          (pairedArrayInChart () (fun _ => a) sign).toHahnSeries).coeff = _
      rw [R.insertion.coeff_seriesRingHom, R.insertion.support_extendCoefficients]
      rfl
    _ = R.insertion.map '' Function.support a.coeff := by
      exact congrArg (fun S => R.insertion.map '' S)
        (complexChartWrap_support (chart :=
          ({ context := (), dimension := n, point := b } : Retest.OrdinaryChart Unit)) a.coeff)

private theorem retestTaylor_germSupport_subset
    (R : RetestCoordinates D D') (sign : Bool) (a : FlagArray m n b) :
    Function.support (fun ν => ((retestTaylor R (fun _ => a)).apply sign ν).germ) ⊆
      (retestTaylor R (fun _ => a)).rawSupport sign +
        (AddSubmonoid.closure ((retestTaylor R (fun _ => a)).incrementSupport sign) :
          Set (FlagExponent m')) := by
  classical
  let T := retestTaylor R (fun _ => a)
  have hTSupport : Function.support (T.apply sign) ⊆
      T.rawSupport sign + (AddSubmonoid.closure (T.incrementSupport sign) :
        Set (FlagExponent m')) := by
    change Function.support (Retest.extractTaylorCoefficient (T.raw_left_finite sign)
      (T.increment_left_finite sign) (T.increment_positive sign)
      (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2
        ((T.insertion.seriesRingHom
          (pairedArrayInChart () (fun _ => a) sign).toHahnSeries).coeff p.1))) ⊆ _
    exact Retest.support_extractTaylorCoefficient_subset (T.raw_left_finite sign)
      (T.increment_left_finite sign) (T.increment_positive sign)
      (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2
        ((T.insertion.seriesRingHom
          (pairedArrayInChart () (fun _ => a) sign).toHahnSeries).coeff p.1))
  have hgermSupport : Function.support (fun ν => (T.apply sign ν).germ) ⊆
      T.rawSupport sign + (AddSubmonoid.closure (T.incrementSupport sign) :
        Set (FlagExponent m')) := by
    intro x hx
    change (T.apply sign x).germ ≠ 0 at hx
    have hne : T.apply sign x ≠ 0 := by
      intro hz
      exact hx (by rw [hz]; rfl)
    exact hTSupport hne
  exact hgermSupport

private theorem retestTransport_coeff_formula
    (R : RetestCoordinates D D') (sign : Bool) (a : FlagArray m n b)
    (ν : FlagExponent m') :
    (retestTransport R sign a).coeff ν =
      ((retestTaylor R (fun _ => a)).apply sign ν).germ := by
  classical
  let T := retestTaylor R (fun _ => a)
  have hleft : PrefixLeftFinite (T.rawSupport sign +
      (AddSubmonoid.closure (T.incrementSupport sign) : Set (FlagExponent m'))) :=
    (T.raw_left_finite sign).add
      ((T.increment_left_finite sign).addSubmonoid_closure (T.increment_positive sign))
  have hPLF : PrefixLeftFinite (Function.support (fun ν => (T.apply sign ν).germ)) :=
    hleft.mono (retestTaylor_germSupport_subset R sign a)
  unfold retestTransport
  unfold arrayOfCoeff
  rw [dif_pos hPLF]

private theorem retestTransport_positive
    (R : RetestCoordinates D D') (sign : Bool) (a : FlagArray m n b)
    (ha : ArrayPositive a) : ArrayPositive (retestTransport R sign a) := by
  intro ν hν
  have hcoeff : (retestTransport R sign a).coeff ν ≠ 0 := hν
  rw [retestTransport_coeff_formula R sign a ν] at hcoeff
  let T := retestTaylor R (fun _ => a)
  have hT : (T.apply sign) ν ≠ 0 := by
    intro hz
    exact hcoeff (by rw [hz]; rfl)
  have hsumSupport : ν ∈ T.rawSupport sign +
      (AddSubmonoid.closure (T.incrementSupport sign) : Set (FlagExponent m')) :=
    retestTaylor_germSupport_subset R sign a (by
      change (T.apply sign ν).germ ≠ 0
      exact hcoeff)
  have hrawSupport := retestTaylor_rawSupport_eq R sign a
  rcases hsumSupport with ⟨raw, hraw, inc, hinc, hsum⟩
  rw [hrawSupport] at hraw
  obtain ⟨α, hα, rfl⟩ := hraw
  have hαpos := ha α hα
  have hmapPos : 0 < R.insertion.map α := by
    have hlt := R.insertion.orderEmbedding.strictMono hαpos
    change R.insertion.map 0 < R.insertion.map α at hlt
    have hzero : R.insertion.map 0 = 0 := R.insertion.addMonoidHom.map_zero
    rw [hzero] at hlt
    exact hlt
  have hincNonneg : 0 ≤ inc := positiveClosure_nonneg (T.increment_positive sign) hinc
  have hrawle : R.insertion.map α ≤ R.insertion.map α + inc := by
    calc
      R.insertion.map α = R.insertion.map α + 0 := (add_zero _).symm
      _ ≤ R.insertion.map α + inc := by
        simpa using (le_add_of_nonneg_right hincNonneg :
          R.insertion.map α ≤ R.insertion.map α + inc)
  have hνpos : 0 < ν := by
    rw [← hsum]
    exact lt_of_lt_of_le hmapPos hrawle
  exact hνpos

private noncomputable def retestTransportAtBound
    (R : RetestCoordinates D D') (sign : Bool) (H : Set (FlagExponent m))
    (hH : PrefixLeftFinite H) (a : FlagArray m n b) :
    FlagExponent m' → ComplexOrdinaryGerm b' := by
  classical
  let d : Retest.OrdinaryChart Unit := { context := (), dimension := n, point := b }
  let T := retestTaylor R (fun _ => a)
  let A := R.insertion.map '' H
  have hA : PrefixLeftFinite A := R.insertion.prefixLeftFinite hH
  exact fun ν =>
    ((Retest.coefficientTransport hA (T.increment_left_finite sign)
      (T.increment_positive sign)
      (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
      (T.insertion.extendCoefficients
        (fun α => (⟨a.coeff α⟩ : ComplexChartGerm d))) ν).germ)

private theorem retestTransport_coeff_at_bound
    (R : RetestCoordinates D D') (sign : Bool) (H : Set (FlagExponent m))
    (hH : PrefixLeftFinite H) (a : FlagArray m n b)
    (hsource : Function.support a.coeff ⊆ H) (ν : FlagExponent m') :
    (retestTransport R sign a).coeff ν = retestTransportAtBound R sign H hH a ν := by
  classical
  let d : Retest.OrdinaryChart Unit := { context := (), dimension := n, point := b }
  let T := retestTaylor R (fun _ => a)
  let A := R.insertion.map '' H
  have hA : PrefixLeftFinite A := R.insertion.prefixLeftFinite hH
  have hchart : Function.support (fun α => (⟨a.coeff α⟩ : ComplexChartGerm d)) ⊆ H := by
    rw [complexChartWrap_support]
    exact hsource
  have hraw : Function.support (T.insertion.extendCoefficients
      (fun α => (⟨a.coeff α⟩ : ComplexChartGerm d))) ⊆ A := by
    rw [T.insertion.support_extendCoefficients]
    exact Set.image_mono hchart
  have hrawActual : Function.support (T.insertion.extendCoefficients
      (fun α => (⟨a.coeff α⟩ : ComplexChartGerm d))) ⊆ T.rawSupport sign := by
    rw [T.insertion.support_extendCoefficients, retestTaylor_rawSupport_eq R sign a]
    exact Set.image_mono (complexChartWrap_support (chart := d) a.coeff).subset
  rw [retestTransport_coeff_formula R sign a ν, T.apply_eq_operator]
  change (T.operator (fun _ α => (⟨a.coeff α⟩ : ComplexChartGerm d)) sign ν).germ = _
  apply congrArg ComplexChartGerm.germ
  have hct := Retest.coefficientTransport_raw_independent (T.raw_left_finite sign) hA
    (T.increment_left_finite sign) (T.increment_positive sign)
    (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
    (T.insertion.extendCoefficients (fun α => (⟨a.coeff α⟩ : ComplexChartGerm d)))
    hrawActual hraw
  change (Retest.coefficientTransport (T.raw_left_finite sign)
      (T.increment_left_finite sign) (T.increment_positive sign)
      (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
      (T.insertion.extendCoefficients (fun α => (⟨a.coeff α⟩ : ComplexChartGerm d))) ν) =
    (Retest.coefficientTransport hA (T.increment_left_finite sign) (T.increment_positive sign)
      (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
      (T.insertion.extendCoefficients (fun α => (⟨a.coeff α⟩ : ComplexChartGerm d))) ν)
  exact congrFun hct ν

private theorem flagConstant_one_local {r s : ℕ} {b : Space s} :
    flagConstant r (b := b) (fun _ => (1 : ℂ)) = 1 := by
  classical
  unfold flagConstant
  have h : ordinaryGermAt b (fun _ => (1 : ℂ)) = 1 := by
    have hconst : ComplexOrdinaryGerm.ofFun (x := b)
        (fun _ : Space s => (1 : ℂ)) analyticAt_const =
          (1 : ComplexOrdinaryGerm b) := by
      apply Subtype.ext
      rfl
    change (if h : AnalyticAt ℝ (fun _ : Space s => (1 : ℂ)) b then
      ComplexOrdinaryGerm.ofFun (x := b) (fun _ : Space s => (1 : ℂ)) h else 0) =
        (1 : ComplexOrdinaryGerm b)
    rw [dif_pos analyticAt_const]
    exact hconst
  rw [h]
  exact map_one (CoefficientArray.constantHom r _)

private theorem retestTransport_one_local
    (R : RetestCoordinates D D') (sign : Bool) :
    retestTransport R sign (1 : FlagArray m n b) = 1 := by
  have h := retestTransport_constant R sign (1 : ℂ)
  rw [flagConstant_one_local (r := m) (b := b),
    flagConstant_one_local (r := m') (b := b')] at h
  exact h

private theorem retestTransport_pow_local
    (R : RetestCoordinates D D') (sign : Bool) (a : FlagArray m n b) (d : ℕ) :
    retestTransport R sign (a ^ d) = (retestTransport R sign a) ^ d := by
  induction d with
  | zero => simp [retestTransport_one_local]
  | succ d ih => rw [pow_succ, retestTransport_mul, ih, pow_succ]

private theorem retestTransport_tripleTerm
    (R : RetestCoordinates D D') (sign : Bool)
    (c : ℕ → ℕ → ℕ → ComplexOrdinaryGerm b)
    (c' : ℕ → ℕ → ℕ → ComplexOrdinaryGerm b')
    (hc : ∀ i l j, retestTransport R sign (CoefficientArray.constantHom m _ (c i l j)) =
      CoefficientArray.constantHom m' _ (c' i l j))
    (ζ Q y : FlagArray m n b) (p : ℕ × ℕ × ℕ) :
    retestTransport R sign (tripleTerm c ζ Q y p) =
      tripleTerm c' (retestTransport R sign ζ) (retestTransport R sign Q)
        (retestTransport R sign y) p := by
  have hprod : retestTransport R sign (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2) =
      retestTransport R sign ζ ^ p.1 * retestTransport R sign Q ^ p.2.1 *
        retestTransport R sign y ^ p.2.2 := by
    rw [retestTransport_mul, retestTransport_mul,
      retestTransport_pow_local R sign ζ p.1,
      retestTransport_pow_local R sign Q p.2.1,
      retestTransport_pow_local R sign y p.2.2]
  calc
    _ = retestTransport R sign (CoefficientArray.constantHom m _
          (c p.1 p.2.1 p.2.2)) *
        retestTransport R sign (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2) :=
      retestTransport_mul R sign _ _
    _ = CoefficientArray.constantHom m' _ (c' p.1 p.2.1 p.2.2) *
        (retestTransport R sign ζ ^ p.1 * retestTransport R sign Q ^ p.2.1 *
          retestTransport R sign y ^ p.2.2) := by rw [hc, hprod]
    _ = _ := rfl

/- Proof sketch. Both sides are coefficientwise finite sums. Positivity: all exponents of `ζ^i Q^l y^j` lie in `AddSubmonoid.closure (supp ζ ∪ supp Q ∪ supp y)`, prefix left finite (`Retest.PrefixLeftFinite.addSubmonoid_closure`), and for each exponent only finitely many triples contribute (finite representations in a positive PWO cone, `Retest.finite_coefficientWords`); likewise for the transported arrays, which are positive because the increments are positive and insertion is order preserving. The transport coefficient at `ν` reads only finitely many raw exponents `≤ ν`, so it commutes with these locally finite sums; on each finite partial sum use `retestTransport_add`, `retestTransport_mul` and `hc`. -/
/-- The retest transport commutes with the formal triple series in strictly positive arrays, when it maps each coefficient constant to the corresponding constant. -/
theorem retestTransport_tripleSubstitution (R : RetestCoordinates D D') (sign : Bool)
    (c : ℕ → ℕ → ℕ → ComplexOrdinaryGerm b) (c' : ℕ → ℕ → ℕ → ComplexOrdinaryGerm b')
    (ζ Q y : FlagArray m n b) (hζ : ArrayPositive ζ) (hQ : ArrayPositive Q) (hy : ArrayPositive y)
    (hc : ∀ i l j, retestTransport R sign (CoefficientArray.constantHom m _ (c i l j)) =
      CoefficientArray.constantHom m' _ (c' i l j)) :
    retestTransport R sign (tripleSubstitution c ζ Q y) =
      tripleSubstitution c' (retestTransport R sign ζ) (retestTransport R sign Q)
        (retestTransport R sign y) := by
  classical
  apply CoefficientArray.ext
  funext ν
  let ζ' := retestTransport R sign ζ
  let Q' := retestTransport R sign Q
  let y' := retestTransport R sign y
  have hζ' : ArrayPositive ζ' := retestTransport_positive R sign ζ hζ
  have hQ' : ArrayPositive Q' := retestTransport_positive R sign Q hQ
  have hy' : ArrayPositive y' := retestTransport_positive R sign y hy
  let A₀ : Set (FlagExponent m) := Function.support ζ.coeff ∪
    (Function.support Q.coeff ∪ Function.support y.coeff)
  have hA₀ : PrefixLeftFinite A₀ :=
    ζ.prefixLeftFinite.union (Q.prefixLeftFinite.union y.prefixLeftFinite)
  have hA₀pos : ∀ x ∈ A₀, 0 < x := by
    intro x hx
    rcases Set.mem_or_mem_of_mem_union hx with hx | hx
    · exact hζ x hx
    · rcases Set.mem_or_mem_of_mem_union hx with hx | hx
      · exact hQ x hx
      · exact hy x hx
  let H₀ : Set (FlagExponent m) := AddSubmonoid.closure A₀
  have hH₀ : PrefixLeftFinite H₀ := hA₀.addSubmonoid_closure hA₀pos
  have hsource : Function.support (tripleSubstitution c ζ Q y).coeff ⊆ H₀ := by
    exact tripleSubstitution_support_subset_closure c ζ Q y hζ hQ hy
  let A := R.insertion.map '' H₀
  have hA : PrefixLeftFinite A := R.insertion.prefixLeftFinite hH₀
  let T₀ := retestTaylor R (fun _ => (0 : FlagArray m n b))
  let B := T₀.incrementSupport sign
  let hB : PrefixLeftFinite B := T₀.increment_left_finite sign
  let hBpos : ∀ x ∈ B, 0 < x := T₀.increment_positive sign
  have hK := Retest.finite_taylorCoefficientFiber hA hB hBpos ν
  let K := hK.toFinset
  let I₀ : Finset (ℕ × ℕ × ℕ) := K.biUnion fun q =>
    if hpre : ∃ α : FlagExponent m, R.insertion.map α = q.1 then
      (triplePower_term_hasFiniteSupport ζ Q y hζ hQ hy
        (Classical.choose hpre)).toFinset
    else ∅
  have hI₁finite := triplePower_term_hasFiniteSupport ζ' Q' y' hζ' hQ' hy' ν
  let I₁ := hI₁finite.toFinset
  let I := I₀ ∪ I₁
  let d : Retest.OrdinaryChart Unit := { context := (), dimension := n, point := b }
  let raw (a : FlagArray m n b) : FlagExponent m' → ComplexChartGerm d :=
    R.insertion.extendCoefficients (fun α => (⟨a.coeff α⟩ : ComplexChartGerm d))
  let T := retestTaylor R (fun _ => (0 : FlagArray m n b))
  let cChart : Retest.OrdinaryChart Unit := { context := (), dimension := n', point := b' }
  let weight (q : FlagExponent m' × List (FlagExponent m')) :
      ComplexChartGerm d →+ ComplexChartGerm cChart :=
    coordinateTaylorJet T.ordinary (T.increment sign) q.2
  have hcoverSource (q : FlagExponent m' × List (FlagExponent m')) (hq : q ∈ K)
      (α : FlagExponent m) (hmap : R.insertion.map α = q.1)
      (p : ℕ × ℕ × ℕ) (hp : c p.1 p.2.1 p.2.2 *
        (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff α ≠ 0) : p ∈ I := by
    have hprod : (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff α ≠ 0 := by
      intro hz
      simp [hz] at hp
    have hpre : ∃ α' : FlagExponent m, R.insertion.map α' = q.1 := ⟨α, hmap⟩
    have hchoose : Classical.choose hpre = α := by
      apply R.insertion.orderEmbedding.injective
      calc
        R.insertion.map (Classical.choose hpre) = q.1 := Classical.choose_spec hpre
        _ = R.insertion.map α := hmap.symm
    have hfiniteLocal := triplePower_term_hasFiniteSupport ζ Q y hζ hQ hy
      (Classical.choose hpre)
    have hprod' : (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff
        (Classical.choose hpre) ≠ 0 := by
      simpa [hchoose] using hprod
    have hpLocal : p ∈ hfiniteLocal.toFinset := by
      rw [hfiniteLocal.mem_toFinset]
      exact hprod'
    have hpI₀ : p ∈ I₀ := by
      dsimp [I₀]
      exact Finset.mem_biUnion.mpr ⟨q, hq, by simp [hpre, hpLocal]⟩
    exact Finset.mem_union_left I₁ hpI₀
  have hcoverTarget (p : ℕ × ℕ × ℕ) (hp : c' p.1 p.2.1 p.2.2 *
      (ζ' ^ p.1 * Q' ^ p.2.1 * y' ^ p.2.2).coeff ν ≠ 0) : p ∈ I := by
    have hprod : (ζ' ^ p.1 * Q' ^ p.2.1 * y' ^ p.2.2).coeff ν ≠ 0 := by
      intro hz
      simp [hz] at hp
    have hpI₁ : p ∈ I₁ := by
      change p ∈ hI₁finite.toFinset
      rw [hI₁finite.mem_toFinset]
      exact hprod
    exact Finset.mem_union_right I₀ hpI₁
  have hpartial (q : FlagExponent m' × List (FlagExponent m')) (hq : q ∈ K)
      (α : FlagExponent m) (hmap : R.insertion.map α = q.1) :
      (tripleSubstitution c ζ Q y).coeff α =
        (∑ p ∈ I, tripleTerm c ζ Q y p).coeff α := by
    apply tripleSubstitution_coeff_eq_partial c ζ Q y hζ hQ hy I α
    intro p hp
    exact hcoverSource q hq α hmap p hp
  have hqmem (q : FlagExponent m' × List (FlagExponent m')) (hq : q ∈ K) :
      q ∈ Retest.taylorCoefficientFiber A B ν := by
    exact hK.mem_toFinset.mp hq
  have hrawEq (q : FlagExponent m' × List (FlagExponent m')) (hq : q ∈ K) :
      raw (tripleSubstitution c ζ Q y) q.1 =
        ∑ p ∈ I, raw (tripleTerm c ζ Q y p) q.1 := by
    obtain ⟨α, hα, hmap⟩ :=
      (Set.mem_image R.insertion.map H₀ q.1).mp (hqmem q hq).1
    have hrawAt (a : FlagArray m n b) :
        raw a (R.insertion.map α) = (⟨a.coeff α⟩ : ComplexChartGerm d) := by
      change Function.extend R.insertion.map
        (fun α => (⟨a.coeff α⟩ : ComplexChartGerm d)) 0
        (R.insertion.map α) = _
      exact R.insertion.orderEmbedding.injective.extend_apply _ _ α
    calc
      raw (tripleSubstitution c ζ Q y) q.1 =
          raw (tripleSubstitution c ζ Q y) (R.insertion.map α) := by rw [hmap]
      _ = (⟨(tripleSubstitution c ζ Q y).coeff α⟩ : ComplexChartGerm d) := hrawAt _
      _ = ∑ p ∈ I, (⟨(tripleTerm c ζ Q y p).coeff α⟩ : ComplexChartGerm d) := by
        apply ComplexChartGerm.ext
        calc
          (tripleSubstitution c ζ Q y).coeff α =
              (∑ p ∈ I, tripleTerm c ζ Q y p).coeff α := hpartial q hq α hmap
          _ = ∑ p ∈ I, (tripleTerm c ζ Q y p).coeff α :=
            coeff_finset_sum I (fun p => tripleTerm c ζ Q y p) α
          _ = (∑ p ∈ I, (⟨(tripleTerm c ζ Q y p).coeff α⟩ : ComplexChartGerm d)).germ :=
            (complexChartGerm_germ_sum d I (fun p => (⟨(tripleTerm c ζ Q y p).coeff α⟩ :
              ComplexChartGerm d))).symm
      _ = ∑ p ∈ I, raw (tripleTerm c ζ Q y p) q.1 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [← hmap]
        exact (hrawAt (tripleTerm c ζ Q y p)).symm
  have hAtBound (a : FlagArray m n b) :
      retestTransportAtBound R sign H₀ hH₀ a ν =
        ∑ q ∈ K, (weight q (raw a q.1)).germ := by
    change (Retest.extractTaylorCoefficient hA hB hBpos
      (fun q => weight q (raw a q.1)) ν).germ = _
    unfold Retest.extractTaylorCoefficient
    change (∑ q ∈ K, weight q (raw a q.1)).germ = _
    exact complexChartGerm_germ_sum cChart K (fun q => weight q (raw a q.1))
  have hinterchange :
      retestTransportAtBound R sign H₀ hH₀ (tripleSubstitution c ζ Q y) ν =
        ∑ p ∈ I, retestTransportAtBound R sign H₀ hH₀
          (tripleTerm c ζ Q y p) ν := by
    calc
      _ = ∑ q ∈ K, (weight q (raw (tripleSubstitution c ζ Q y) q.1)).germ :=
        hAtBound _
      _ = ∑ q ∈ K, ∑ p ∈ I, (weight q (raw (tripleTerm c ζ Q y p) q.1)).germ := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [hrawEq q hq]
        calc
          (weight q (∑ p ∈ I, raw (tripleTerm c ζ Q y p) q.1)).germ =
              (∑ p ∈ I, weight q (raw (tripleTerm c ζ Q y p) q.1)).germ :=
            congrArg ComplexChartGerm.germ
              (map_sum (weight q) (fun p => raw (tripleTerm c ζ Q y p) q.1) I)
          _ = ∑ p ∈ I, (weight q (raw (tripleTerm c ζ Q y p) q.1)).germ :=
            complexChartGerm_germ_sum cChart I
              (fun p => weight q (raw (tripleTerm c ζ Q y p) q.1))
      _ = ∑ p ∈ I, ∑ q ∈ K, (weight q (raw (tripleTerm c ζ Q y p) q.1)).germ := by
        rw [Finset.sum_comm]
      _ = ∑ p ∈ I, retestTransportAtBound R sign H₀ hH₀
          (tripleTerm c ζ Q y p) ν := by
        apply Finset.sum_congr rfl
        intro p hp
        exact (hAtBound (tripleTerm c ζ Q y p)).symm
  calc
    (retestTransport R sign (tripleSubstitution c ζ Q y)).coeff ν =
        retestTransportAtBound R sign H₀ hH₀ (tripleSubstitution c ζ Q y) ν :=
      retestTransport_coeff_at_bound R sign H₀ hH₀ (tripleSubstitution c ζ Q y)
        hsource ν
    _ = ∑ p ∈ I, retestTransportAtBound R sign H₀ hH₀
          (tripleTerm c ζ Q y p) ν := hinterchange
    _ = ∑ p ∈ I, (retestTransport R sign (tripleTerm c ζ Q y p)).coeff ν := by
      apply Finset.sum_congr rfl
      intro p hp
      symm
      exact retestTransport_coeff_at_bound R sign H₀ hH₀ (tripleTerm c ζ Q y p)
        (tripleTerm_support_subset_closure c ζ Q y p) ν
    _ = ∑ p ∈ I, (tripleTerm c' ζ' Q' y' p).coeff ν := by
      apply Finset.sum_congr rfl
      intro p hp
      exact congrArg (fun a : FlagArray m' n' b' => a.coeff ν)
        (retestTransport_tripleTerm R sign c c' hc ζ Q y p)
    _ = (tripleSubstitution c' ζ' Q' y').coeff ν := by
      simpa only [coeff_finset_sum] using
        (tripleSubstitution_coeff_eq_partial c' ζ' Q' y' hζ' hQ' hy' I ν hcoverTarget).symm

end Hilbert16.OneRateLayers
