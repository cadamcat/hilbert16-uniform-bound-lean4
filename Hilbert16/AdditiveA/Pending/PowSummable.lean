import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
/-!
# Powers of a strictly positive array are summable
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Let `A = support x.coeff` (prefix left finite: `x.prefixLeftFinite`, positive by
`hx`). By `Retest.support_mul_subset` and induction, `support (x ^ i).coeff` is contained in the
set of sums of words of length `i` in `A`, inside `AddSubmonoid.closure A`, which is prefix left
finite (`Retest.PrefixLeftFinite.addSubmonoid_closure`); so is the union (`PrefixLeftFinite.mono`).
For fixed `ν`, every `i` with `(x ^ i).coeff ν ≠ 0` is the length of a word in
`Retest.coefficientWords A ν`, which is finite (`Retest.finite_coefficientWords` with
`PrefixLeftFinite.isPWO`). -/

private theorem support_pow_subset_closure (x : FlagArray m n b) :
    ∀ i : ℕ,
      Function.support (x ^ i).coeff ⊆
        (AddSubmonoid.closure (Function.support x.coeff) : Set (FlagExponent m)) := by
  intro i
  induction i with
  | zero =>
      intro ν hν
      change (x ^ 0).coeff ν ≠ 0 at hν
      by_cases hν0 : ν = 0
      · subst ν
        exact (AddSubmonoid.closure (Function.support x.coeff)).zero_mem
      · have hcoeff : (1 : FlagArray m n b).coeff ν ≠ 0 := by
          simpa only [pow_zero] using hν
        simp [CoefficientArray.coeff_one, hν0] at hcoeff
  | succ i ih =>
      rw [pow_succ]
      intro ν hν
      rcases CoefficientArray.support_mul_subset (x ^ i) x hν with
        ⟨left, hleft, right, hright, rfl⟩
      exact (AddSubmonoid.closure (Function.support x.coeff)).add_mem
        (ih hleft) (AddSubmonoid.subset_closure hright)

private theorem pow_coeff_mem_coefficientWords (x : FlagArray m n b) :
    ∀ i : ℕ, ∀ ν : FlagExponent m, (x ^ i).coeff ν ≠ 0 →
      ∃ w : List (FlagExponent m),
        w ∈ Hilbert16.Retest.coefficientWords (Function.support x.coeff) ν ∧
          w.length = i := by
  intro i
  induction i with
  | zero =>
      intro ν hν
      change (x ^ 0).coeff ν ≠ 0 at hν
      have hν0 : ν = 0 := by
        by_contra hν0
        have hcoeff : (1 : FlagArray m n b).coeff ν ≠ 0 := by
          simpa only [pow_zero] using hν
        simp [CoefficientArray.coeff_one, hν0] at hcoeff
      subst ν
      refine ⟨[], ?_, rfl⟩
      simp [Hilbert16.Retest.coefficientWords]
  | succ i ih =>
      intro ν hν
      rw [pow_succ] at hν
      rcases CoefficientArray.support_mul_subset (x ^ i) x hν with
        ⟨left, hleft, right, hright, hsum⟩
      change (x ^ i).coeff left ≠ 0 at hleft
      change right ∈ Function.support x.coeff at hright
      obtain ⟨w, hw, hlen⟩ := ih left hleft
      refine ⟨w ++ [right], ?_, ?_⟩
      · change (∀ a ∈ w ++ [right], a ∈ Function.support x.coeff) ∧
          (w ++ [right]).sum = ν
        constructor
        · intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hw.1 a ha
          · have ha' : a = right := by simpa using ha
            rw [ha']
            exact hright
        · calc
            (w ++ [right]).sum = w.sum + right := by simp
            _ = left + right := by rw [hw.2]
            _ = ν := hsum
      · simp [hlen]

/-- The powers of a strictly positive formal array form a summable family. -/
theorem arraySummable_pow_of_positive (x : FlagArray m n b) (hx : ArrayPositive x) :
    ArraySummable fun i : ℕ => x ^ i := by
  let A : Set (FlagExponent m) := Function.support x.coeff
  have hA : PrefixLeftFinite A := by
    simpa [A] using x.prefixLeftFinite
  have hpos : ∀ a ∈ A, 0 < a := by
    intro a ha
    exact hx a (by simpa [A] using ha)
  have hclosure : PrefixLeftFinite (AddSubmonoid.closure A : Set (FlagExponent m)) :=
    hA.addSubmonoid_closure hpos
  change (∀ ν, {i | (x ^ i).coeff ν ≠ 0}.Finite) ∧
    PrefixLeftFinite (⋃ i, Function.support (x ^ i).coeff)
  constructor
  · intro ν
    have hwords :=
      Hilbert16.Retest.finite_coefficientWords hA.isPWO hpos ν
    apply hwords.image List.length |>.subset
    intro i hi
    change (x ^ i).coeff ν ≠ 0 at hi
    obtain ⟨w, hw, hlen⟩ := pow_coeff_mem_coefficientWords x i ν hi
    exact ⟨w, by simpa [A] using hw, hlen⟩
  · apply hclosure.mono
    intro ν hν
    rcases Set.mem_iUnion.mp hν with ⟨i, hi⟩
    exact support_pow_subset_closure x i (by simpa [A] using hi)

end Hilbert16.AdditiveA
