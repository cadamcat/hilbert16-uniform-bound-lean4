import Hilbert16.AdditiveA.Pending.ExponentLeading
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Retest.PrefixSupport
/-!
# Exponents of diverging linear forms along a flag sequence are positive
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `v ≠ 0` (else the sum is identically `0`). Let `j₀` be the first index with
`v j₀ ≠ 0` (`Finset.min'` of the support). Write the sum as
`A.scale q j₀ * (v j₀ + ∑_{j > j₀} v j * (A.scale q j / A.scale q j₀))`; the ratios tend to `0`
(`A.hierarchy`) and `A.scale q j₀ → ∞` (`A.diverges`). If `v j₀ < 0` the sum tends to `-∞`,
contradicting `h`; so `0 < v j₀` and `exponent_positive_of_leading` applies. -/
private theorem exponent_positive_of_first_nonzero_coordinate :
    ∀ (m : ℕ) (v : Space m) (j : Fin m), 0 < v j →
      (∀ l, l < j → v l = 0) → 0 < exponentOfCoordinates m v := by
  intro m
  induction m with
  | zero =>
      intro v j
      exact Fin.elim0 j
  | succ m ih =>
      intro v j hj hbefore
      change toLex (0, 0) < toLex (v 0, exponentOfCoordinates m (Fin.tail v))
      by_cases hj0 : j = 0
      · subst j
        apply Prod.Lex.toLex_lt_toLex.mpr
        exact Or.inl (by simpa using hj)
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero (by
          intro hval
          exact hj0 (Fin.ext hval))
        have hhead : v 0 = 0 := hbefore 0 (by simpa using hjpos)
        let j' : Fin m := ⟨j.val - 1, by omega⟩
        have hj' : j'.succ = j := by
          apply Fin.ext
          simp [j']
          omega
        have htailpos : 0 < (Fin.tail v) j' := by
          simpa [Fin.tail, hj'] using hj
        have htailbefore : ∀ l, l < j' → (Fin.tail v) l = 0 := by
          intro l hl
          have hls : l.succ < j := by
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hl
          exact hbefore l.succ hls
        have htail := ih (Fin.tail v) j' htailpos htailbefore
        rw [hhead]
        apply Prod.Lex.toLex_lt_toLex.mpr
        exact Or.inr ⟨rfl, htail⟩

/-- A real exponent tuple whose linear form in the scales of a flag sequence diverges to
`+∞` is positive in the lexicographic flag order. -/
theorem flag_exponent_positive (A : FlagSequence F) (v : Space m)
    (h : Tendsto (fun q => ∑ j, v j * A.scale q j) atTop atTop) :
    0 < exponentOfCoordinates m v := by
  classical
  have hv : v ≠ 0 := by
    intro hv
    have hevent := h.eventually_gt_atTop (1 : ℝ)
    simp [hv] at hevent
    obtain ⟨N, hN⟩ := hevent
    have hbad := hN N le_rfl
    norm_num at hbad
  let support : Finset (Fin m) := Finset.univ.filter fun j => v j ≠ 0
  have hsupport : support.Nonempty := by
    by_contra hne
    have hzero : ∀ j, v j = 0 := by
      intro j
      by_contra hj
      have : j ∈ support := by simp [support, hj]
      exact hne ⟨j, this⟩
    exact hv (funext hzero)
  let j₀ : Fin m := support.min' hsupport
  have hj₀mem : j₀ ∈ support := support.min'_mem hsupport
  have hj₀ne : v j₀ ≠ 0 := (Finset.mem_filter.mp hj₀mem).2
  have hbefore : ∀ j, j < j₀ → v j = 0 := by
    intro j hj
    by_contra hjne
    have hjmem : j ∈ support := by simp [support, hjne]
    exact (not_le_of_gt hj) (support.min'_le j hjmem)
  have hratio : Tendsto
      (fun q => (∑ j, v j * A.scale q j) / A.scale q j₀) atTop (𝓝 (v j₀)) := by
    have hterm : ∀ j : Fin m, Tendsto
        (fun q => (v j * A.scale q j) / A.scale q j₀) atTop
        (𝓝 (if j = j₀ then v j₀ else 0)) := by
      intro j
      rcases lt_trichotomy j j₀ with hlt | heq | hgt
      · have hvj : v j = 0 := hbefore j hlt
        simpa [hvj, ne_of_lt hlt] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      · subst j
        have heqfun : (fun q => (v j₀ * A.scale q j₀) / A.scale q j₀) =
            fun _ : ℕ => v j₀ := by
          funext q
          simp [(A.positive q j₀).ne']
        simpa [heqfun] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => v j₀) atTop (𝓝 (v j₀)))
      · have hsmall := (A.hierarchy j₀ j hgt).const_mul (v j)
        simpa [mul_div_assoc, ne_of_gt hgt] using hsmall
    have hsum : Tendsto
        (fun q => ∑ j : Fin m, (v j * A.scale q j) / A.scale q j₀) atTop
        (𝓝 (∑ j : Fin m, if j = j₀ then v j₀ else 0)) := by
      exact tendsto_finsetSum Finset.univ (fun j _ => hterm j)
    simpa [Finset.sum_div] using hsum
  have hfirstpos : 0 < v j₀ := by
    rcases lt_trichotomy (v j₀) 0 with hneg | heq | hpos
    · have hratioNeg : ∀ᶠ q in atTop,
          (∑ j, v j * A.scale q j) / A.scale q j₀ < 0 :=
        hratio.eventually (isOpen_Iio.mem_nhds hneg)
      obtain ⟨q, hqratio, hqsum⟩ :=
        (hratioNeg.and (h.eventually_gt_atTop (0 : ℝ))).exists
      have hnumerator : (∑ j, v j * A.scale q j) < 0 := by
        simpa using (div_lt_iff₀ (A.positive q j₀)).mp hqratio
      linarith
    · exact (hj₀ne heq).elim
    · exact hpos
  exact exponent_positive_of_first_nonzero_coordinate m v j₀ hfirstpos hbefore

end Hilbert16.AdditiveA
