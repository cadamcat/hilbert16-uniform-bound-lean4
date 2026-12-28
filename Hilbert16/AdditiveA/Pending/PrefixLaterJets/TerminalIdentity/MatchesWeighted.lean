import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Weighted bounds on matching multi-indices -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- On a set `T` of small arguments with first index `u < j` and a common exponent `e > 0` at `u`, a
multi-index matching a prefix at band `j` has total degree on `T` below the matching bound at `u + 1`.

Proof sketch. Follow the proof of `matches_le_boundAux` (`PrefixShiftsBase.lean:1814`), whose step
`hterm_bound` is the inequality needed here: split `α_u = ∑ s, β s * e_s(u)` (`hβ.2 ⟨u, hu⟩`) by the
first index of `P.exponent s` (`< u`, `= u`, `> u`; the last vanish at `u` by
`flagFirstIndex_zero_of_lt_local`), bound the `< u` part below by `-∑ s, prev * |e_s(u)|` with
`prev := matchesBoundAux P j hj α u` (`matches_le_boundAux` at `u`), and drop the nonnegative `= u`
terms outside `T` (each `e_s(u) > 0`, `flagFirstIndex_pos_local`). This gives
`(∑ t ∈ T, β t) * e ≤ numer := |α_u| + ∑ s, prev * |e_s(u)|` with `e := P.exponent t₀ ⟨u, _⟩ > 0`, so
`∑ t ∈ T, β t ≤ numer / e ≤ ⌈numer / e⌉₊ < ⌈numer / e⌉₊ + 1`, and the definition of `matchesBoundAux` at
`u + 1` (`dif_pos hu`) is a `Finset.sup` over `t₀`, whose term is `max prev (⌈numer / e⌉₊ + 1)`
(`if_pos ht₀`, `Finset.le_sup`, `le_max_right`). Source: `07-regular.tex:478–509`. -/
theorem matches_sum_lt_boundAux {E : FlagChartExtension D} (P : FlagPresentation E) (j : ℕ)
    (hj : j ≤ m) (α : Space j) (hp : 0 < P.count) {β : Fin P.count → ℕ} (hβ : P.Matches j hj α β)
    {u : ℕ} (hu : u < j) (T : Finset (Fin P.count)) (t₀ : Fin P.count)
    (ht₀ : flagFirstIndex (P.exponent t₀) = u)
    (hT : ∀ t ∈ T, flagFirstIndex (P.exponent t) = u ∧
      P.exponent t ⟨u, lt_of_lt_of_le hu hj⟩ = P.exponent t₀ ⟨u, lt_of_lt_of_le hu hj⟩) :
    ∑ t ∈ T, β t < matchesBoundAux P j hj α (u + 1) := by
  have hum : u < m := lt_of_lt_of_le hu hj
  have hpos_of : ∀ s : Fin P.count, flagFirstIndex (P.exponent s) = u →
      0 < P.exponent s ⟨u, hum⟩ := by
    intro s hs
    have hf := flagFirstIndex_pos_local (P.exponent_positive s)
    have hfin : (⟨flagFirstIndex (P.exponent s),
        flagFirstIndex_lt_of_pos_local (P.exponent_positive s)⟩ : Fin m) = ⟨u, hum⟩ :=
      Fin.ext hs
    simpa [hfin] using hf
  have he : 0 < P.exponent t₀ ⟨u, hum⟩ := hpos_of t₀ ht₀
  have h1 : ∀ s : Fin P.count,
      (if flagFirstIndex (P.exponent s) = u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) +
        (if flagFirstIndex (P.exponent s) < u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) =
      (β s : ℝ) * P.exponent s ⟨u, hum⟩ := by
    intro s
    rcases lt_trichotomy (flagFirstIndex (P.exponent s)) u with hslt | hseq | hsgt
    · rw [if_neg (ne_of_lt hslt), if_pos hslt, zero_add]
    · rw [if_pos hseq, if_neg (show ¬ (flagFirstIndex (P.exponent s) < u) by omega), add_zero]
    · rw [if_neg (ne_of_gt hsgt), if_neg (show ¬ (flagFirstIndex (P.exponent s) < u) by omega),
        flagFirstIndex_zero_of_lt_local hum hsgt]
      simp
  have h2 : ∀ s : Fin P.count,
      -((matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩|) ≤
        (if flagFirstIndex (P.exponent s) < u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) := by
    intro s
    split_ifs with hslt
    · have hb : (β s : ℝ) ≤ (matchesBoundAux P j hj α u : ℝ) :=
        Nat.cast_le.mpr (matches_le_boundAux P j hj α hp hβ u (le_of_lt hu) s hslt)
      have hb0 : (0 : ℝ) ≤ β s := Nat.cast_nonneg _
      have hneg : -|P.exponent s ⟨u, hum⟩| ≤ P.exponent s ⟨u, hum⟩ := neg_abs_le _
      have h7 : -((β s : ℝ) * |P.exponent s ⟨u, hum⟩|) ≤
          (β s : ℝ) * P.exponent s ⟨u, hum⟩ := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left hneg hb0
      have h8 : (β s : ℝ) * |P.exponent s ⟨u, hum⟩| ≤
          (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩| :=
        mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      linarith
    · have h9 : (0 : ℝ) ≤ (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩| :=
        mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
      linarith
  have h3 : ∀ s : Fin P.count,
      0 ≤ (if flagFirstIndex (P.exponent s) = u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) := by
    intro s
    split_ifs with hs
    · exact mul_nonneg (Nat.cast_nonneg _) (hpos_of s hs).le
    · exact le_rfl
  have hsum_eq : ∑ s : Fin P.count, (β s : ℝ) * P.exponent s ⟨u, hum⟩ = α ⟨u, hu⟩ :=
    hβ.2 ⟨u, hu⟩
  have hGH : (∑ s : Fin P.count,
        (if flagFirstIndex (P.exponent s) = u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0)) +
      ∑ s : Fin P.count,
        (if flagFirstIndex (P.exponent s) < u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) =
      ∑ s : Fin P.count, (β s : ℝ) * P.exponent s ⟨u, hum⟩ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun s _ => h1 s)
  have hH : -(∑ s : Fin P.count, (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩|) ≤
      ∑ s : Fin P.count,
        (if flagFirstIndex (P.exponent s) < u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun s _ => h2 s)
  have hGsum : (∑ s : Fin P.count,
        (if flagFirstIndex (P.exponent s) = u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0)) ≤
      |α ⟨u, hu⟩| + ∑ s : Fin P.count, (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩| := by
    linarith [le_abs_self (α ⟨u, hu⟩)]
  have h5 : (∑ t ∈ T, (β t : ℝ)) * P.exponent t₀ ⟨u, hum⟩ =
      ∑ t ∈ T, (if flagFirstIndex (P.exponent t) = u then (β t : ℝ) * P.exponent t ⟨u, hum⟩ else 0) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    obtain ⟨hfi, hexp⟩ := hT t ht
    rw [if_pos hfi, hexp]
  have h6 : ∑ t ∈ T, (if flagFirstIndex (P.exponent t) = u then (β t : ℝ) * P.exponent t ⟨u, hum⟩ else 0) ≤
      ∑ s : Fin P.count,
        (if flagFirstIndex (P.exponent s) = u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun s _ _ => h3 s)
  have hkey : (∑ t ∈ T, (β t : ℝ)) * P.exponent t₀ ⟨u, hum⟩ ≤
      |α ⟨u, hu⟩| + ∑ s : Fin P.count, (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩| := by
    linarith
  have hdiv : ∑ t ∈ T, (β t : ℝ) ≤
      (|α ⟨u, hu⟩| + ∑ s : Fin P.count, (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩|) /
        P.exponent t₀ ⟨u, hum⟩ :=
    (le_div_iff₀ he).mpr hkey
  have hceil : ∑ t ∈ T, β t ≤
      ⌈(|α ⟨u, hu⟩| + ∑ s : Fin P.count, (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩|) /
        P.exponent t₀ ⟨u, hum⟩⌉₊ := by
    have hc := hdiv.trans (Nat.le_ceil _)
    exact_mod_cast hc
  simp only [matchesBoundAux, dite_eq_left hu]
  refine lt_of_lt_of_le (Nat.lt_succ_of_le hceil) ?_
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ t₀))
  rw [if_pos ht₀]
  exact le_max_right _ _

end Hilbert16.AdditiveA
