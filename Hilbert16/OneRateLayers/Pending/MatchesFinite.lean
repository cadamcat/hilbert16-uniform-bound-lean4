import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-!
# Finitely many multi-indices match a prefix
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/-- A lexicographic exponent whose coordinate `j` is negative, with all earlier
coordinates zero, is negative. -/
private theorem matchesFinite_exponent_neg {m : ℕ} {v : Space m} {j : Fin m}
    (hj : v j < 0) (hzero : ∀ l, l < j → v l = 0) : exponentOfCoordinates m v < 0 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [← exponentOfCoordinates_zero (m + 1)]
    change toLex (v 0, exponentOfCoordinates m (Fin.tail v)) <
      toLex (0, exponentOfCoordinates m 0)
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hj0 : j = 0
    · exact Or.inl (by simpa [hj0] using hj)
    · have hjpos : 0 < j.val := by
        have hjne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      have hzeroHead : v 0 = 0 := hzero 0 (by exact hjpos)
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := by
        apply Fin.ext
        dsimp [j']
        omega
      refine Or.inr ⟨?_, ?_⟩
      · simp [hzeroHead]
      · rw [exponentOfCoordinates_zero m]
        exact ih (v := Fin.tail v) (j := j')
          (by simpa only [Fin.tail, hj'] using hj) (by
            intro l hl
            apply hzero l.succ
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hl)

/-- The first nonzero coordinate of a lexicographically positive exponent is positive. -/
private theorem matchesFinite_first_pos {m : ℕ} {v : Space m} {j : Fin m}
    (hzero : ∀ l, l < j → v l = 0) (hne : v j ≠ 0) (hpos : 0 < exponentOfCoordinates m v) :
    0 < v j := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd hpos (lt_asymm (matchesFinite_exponent_neg hlt hzero))
  · exact hgt

/-- Coordinates before the first nonzero index vanish, and the coordinate at that index
is nonzero when the index is below `m`. -/
private theorem matchesFinite_firstIndex {m : ℕ} (ν : Space m) (hlt : flagFirstIndex ν < m) :
    (∀ l (hl : l < m), l < flagFirstIndex ν → ν ⟨l, hl⟩ = 0) ∧
      ∃ hl : flagFirstIndex ν < m, ν ⟨flagFirstIndex ν, hl⟩ ≠ 0 := by
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra hne
    have h0 : flagFirstIndex ν = m := by simp only [flagFirstIndex, dif_neg hne]
    omega
  have hff : flagFirstIndex ν = Nat.find hex := by simp only [flagFirstIndex, dif_pos hex]
  constructor
  · intro l hl hlt'
    rw [hff] at hlt'
    by_contra hne'
    exact Nat.find_min hex hlt' ⟨hl, hne'⟩
  · rw [hff]
    exact Nat.find_spec hex

/-- Nonnegative integer combinations of finitely many vectors, each lexicographically
positive on the first `j` coordinates, have coefficients bounded in terms of a bound on
the target coordinates. Induction on the number of coordinates: the zeroth coordinate
bounds the multiplicities of arguments with positive zeroth entry, and the arguments with
zero zeroth entry are handled by the induction hypothesis on the remaining coordinates. -/
private theorem matchesFinite_bound {T : Type} [Fintype T] (j : ℕ) :
    ∀ (s : Finset T) (v : T → ℕ → ℝ),
      (∀ t ∈ s, ∃ f, f < j ∧ (∀ l < f, v t l = 0) ∧ 0 < v t f) →
      ∀ A : ℝ, ∃ N : ℕ, ∀ (β : T → ℕ) (α : ℕ → ℝ),
        (∀ t, t ∉ s → β t = 0) → (∀ l < j, |α l| ≤ A) →
        (∀ l < j, ∑ t, (β t : ℝ) * v t l = α l) → ∀ t, β t ≤ N := by
  classical
  induction j with
  | zero =>
    intro s v hv A
    refine ⟨0, fun β α hsupp _ _ t => ?_⟩
    by_cases ht : t ∈ s
    · obtain ⟨f, hf, _⟩ := hv t ht
      omega
    · simp [hsupp t ht]
  | succ j ih =>
    intro s v hv A
    have hv0 : ∀ t ∈ s, 0 ≤ v t 0 := by
      intro t ht
      obtain ⟨f, _, hz, hpos⟩ := hv t ht
      rcases Nat.eq_zero_or_pos f with h0 | hpos'
      · subst h0
        exact hpos.le
      · exact le_of_eq (hz 0 hpos').symm
    have hn : ∀ t : T, ∃ c : ℕ, 0 < v t 0 → A / v t 0 ≤ c := by
      intro t
      by_cases h : 0 < v t 0
      · obtain ⟨c, hc⟩ := exists_nat_ge (A / v t 0)
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose c hc using hn
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∑ t : T, ∑ l ∈ Finset.range j, (c t : ℝ) * |v t (l + 1)| :=
      ⟨_, rfl⟩
    obtain ⟨s1, hs1⟩ : ∃ s1 : Finset T, ∀ t, t ∈ s1 ↔ (t ∈ s ∧ v t 0 = 0) :=
      ⟨s.filter (fun t => v t 0 = 0), fun t => Finset.mem_filter⟩
    have hv1 : ∀ t ∈ s1, ∃ f, f < j ∧ (∀ l < f, v t (l + 1) = 0) ∧ 0 < v t (f + 1) := by
      intro t ht
      obtain ⟨hts, h0⟩ := (hs1 t).mp ht
      obtain ⟨f, hf, hz, hpos⟩ := hv t hts
      rcases f with _ | f
      · rw [h0] at hpos
        exact absurd hpos (lt_irrefl 0)
      · exact ⟨f, by omega, fun l hl => hz (l + 1) (by omega), hpos⟩
    obtain ⟨N', hN'⟩ := ih s1 (fun t l => v t (l + 1)) hv1 (A + C)
    refine ⟨∑ t, c t + N', fun β α hsupp hα heq t => ?_⟩
    have hnn : ∀ t, 0 ≤ (β t : ℝ) * v t 0 := by
      intro t
      by_cases ht : t ∈ s
      · exact mul_nonneg (Nat.cast_nonneg _) (hv0 t ht)
      · rw [hsupp t ht]
        simp
    have heq0 : ∑ t, (β t : ℝ) * v t 0 = α 0 := heq 0 (Nat.succ_pos j)
    have hα0 : α 0 ≤ A := (le_abs_self _).trans (hα 0 (Nat.succ_pos j))
    have hbound0 : ∀ t, 0 < v t 0 → (β t : ℝ) ≤ c t := by
      intro t hpos
      have hsingle : (β t : ℝ) * v t 0 ≤ ∑ t', (β t' : ℝ) * v t' 0 :=
        Finset.single_le_sum (f := fun t' => (β t' : ℝ) * v t' 0) (fun t' _ => hnn t')
          (Finset.mem_univ t)
      have hle : (β t : ℝ) * v t 0 ≤ A := by linarith
      exact ((le_div_iff₀ hpos).mpr hle).trans (hc t hpos)
    obtain ⟨bb, hbb⟩ : ∃ bb : T → ℕ, ∀ t, bb t = if v t 0 = 0 then 0 else β t :=
      ⟨fun t => if v t 0 = 0 then 0 else β t, fun t => rfl⟩
    obtain ⟨bp, hbp⟩ : ∃ bp : T → ℕ, ∀ t, bp t = if v t 0 = 0 then β t else 0 :=
      ⟨fun t => if v t 0 = 0 then β t else 0, fun t => rfl⟩
    have hsplit : ∀ t, β t = bp t + bb t := by
      intro t
      rw [hbp t, hbb t]
      by_cases h : v t 0 = 0 <;> simp [h]
    have hbb_le : ∀ t, bb t ≤ c t := by
      intro t
      rw [hbb t]
      by_cases h : v t 0 = 0
      · simp [h]
      · rw [if_neg h]
        by_cases ht : t ∈ s
        · have hpos : 0 < v t 0 := lt_of_le_of_ne (hv0 t ht) (Ne.symm h)
          exact_mod_cast hbound0 t hpos
        · simp [hsupp t ht]
    have htail : ∀ l < j, |∑ t, (bb t : ℝ) * v t (l + 1)| ≤ C := by
      intro l hl
      rw [hC]
      calc |∑ t, (bb t : ℝ) * v t (l + 1)|
          ≤ ∑ t, |(bb t : ℝ) * v t (l + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t, (c t : ℝ) * |v t (l + 1)| := by
          apply Finset.sum_le_sum
          intro t _
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ bb t)]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hbb_le t)) (abs_nonneg _)
        _ ≤ ∑ t : T, ∑ l' ∈ Finset.range j, (c t : ℝ) * |v t (l' + 1)| := by
          apply Finset.sum_le_sum
          intro t _
          exact Finset.single_le_sum (f := fun l' => (c t : ℝ) * |v t (l' + 1)|)
            (fun l' _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
            (Finset.mem_range.mpr hl)
    have hsupp1 : ∀ t, t ∉ s1 → bp t = 0 := by
      intro t ht
      rw [hbp t]
      by_cases h : v t 0 = 0
      · have hts : t ∉ s := fun hts => ht ((hs1 t).mpr ⟨hts, h⟩)
        rw [if_pos h, hsupp t hts]
      · rw [if_neg h]
    have hα' : ∀ l < j, |α (l + 1) - ∑ t, (bb t : ℝ) * v t (l + 1)| ≤ A + C := by
      intro l hl
      have h1 := abs_le.mp (hα (l + 1) (by omega))
      have h2 := abs_le.mp (htail l hl)
      exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have heq1 : ∀ l < j, ∑ t, (bp t : ℝ) * v t (l + 1) =
        α (l + 1) - ∑ t, (bb t : ℝ) * v t (l + 1) := by
      intro l hl
      have hsub : ∑ t, (bp t : ℝ) * v t (l + 1) =
          ∑ t, (β t : ℝ) * v t (l + 1) - ∑ t, (bb t : ℝ) * v t (l + 1) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro t _
        have hcast : (β t : ℝ) = (bp t : ℝ) + (bb t : ℝ) := by
          rw [← Nat.cast_add, ← hsplit t]
        rw [hcast]
        ring
      rw [hsub, heq (l + 1) (by omega)]
    have hbpN := hN' bp (fun l => α (l + 1) - ∑ t, (bb t : ℝ) * v t (l + 1)) hsupp1 hα' heq1 t
    have hcN : c t ≤ ∑ t', c t' :=
      Finset.single_le_sum (f := fun t' => c t') (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    rw [hsplit t]
    have := hbb_le t
    omega

/- Proof sketch. Every exponent is lexicographically positive (`P.exponent_positive`; `exponentOfCoordinates`), so its first nonzero entry, at `flagFirstIndex (P.exponent t)`, is positive. A matching `β` vanishes off the early arguments (first index `< j`). Show by induction on `f < j` that the restriction of `β` to the early arguments of first index `≤ f` ranges over a finite set: at coordinate `f`, `∑_{first t = f} β t ν_t(f) = α f - ∑_{first t < f} β t ν_t(f)` takes finitely many values by induction, and `ν_t(f) > 0` bounds each `β t` with `first t = f` (entries of `ν_t` before its first index vanish, so arguments of first index `> f` do not enter coordinate `f`). Conclude with `Set.Finite.subset` of a finite product of `Finset.range` bounds. -/
/-- At a band `j ≤ m` only finitely many multi-indices match a given prefix: the early arguments have lexicographically positive exponents whose restriction before `j` is again positive. Source: `07-regular.tex:478–509`. -/
theorem FlagPresentation.matches_finite (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j) :
    {β | P.Matches j hj α β}.Finite := by
  classical
  obtain ⟨v, hv_def⟩ : ∃ v : Fin P.count → ℕ → ℝ,
      ∀ t l, v t l = if h : l < m then P.exponent t ⟨l, h⟩ else 0 :=
    ⟨fun t l => if h : l < m then P.exponent t ⟨l, h⟩ else 0, fun _ _ => rfl⟩
  have hlex : ∀ t ∈ Finset.univ.filter (fun t => P.Early j t),
      ∃ f, f < j ∧ (∀ l < f, v t l = 0) ∧ 0 < v t f := by
    intro t ht
    have hE : flagFirstIndex (P.exponent t) < j := (Finset.mem_filter.mp ht).2
    have hjm : flagFirstIndex (P.exponent t) < m := lt_of_lt_of_le hE hj
    obtain ⟨hzero, hnz'⟩ := matchesFinite_firstIndex (P.exponent t) hjm
    obtain ⟨hfm, hnz⟩ := hnz'
    have hzero' : ∀ l : Fin m, l < ⟨flagFirstIndex (P.exponent t), hfm⟩ →
        P.exponent t l = 0 :=
      fun l hl => hzero l.val l.isLt (show l.val < flagFirstIndex (P.exponent t) from hl)
    have hpos := matchesFinite_first_pos hzero' hnz (P.exponent_positive t)
    refine ⟨flagFirstIndex (P.exponent t), hE, ?_, ?_⟩
    · intro l hl
      rw [hv_def, dif_pos (lt_trans hl hjm)]
      exact hzero l (lt_trans hl hjm) hl
    · rw [hv_def, dif_pos hjm]
      exact hpos
  obtain ⟨α', hα'_def⟩ : ∃ α' : ℕ → ℝ, ∀ l, α' l = if h : l < j then α ⟨l, h⟩ else 0 :=
    ⟨fun l => if h : l < j then α ⟨l, h⟩ else 0, fun _ => rfl⟩
  obtain ⟨N, hN⟩ := matchesFinite_bound (T := Fin P.count) j
    (Finset.univ.filter (fun t => P.Early j t)) v hlex (∑ l : Fin j, |α l|)
  refine Set.Finite.subset
    (Finset.finite_toSet (Fintype.piFinset fun _ : Fin P.count => Finset.range (N + 1))) ?_
  intro β hβ
  have hM : P.Matches j hj α β := hβ
  unfold FlagPresentation.Matches at hM
  obtain ⟨hM1, hM2⟩ := hM
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro t
  rw [Finset.mem_range]
  have hsupp : ∀ t, t ∉ Finset.univ.filter (fun t => P.Early j t) → β t = 0 := by
    intro t ht
    apply hM1 t
    intro hE
    exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hE⟩)
  have hαb : ∀ l < j, |α' l| ≤ ∑ l' : Fin j, |α l'| := by
    intro l hl
    rw [hα'_def, dif_pos hl]
    exact Finset.single_le_sum (f := fun l' : Fin j => |α l'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (⟨l, hl⟩ : Fin j))
  have heqα : ∀ l < j, ∑ t, (β t : ℝ) * v t l = α' l := by
    intro l hl
    have hlm : l < m := lt_of_lt_of_le hl hj
    rw [hα'_def, dif_pos hl]
    have hMl := hM2 ⟨l, hl⟩
    simp only [hv_def, dif_pos hlm]
    exact hMl
  have hbound := hN β α' hsupp hαb heqα t
  omega

end Hilbert16.OneRateLayers
