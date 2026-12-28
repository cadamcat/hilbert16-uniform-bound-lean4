import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.SmallTaylorCauchy
import Hilbert16.OneRateLayers.Pending.SmallTaylorExpansion
import Hilbert16.Retest.PrefixSupport
/-!
# The first-index Taylor transition of a flag presentation
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Classical

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/-- A small argument whose first index is exactly `j`: Taylor-extracted at band `j`. -/
def FlagPresentation.Current (P : FlagPresentation E) (j : ℕ) (t : Fin P.count) : Prop :=
  flagFirstIndex (P.exponent t) = j

/-- The same small arguments, factors and room with another analytic value. -/
def FlagPresentation.withValue (P : FlagPresentation E) (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (hv : AnalyticOnNhd ℂ v P.room) : FlagPresentation E :=
  { P with value := v, analytic := hv }

/-- The node-`j` exponent of a multi-index of small arguments. -/
def FlagPresentation.nodeExponent (P : FlagPresentation E) (j : ℕ) (hj : j < m) (β : Fin P.count → ℕ) : ℝ :=
  ∑ t, (β t : ℝ) * P.exponent t ⟨j, hj⟩

/-- The pairs `(β, γ)` that the transition at band `j` with cutoff `cut` and Taylor degree `N` does not retain:
`β` matching the prefix at band `j`, `γ` on the arguments of first index `j` of degree at most `N + 1`, and either
`γ` of degree `N + 1` (Taylor remainder) or the node-`j` exponent of `β + γ` at least the cutoff. -/
def FlagPresentation.droppedPairs (P : FlagPresentation E) (j : ℕ) (hj : j < m) (α : Space j) (cut : ℝ)
    (N : ℕ) : Finset ((Fin P.count → ℕ) × (Fin P.count → ℕ)) := by
  classical
  exact ((P.matches_finite j hj.le α).toFinset ×ˢ (Fintype.piFinset fun _ => Finset.range (N + 2))).filter
    fun p => (∀ t, p.2 t ≠ 0 → P.Current j t) ∧ ∑ t, p.2 t ≤ N + 1 ∧
      (∑ t, p.2 t = N + 1 ∨ cut ≤ P.nodeExponent j hj (p.1 + p.2))

/-- The least node-`j` exponent of the arguments of first index `j` (`1` when there is none); positive by
`exponent_positive` (the first nonzero coordinate of a current exponent is its `j`-th). -/
def FlagPresentation.currentExponentMin (P : FlagPresentation E) (j : ℕ) (hj : j < m) : ℝ := by
  classical
  exact if h : (Finset.univ.filter (P.Current j)).Nonempty then
      (Finset.univ.filter (P.Current j)).inf' h (fun t => P.exponent t ⟨j, hj⟩)
    else 1

/-- A bound for the node-`j` exponents of the multi-indices matching `α` at band `j` (the sum of their sizes). -/
def FlagPresentation.matchExponentBound (P : FlagPresentation E) (j : ℕ) (hj : j < m) (α : Space j) : ℝ :=
  ∑ β ∈ (P.matches_finite j hj.le α).toFinset, |P.nodeExponent j hj β|

/-- The largest total degree of a multi-index matching `α` at band `j`. -/
def FlagPresentation.matchDegree (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j) : ℕ :=
  (P.matches_finite j hj α).toFinset.sup (fun β => ∑ t, β t)

/-- The Taylor degree of the transition at band `j` with cutoff `cut`: the least `N` with
`N · min ν ≥ cut + max |node exponent|`, so that every Taylor remainder monomial of degree `N + 1` has node
exponent at least the cutoff. -/
def FlagPresentation.transitionDegree (P : FlagPresentation E) (j : ℕ) (hj : j < m) (α : Space j) (cut : ℝ) : ℕ :=
  ⌈(cut + P.matchExponentBound j hj α) / P.currentExponentMin j hj⌉₊

private theorem transition_exponent_neg_of_leading {q : ℕ} {ν : Space q} {j : Fin q}
    (hν : ν j < 0) (hzero : ∀ l, l < j → ν l = 0) :
    exponentOfCoordinates q ν < 0 := by
  induction q with
  | zero => exact Fin.elim0 j
  | succ q ih =>
      rw [← exponentOfCoordinates_zero (q + 1)]
      change toLex (ν 0, exponentOfCoordinates q (Fin.tail ν)) <
        toLex (0, exponentOfCoordinates q 0)
      apply Prod.Lex.toLex_lt_toLex.mpr
      by_cases hj0 : j = 0
      · exact Or.inl (by simpa [hj0] using hν)
      · have hjpos : 0 < j.val := by
          have hjne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          omega
        have hhead : ν 0 = 0 := hzero 0 (by simpa using hjpos)
        let j' : Fin q := ⟨j.val - 1, by omega⟩
        have hj' : j'.succ = j := by
          apply Fin.ext
          dsimp [j']
          omega
        refine Or.inr ⟨?_, ?_⟩
        · simpa [hhead]
        · rw [exponentOfCoordinates_zero q]
          exact ih (j := j') (by simpa only [Fin.tail, hj'] using hν) (by
            intro l hl
            apply hzero l.succ
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hl)

private theorem transition_flagFirstIndex_eq_find {q : ℕ} {ν : Space q}
    (h : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

private theorem transition_flagFirstIndex_zero_before {q : ℕ} {ν : Space q} {l : ℕ}
    (hl : l < q) (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < q, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [transition_flagFirstIndex_eq_find hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

private theorem transition_flagFirstIndex_pos {q : ℕ} {ν : Space q}
    (hpos : 0 < exponentOfCoordinates q ν) {hf : flagFirstIndex ν < q} :
    0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  have hex : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push_neg at h
    have hzero : ν = 0 := funext fun l => h l.val l.isLt
    rw [hzero, exponentOfCoordinates_zero] at hpos
    exact (lt_irrefl _ hpos)
  have hne : ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := by
    have hidx : (⟨flagFirstIndex ν, hf⟩ : Fin q) = ⟨Nat.find hex, (Nat.find_spec hex).1⟩ := by
      apply Fin.ext
      exact transition_flagFirstIndex_eq_find hex
    intro hz
    exact (Nat.find_spec hex).2 (by rwa [hidx] at hz)
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, hf⟩) 0 with hneg | heq | hpos'
  · have hbefore : ∀ l, l < (⟨flagFirstIndex ν, hf⟩ : Fin q) → ν l = 0 := by
      intro l hl
      exact transition_flagFirstIndex_zero_before l.isLt hl
    have hlex := transition_exponent_neg_of_leading hneg hbefore
    exact False.elim ((not_lt_of_ge hpos.le) hlex)
  · exact False.elim (hne heq)
  · exact hpos'

private theorem transition_current_exponent_pos (P : FlagPresentation E) {j : ℕ}
    (hj : j < m) {t : Fin P.count} (ht : P.Current j t) :
    0 < P.exponent t ⟨j, hj⟩ := by
  have hf : flagFirstIndex (P.exponent t) < m := by
    rw [ht]
    exact hj
  have hpos := transition_flagFirstIndex_pos (P.exponent_positive t) (hf := hf)
  have hidx : (⟨flagFirstIndex (P.exponent t), hf⟩ : Fin m) = ⟨j, hj⟩ := by
    apply Fin.ext
    exact ht
  rw [← hidx]
  exact hpos

private theorem transition_currentExponentMin_pos (P : FlagPresentation E) (j : ℕ)
    (hj : j < m) : 0 < P.currentExponentMin j hj := by
  classical
  unfold FlagPresentation.currentExponentMin
  split
  · rename_i hne
    rw [Finset.lt_inf'_iff]
    intro t ht
    exact transition_current_exponent_pos P hj (Finset.mem_filter.mp ht).2
  · norm_num

private theorem transition_currentExponentMin_le (P : FlagPresentation E) (j : ℕ)
    (hj : j < m) {t : Fin P.count} (ht : P.Current j t) :
    P.currentExponentMin j hj ≤ P.exponent t ⟨j, hj⟩ := by
  classical
  unfold FlagPresentation.currentExponentMin
  split
  · rename_i hne
    exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
  · rename_i hne
    exact (hne ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩).elim

private theorem transition_matchExponent_abs_le (P : FlagPresentation E) (j : ℕ)
    (hj : j < m) (α : Space j) {β : Fin P.count → ℕ}
    (hβ : P.Matches j hj.le α β) :
    |P.nodeExponent j hj β| ≤ P.matchExponentBound j hj α := by
  classical
  unfold FlagPresentation.matchExponentBound
  exact Finset.single_le_sum
    (f := fun γ => |P.nodeExponent j hj γ|)
    (s := (P.matches_finite j hj.le α).toFinset)
    (fun γ _ => abs_nonneg _)
    ((Set.Finite.mem_toFinset (P.matches_finite j hj.le α)).2 hβ)

private theorem transition_nodeExponent_add (P : FlagPresentation E) (j : ℕ)
    (hj : j < m) (β γ : Fin P.count → ℕ) :
    P.nodeExponent j hj (β + γ) = P.nodeExponent j hj β + P.nodeExponent j hj γ := by
  simp [FlagPresentation.nodeExponent, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

private theorem transition_early_succ_iff (P : FlagPresentation E) (j : ℕ)
    (t : Fin P.count) : P.Early (j + 1) t ↔ P.Early j t ∨ P.Current j t := by
  unfold FlagPresentation.Early FlagPresentation.Current
  omega

private theorem transition_not_early_of_current (P : FlagPresentation E) (j : ℕ)
    (t : Fin P.count) (h : P.Current j t) : ¬ P.Early j t := by
  unfold FlagPresentation.Early FlagPresentation.Current at *
  omega

private theorem transition_flagShiftFrom_succ {j : ℕ} (hj : j < m) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    flagShiftFrom E j ν x =
      Complex.exp (-((ν ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
        flagShiftFrom E (j + 1) ν x := by
  classical
  set a : Fin m → ℂ := fun l => (ν l : ℂ) * flagScales E x l
  have hsplit : (∑ l : Fin m, if j ≤ l.val then a l else 0) =
      a ⟨j, hj⟩ + ∑ l : Fin m, if j + 1 ≤ l.val then a l else 0 := by
    have hpoint : ∀ l : Fin m,
        (if j ≤ l.val then a l else 0) =
          (if l = (⟨j, hj⟩ : Fin m) then a l else 0) +
            (if j + 1 ≤ l.val then a l else 0) := by
      intro l
      by_cases hl : l = (⟨j, hj⟩ : Fin m)
      · subst hl
        simp
      · have hval : l.val ≠ j := fun h => hl (Fin.ext h)
        by_cases hge : j ≤ l.val
        · have hgt : j + 1 ≤ l.val := by omega
          simp [hl, hge, hgt]
        · have hlt : l.val < j := by omega
          have hnot : ¬ j + 1 ≤ l.val := by omega
          simp [hl, hge, hnot]
    rw [Finset.sum_congr rfl fun l _ => hpoint l, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ (⟨j, hj⟩ : Fin m) a]
    simp
  unfold flagShiftFrom
  rw [hsplit, neg_add, Complex.exp_add]
  have h2 : (∑ l : Fin m, if j + 1 ≤ l.val then a l else 0) =
      ∑ l : Fin m, if 1 + j ≤ l.val then a l else 0 := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : j + 1 ≤ l.val
    · have hl' : 1 + j ≤ l.val := by omega
      simp [hl, hl']
    · have hl' : ¬ 1 + j ≤ l.val := by omega
      simp [hl, hl']
  rw [h2, ← neg_mul]

private theorem transition_shifted_eq_mul {j : ℕ} (hj : j < m) (P : FlagPresentation E)
    (t : Fin P.count) (x : ComplexSpace (n + k)) :
    P.shifted j t x =
      Complex.exp (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
        P.shifted (j + 1) t x := by
  unfold FlagPresentation.shifted
  rw [transition_flagShiftFrom_succ hj, mul_assoc]

private theorem transition_prod_shifted_eq (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (β : Fin P.count → ℕ) (x : ComplexSpace (n + k)) :
    (∏ t, P.shifted j t x ^ β t) =
      Complex.exp (-((P.nodeExponent j hj β : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
        ∏ t, P.shifted (j + 1) t x ^ β t := by
  classical
  calc
    ∏ t, P.shifted j t x ^ β t =
        ∏ t, (Complex.exp (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
          P.shifted (j + 1) t x) ^ β t :=
      Finset.prod_congr rfl fun t _ => by rw [transition_shifted_eq_mul hj P t x]
    _ = ∏ t, (Complex.exp (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) ^ β t *
          P.shifted (j + 1) t x ^ β t) :=
      Finset.prod_congr rfl fun t _ => mul_pow _ _ _
    _ = (∏ t, Complex.exp (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) ^ β t) *
          ∏ t, P.shifted (j + 1) t x ^ β t := Finset.prod_mul_distrib
    _ = Complex.exp (∑ t, (β t : ℂ) *
          (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)) *
          ∏ t, P.shifted (j + 1) t x ^ β t := by
      congr 1
      calc
        ∏ t, Complex.exp (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) ^ β t =
            ∏ t, Complex.exp ((β t : ℂ) *
              (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)) :=
          Finset.prod_congr rfl fun t _ =>
            (Complex.exp_nat_mul (x := -((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) *
              flagScales E x ⟨j, hj⟩) (n := β t)).symm
        _ = Complex.exp (∑ t, (β t : ℂ) *
              (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)) :=
          (Complex.exp_sum Finset.univ (f := fun t =>
            (β t : ℂ) * (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩))).symm
    _ = Complex.exp (-((P.nodeExponent j hj β : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
          ∏ t, P.shifted (j + 1) t x ^ β t := by
      have hcoe : ((P.nodeExponent j hj β : ℝ) : ℂ) =
          ∑ t, ((β t : ℝ) : ℂ) * ((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) := by
        unfold FlagPresentation.nodeExponent
        push_cast
        rfl
      congr 2
      rw [hcoe]
      calc
        (∑ t, (β t : ℂ) * (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)) =
            ∑ t, -(((β t : ℝ) : ℂ) * ((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) *
              flagScales E x ⟨j, hj⟩) :=
          Finset.sum_congr rfl fun t _ => by push_cast; ring
        _ = -(∑ t, ((β t : ℝ) : ℂ) * ((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) *
              flagScales E x ⟨j, hj⟩) := by rw [Finset.sum_neg_distrib]
        _ = -(∑ t, ((β t : ℝ) : ℂ) * ((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ)) *
              flagScales E x ⟨j, hj⟩ := by rw [neg_mul, ← Finset.sum_mul]

private theorem transition_pointAt_succ_displace (P : FlagPresentation E) (j : ℕ)
    (x : ComplexSpace (n + k)) :
    P.pointAt j x =
      ((P.pointAt (j + 1) x).1 +
          fun t => if P.Current j t then P.argument t x else 0,
        (P.pointAt (j + 1) x).2) := by
  classical
  simp only [FlagPresentation.pointAt]
  apply Prod.ext
  · funext t
    by_cases hE : P.Early j t
    · have hC : ¬ P.Current j t := fun h => transition_not_early_of_current P j t h hE
      have hE1 : P.Early (j + 1) t := (transition_early_succ_iff P j t).mpr (Or.inl hE)
      simp [hE, hC, hE1, Pi.add_apply]
    · by_cases hC : P.Current j t
      · have hE1 : P.Early (j + 1) t := (transition_early_succ_iff P j t).mpr (Or.inr hC)
        simp [hE, hC, hE1, Pi.add_apply]
      · have hE1 : ¬ P.Early (j + 1) t := by
          rw [transition_early_succ_iff P j t]
          exact not_or.mpr ⟨hE, hC⟩
        simp [hE, hC, hE1, Pi.add_apply]
  · rfl

private theorem transition_early_current_split (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m)
    (α : Space j) {β γ : Fin P.count → ℕ} (hβ : P.Matches j hj α β)
    (hγ : ∀ t, ¬ P.Current j t → γ t = 0) :
    (fun t => if P.Early j t then (β + γ) t else 0) = β ∧
      (fun t => if P.Current j t then (β + γ) t else 0) = γ := by
  classical
  refine ⟨?_, ?_⟩
  · funext t
    by_cases he : P.Early j t
    · have hnot : ¬ P.Current j t := fun hc => transition_not_early_of_current P j t hc he
      simp [he, hnot, Pi.add_apply, hγ t hnot]
    · have hb : β t = 0 := hβ.1 t he
      simp [he, hb, Pi.add_apply]
  · funext t
    by_cases hc : P.Current j t
    · have hnot : ¬ P.Early j t := transition_not_early_of_current P j t hc
      have hb : β t = 0 := hβ.1 t hnot
      simp [hc, hb, Pi.add_apply]
    · simp [hc, hγ t hc]

private theorem transition_matches_succ_iff (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (α : Space j) (a : ℝ) (β' : Fin P.count → ℕ) :
    P.Matches (j + 1) hj (Fin.snoc α a) β' ↔
      ∃ β γ : Fin P.count → ℕ,
        P.Matches j hj.le α β ∧ (∀ t, ¬ P.Current j t → γ t = 0) ∧
          β' = β + γ ∧ P.nodeExponent j hj β' = a := by
  classical
  constructor
  · rintro ⟨hsupp, hrow⟩
    refine ⟨fun t => if P.Early j t then β' t else 0,
      fun t => if P.Current j t then β' t else 0, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro t ht
      exact if_neg ht
    · intro l
      have h := hrow (Fin.castSucc l)
      rw [Fin.snoc_castSucc] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : P.Early j t
      · simp only [ht, if_pos, Fin.val_castSucc]
      · have hlt : l.val < flagFirstIndex (P.exponent t) := by
          have := Nat.le_of_not_lt ht
          omega
        have hz : P.exponent t ⟨l.val, lt_of_lt_of_le l.isLt hj.le⟩ = 0 :=
          transition_flagFirstIndex_zero_before (lt_of_lt_of_le l.isLt hj.le) hlt
        simp only [ht, if_false, Nat.cast_zero, zero_mul, Fin.val_castSucc, hz, mul_zero]
    · intro t ht
      exact if_neg ht
    · funext t
      by_cases h1 : P.Early j t
      · have h2 : ¬ P.Current j t := by
          have h1' : flagFirstIndex (P.exponent t) < j := h1
          intro hc
          have hc' : flagFirstIndex (P.exponent t) = j := hc
          omega
        simp only [h1, h2, if_pos, if_false, Pi.add_apply, add_zero]
      · by_cases h2 : P.Current j t
        · simp only [h1, h2, if_pos, if_false, Pi.add_apply, zero_add]
        · have h3 : ¬ P.Early (j + 1) t := by
            rw [transition_early_succ_iff P j t]
            exact not_or.mpr ⟨h1, h2⟩
          have hz : β' t = 0 := hsupp t h3
          simp only [h1, h2, if_false, Pi.add_apply, hz, add_zero]
    · have h := hrow (Fin.last j)
      rw [Fin.snoc_last] at h
      simpa only [FlagPresentation.nodeExponent, Fin.val_last] using h
  · rintro ⟨β, γ, ⟨hβsupp, hβrows⟩, hγ, rfl, hnode⟩
    refine ⟨?_, fun l' => ?_⟩
    · intro t ht
      have h1 : ¬ P.Early j t := fun h => ht ((transition_early_succ_iff P j t).mpr (Or.inl h))
      have h2 : ¬ P.Current j t := fun h => ht ((transition_early_succ_iff P j t).mpr (Or.inr h))
      simp only [Pi.add_apply, hβsupp t h1, hγ t h2, add_zero]
    · rcases Fin.eq_castSucc_or_eq_last l' with ⟨l, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]
        have hzero : (∑ t, (γ t : ℝ) * P.exponent t ⟨l.val, lt_of_lt_of_le l.isLt hj.le⟩) = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          by_cases hc : P.Current j t
          · have hc' : flagFirstIndex (P.exponent t) = j := hc
            have hz : P.exponent t ⟨l.val, lt_of_lt_of_le l.isLt hj.le⟩ = 0 :=
              transition_flagFirstIndex_zero_before (lt_of_lt_of_le l.isLt hj.le) (by omega)
            rw [hz, mul_zero]
          · rw [hγ t hc, Nat.cast_zero, zero_mul]
        have hsplit : (∑ t, ((β + γ) t : ℝ) *
            P.exponent t ⟨l.val, lt_of_lt_of_le l.isLt hj.le⟩) =
            (∑ t, (β t : ℝ) * P.exponent t ⟨l.val, lt_of_lt_of_le l.isLt hj.le⟩) +
              ∑ t, (γ t : ℝ) * P.exponent t ⟨l.val, lt_of_lt_of_le l.isLt hj.le⟩ := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => by
            simp only [Pi.add_apply, Nat.cast_add, add_mul]
        have hgoal : (∑ t, ((β + γ) t : ℝ) *
            P.exponent t ⟨l.val, lt_of_lt_of_le l.isLt hj.le⟩) = α l := by
          rw [hsplit, hzero, add_zero, hβrows l]
        simpa only [Fin.val_castSucc] using hgoal
      · rw [Fin.snoc_last]
        have hsum : (∑ t, ((β + γ) t : ℝ) * P.exponent t ⟨j, hj⟩) =
            P.nodeExponent j hj β + P.nodeExponent j hj γ := by
          rw [FlagPresentation.nodeExponent, FlagPresentation.nodeExponent,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro t _
          simp only [Pi.add_apply, Nat.cast_add]
          ring
        have hgoal : (∑ t, ((β + γ) t : ℝ) * P.exponent t ⟨j, hj⟩) = a := by
          rw [hsum, ← transition_nodeExponent_add P j hj β γ, hnode]
        simpa only [Fin.val_last] using hgoal

private theorem transition_matches_succ_explicit (P : FlagPresentation E) {j : ℕ}
    (hj : j < m) (α : Space j) (a : ℝ) (β' : Fin P.count → ℕ)
    (h : P.Matches (j + 1) hj (Fin.snoc α a) β') :
    P.Matches j hj.le α (fun t => if P.Early j t then β' t else 0) ∧
      (∀ t, ¬ P.Current j t → (if P.Current j t then β' t else 0) = 0) ∧
      β' = (fun t => if P.Early j t then β' t else 0) +
        (fun t => if P.Current j t then β' t else 0) ∧
      P.nodeExponent j hj β' = a := by
  classical
  obtain ⟨β, γ, hβ, hγ, hsum, hnode⟩ := (transition_matches_succ_iff P hj α a β').1 h
  have hβeq : β = fun t => if P.Early j t then β' t else 0 := by
    funext t
    by_cases he : P.Early j t
    · have hnot : ¬ P.Current j t := fun hc => transition_not_early_of_current P j t hc he
      have hγ0 : γ t = 0 := hγ t hnot
      rw [hsum, Pi.add_apply, hγ0, add_zero]
      simp [he]
    · have hb0 : β t = 0 := hβ.1 t he
      simp [he, hb0]
  have hγeq : γ = fun t => if P.Current j t then β' t else 0 := by
    funext t
    by_cases hc : P.Current j t
    · have hnotE : ¬ P.Early j t := transition_not_early_of_current P j t hc
      have hb0 : β t = 0 := hβ.1 t hnotE
      rw [hsum, Pi.add_apply, hb0, zero_add]
      simp [hc]
    · have hγ0 : γ t = 0 := hγ t hc
      simp [hc, hγ0]
  refine ⟨?_, ?_, ?_, hnode⟩
  · rw [← hβeq]
    exact hβ
  · intro t ht
    simp [ht]
  · rw [← hβeq, ← hγeq]
    exact hsum

private theorem transition_droppedPair_exponent (P : FlagPresentation E) (j : ℕ)
    (hj : j < m) (α : Space j) (cut : ℝ) :
    ∀ p ∈ P.droppedPairs j hj α cut (P.transitionDegree j hj α cut),
      cut ≤ P.nodeExponent j hj (p.1 + p.2) := by
  classical
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpProd := Finset.mem_product.mp hp'.1
  have hβ : P.Matches j hj.le α p.1 :=
    (Set.Finite.mem_toFinset (P.matches_finite j hj.le α)).1 hpProd.1
  rcases hp'.2.2.2 with hdeg | hcut
  · have hγsupport : ∀ t, p.2 t ≠ 0 → P.Current j t := hp'.2.1
    have hmin : 0 < P.currentExponentMin j hj := transition_currentExponentMin_pos P j hj
    have hminle : ∀ t, P.Current j t →
        P.currentExponentMin j hj ≤ P.exponent t ⟨j, hj⟩ :=
      fun t ht => transition_currentExponentMin_le P j hj ht
    let N := P.transitionDegree j hj α cut
    have hceil : (cut + P.matchExponentBound j hj α) / P.currentExponentMin j hj ≤ (N : ℝ) := by
      dsimp [N, FlagPresentation.transitionDegree]
      exact Nat.le_ceil _
    have hN : cut + P.matchExponentBound j hj α ≤ (N : ℝ) * P.currentExponentMin j hj :=
      (div_le_iff₀ hmin).mp hceil
    have hβabs := transition_matchExponent_abs_le P j hj α hβ
    have hβlower : -P.matchExponentBound j hj α ≤ P.nodeExponent j hj p.1 := by
      calc
        -P.matchExponentBound j hj α ≤ -|P.nodeExponent j hj p.1| := neg_le_neg hβabs
        _ ≤ P.nodeExponent j hj p.1 := neg_abs_le _
    have hdegReal : (∑ t, (p.2 t : ℝ)) = (N + 1 : ℝ) := by
      exact_mod_cast hdeg
    have hγlower : ((N + 1 : ℝ) * P.currentExponentMin j hj) ≤ P.nodeExponent j hj p.2 := by
      calc
        (N + 1 : ℝ) * P.currentExponentMin j hj =
            (∑ t, (p.2 t : ℝ)) * P.currentExponentMin j hj := by rw [hdegReal]
        _ = ∑ t, (p.2 t : ℝ) * P.currentExponentMin j hj := Finset.sum_mul _ _ _
        _ ≤ ∑ t, (p.2 t : ℝ) * P.exponent t ⟨j, hj⟩ := by
          apply Finset.sum_le_sum
          intro t _
          by_cases ht : P.Current j t
          · exact mul_le_mul_of_nonneg_left (hminle t ht) (Nat.cast_nonneg _)
          · rw [show p.2 t = 0 from by
              by_contra hne
              exact ht (hγsupport t hne)]
            simp
        _ = P.nodeExponent j hj p.2 := rfl
    have hsum : P.nodeExponent j hj (p.1 + p.2) =
        P.nodeExponent j hj p.1 + P.nodeExponent j hj p.2 :=
      transition_nodeExponent_add P j hj p.1 p.2
    rw [hsum]
    have hμ : 0 < P.currentExponentMin j hj := hmin
    linarith
  · exact hcut

private def polydiscTaylorIndexEquiv (n : ℕ) :
    (Σ m : ℕ, Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) where
  toFun p := Fin.snoc p.2 p.1
  invFun α := ⟨α (Fin.last n), Fin.init α⟩
  left_inv p := by
    rcases p with ⟨m, β⟩
    simp
  right_inv α := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc, Fin.init]


/-- A geometric majorant on a product of coordinates is summable inside the unit polydisc. -/
private theorem summable_geom_pi {n : ℕ} (r : Fin n → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) :
    Summable (fun α : Fin n → ℕ => ∏ i, r i ^ α i) := by
  induction n with
  | zero =>
    classical
    have : Fintype (Fin 0 → ℕ) := Fintype.ofSubsingleton default
    exact (hasSum_fintype (fun α : Fin 0 → ℕ => ∏ i, r i ^ α i)).summable
  | succ n ih =>
    classical
    let r' : Fin n → ℝ := fun i => r i.castSucc
    have hInner := ih r' (fun i => hr0 _) (fun i => hr1 _)
    let last : ℝ := r (Fin.last n)
    have hlast0 : 0 ≤ last := hr0 _
    have hlast1 : last < 1 := hr1 _
    let fam : (Σ _ : ℕ, Fin n → ℕ) → ℝ := fun p =>
      (∏ i, r' i ^ p.2 i) * last ^ p.1
    have hfam0 : ∀ p, 0 ≤ fam p := fun p =>
      mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hr0 _) _) (pow_nonneg hlast0 _)
    have hsig : Summable fam := by
      rw [summable_sigma_of_nonneg hfam0]
      refine ⟨fun m => ?_, ?_⟩
      · simpa [fam, mul_comm] using hInner.mul_right (last ^ m)
      · have hEq : ∀ m, (∑' β : Fin n → ℕ, fam ⟨m, β⟩) =
            (∑' β : Fin n → ℕ, ∏ i, r' i ^ β i) * last ^ m := by
          intro m
          simp only [fam]
          rw [tsum_mul_right]
        have hC : Summable (fun m : ℕ =>
            (∑' β : Fin n → ℕ, ∏ i, r' i ^ β i) * last ^ m) :=
          (summable_geometric_of_lt_one hlast0 hlast1).mul_left _
        exact hC.congr fun m => (hEq m).symm
    let E := polydiscTaylorIndexEquiv n
    have hcomp : Summable (fun α : Fin (n + 1) → ℕ => fam (E.symm α)) :=
      (E.symm.summable_iff).2 hsig
    refine hcomp.congr fun α => ?_
    have hsplit : (∏ i : Fin (n + 1), r i ^ α i) =
        (∏ i : Fin n, r' i ^ (Fin.init α) i) * last ^ α (Fin.last n) := by
      rw [Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp [r', Fin.init]
      · simp [last, Fin.last]
    have hE : E.symm α = ⟨α (Fin.last n), Fin.init α⟩ := by
      simp [E, polydiscTaylorIndexEquiv]
    rw [hsplit, hE]


/-- The geometric series of total degree is summable on a finite cube. -/
private theorem geom_pi_summable {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun α : Fin n → ℕ => r ^ ∑ i, α i) := by
  have hgeom := summable_geom_pi (fun _ : Fin n => r) (fun _ => hr0) (fun _ => hr1)
  exact hgeom.congr fun α => Finset.prod_pow_eq_pow_sum _ _ _


/-- Summing `r` to the total degree over every multi-index gives `(1 - r)` to the power `-n`. -/
private theorem geom_tsum_pi {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' α : Fin n → ℕ, r ^ (∑ i, α i) = (1 - r)⁻¹ ^ n := by
  induction n with
  | zero =>
    classical
    have hsub : Subsingleton (Fin 0 → ℕ) := ⟨fun a b => funext fun i => Fin.elim0 i⟩
    let a0 : Fin 0 → ℕ := fun i => Fin.elim0 i
    letI : Subsingleton (Fin 0 → ℕ) := hsub
    haveI : Unique (Fin 0 → ℕ) :=
      { default := a0, uniq := fun b => funext fun i => Fin.elim0 i }
    haveI : Fintype (Fin 0 → ℕ) := Fintype.ofSubsingleton a0
    have hterm : ∀ α : Fin 0 → ℕ, r ^ ∑ i, α i = 1 := by
      intro α
      rw [Finset.sum_eq_zero (fun i _ => Fin.elim0 i), pow_zero]
    have hs := hasSum_fintype (fun α : Fin 0 → ℕ => r ^ ∑ i, α i)
    rw [hs.tsum_eq, Finset.sum_congr rfl (fun α _ => hterm α), Finset.sum_const,
      Finset.card_univ, Fintype.card_unique, one_nsmul, pow_zero]
  | succ n ih =>
    let E := polydiscTaylorIndexEquiv n
    have hnn : ∀ p : Σ _ : ℕ, Fin n → ℕ, 0 ≤ r ^ (∑ i, p.2 i) * r ^ p.1 :=
      fun p => mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _)
    have hsumS : Summable (fun p : Σ _ : ℕ, Fin n → ℕ =>
        r ^ (∑ i, p.2 i) * r ^ p.1) := by
      rw [summable_sigma_of_nonneg hnn]
      refine ⟨fun m => ?_, ?_⟩
      · exact (geom_pi_summable hr0 hr1).mul_right (r ^ m)
      · have hEq : ∀ m, (∑' β : Fin n → ℕ, r ^ (∑ i, β i) * r ^ m) =
            (∑' β : Fin n → ℕ, r ^ (∑ i, β i)) * r ^ m := by
          intro m
          rw [tsum_mul_right]
        have hC : Summable (fun m : ℕ =>
            (∑' β : Fin n → ℕ, r ^ (∑ i, β i)) * r ^ m) :=
          (summable_geometric_of_lt_one hr0 hr1).mul_left _
        exact hC.congr fun m => (hEq m).symm
    have hEterm : ∀ p : Σ _ : ℕ, Fin n → ℕ,
        r ^ (∑ i, E p i) = r ^ (∑ i, p.2 i) * r ^ p.1 := by
      intro p
      have hEp : E p = Fin.snoc p.2 p.1 := rfl
      have hcoord : (∑ i, (Fin.snoc p.2 p.1) i) = (∑ i, p.2 i) + p.1 :=
        Fin.sum_snoc p.1 p.2
      rw [hEp, hcoord, pow_add]
    calc
      ∑' α : Fin (n + 1) → ℕ, r ^ (∑ i, α i)
          = ∑' p : Σ _ : ℕ, Fin n → ℕ, r ^ (∑ i, E p i) := by
            rw [← E.tsum_eq]
        _ = ∑' p : Σ _ : ℕ, Fin n → ℕ, r ^ (∑ i, p.2 i) * r ^ p.1 :=
            tsum_congr hEterm
        _ = ∑' m : ℕ, ∑' β : Fin n → ℕ, r ^ (∑ i, β i) * r ^ m :=
            Summable.tsum_sigma' (fun m => (geom_pi_summable hr0 hr1).mul_right (r ^ m)) hsumS
        _ = ∑' m : ℕ, (∑' β : Fin n → ℕ, r ^ (∑ i, β i)) * r ^ m := by
            refine tsum_congr fun m => tsum_mul_right
        _ = (∑' β : Fin n → ℕ, r ^ (∑ i, β i)) * ∑' m : ℕ, r ^ m := by
            rw [tsum_mul_left]
        _ = (1 - r)⁻¹ ^ n * (1 - r)⁻¹ := by
            rw [ih, tsum_geometric_of_lt_one hr0 hr1]
        _ = (1 - r)⁻¹ ^ (n + 1) := by
            rw [mul_comm, ← pow_succ']


/-- The same sum at ratio `1 / 4` is `(4 / 3)` to the dimension. -/
private theorem geom_fourth (n : ℕ) :
    ∑' α : Fin n → ℕ, (1 / 4 : ℝ) ^ (∑ i, α i) = (4 / 3 : ℝ) ^ n := by
  rw [geom_tsum_pi (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)]
  have hcoeff : (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 := by norm_num
  rw [hcoeff]


/-- One next-band monomial with its node-`j` exponential. -/
private def childTerm (P : FlagPresentation E) (j : ℕ) (hj : j < m)
    (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (y0 : (Fin P.count → ℂ) × ComplexSpace n) (x : ComplexSpace (n + k))
    (β' : Fin P.count → ℕ) : ℂ :=
  smallTaylorCoeff v y0 β' *
    Complex.exp (-((P.nodeExponent j hj β' : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
      ∏ t, P.shifted (j + 1) t x ^ β' t


private def currentKept (P : FlagPresentation E) (j : ℕ) (hj : j < m) (cut : ℝ)
    (β : Fin P.count → ℕ) : Finset (Fin P.count → ℕ) :=
  (Fintype.piFinset fun t =>
      Finset.range ((if P.Current j t then
        Nat.ceil ((cut - P.nodeExponent j hj β) / P.exponent t ⟨j, hj⟩) else 0) + 1)).filter
    fun γ => (∀ t, ¬ P.Current j t → γ t = 0) ∧ P.nodeExponent j hj (β + γ) < cut


/-- A current-supported multi-index that keeps `β + γ` below the cutoff lies in `currentKept`. -/
private theorem mem_currentKept (P : FlagPresentation E) {j : ℕ} (hj : j < m) {cut : ℝ}
    {β γ : Fin P.count → ℕ} (hγ : ∀ t, ¬ P.Current j t → γ t = 0)
    (hnode : P.nodeExponent j hj (β + γ) < cut) :
    γ ∈ currentKept P j hj cut β := by
  unfold currentKept
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t => ?_, ⟨hγ, hnode⟩⟩
  by_cases ht : P.Current j t
  · have hν : 0 < P.exponent t ⟨j, hj⟩ := transition_current_exponent_pos P hj ht
    have hnonneg : ∀ s, 0 ≤ (γ s : ℝ) * P.exponent s ⟨j, hj⟩ := by
      intro s
      by_cases hs : P.Current j s
      · exact mul_nonneg (Nat.cast_nonneg _) (transition_current_exponent_pos P hj hs).le
      · rw [hγ s hs, Nat.cast_zero, zero_mul]
    have hsingle : (γ t : ℝ) * P.exponent t ⟨j, hj⟩ ≤ P.nodeExponent j hj γ := by
      unfold FlagPresentation.nodeExponent
      exact Finset.single_le_sum (fun s _ => hnonneg s) (Finset.mem_univ t)
    have hγnode : P.nodeExponent j hj γ < cut - P.nodeExponent j hj β := by
      have hadd := transition_nodeExponent_add P j hj β γ
      linarith
    have hlt : (γ t : ℝ) < (cut - P.nodeExponent j hj β) / P.exponent t ⟨j, hj⟩ :=
      (lt_div_iff₀ hν).mpr (lt_of_le_of_lt hsingle hγnode)
    have hle : (γ t : ℝ) ≤
        Nat.ceil ((cut - P.nodeExponent j hj β) / P.exponent t ⟨j, hj⟩) :=
      hlt.le.trans (Nat.le_ceil _)
    have hnat : γ t ≤ Nat.ceil ((cut - P.nodeExponent j hj β) / P.exponent t ⟨j, hj⟩) := by
      exact_mod_cast hle
    rw [if_pos ht]
    simpa [Finset.mem_range] using Nat.lt_succ_of_le hnat
  · have hz : γ t = 0 := hγ t ht
    rw [if_neg ht, hz]
    simp [Finset.mem_range]


/-- Membership in the finite matching set is matching. -/
private theorem matches_mem_iff (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m)
    (α : Space j) (β : Fin P.count → ℕ) :
    β ∈ (P.matches_finite j hj α).toFinset ↔ P.Matches j hj α β :=
  Set.Finite.mem_toFinset (P.matches_finite j hj α)


/-- The kept pairs are exactly the children whose node lies in `terms`. -/
private theorem kept_child_sum_eq (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (α : Space j) (cut : ℝ) (terms : Finset ℝ)
    (htermsCut : ∀ a ∈ terms, a < cut)
    (htermsCover : ∀ a, a < cut → (∃ β, P.Matches (j + 1) hj (Fin.snoc α a) β) → a ∈ terms)
    (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (y0 : (Fin P.count → ℂ) × ComplexSpace n) (x : ComplexSpace (n + k)) :
    ∑ β ∈ (P.matches_finite j hj.le α).toFinset,
        ∑ γ ∈ currentKept P j hj cut β, childTerm P j hj v y0 x (β + γ) =
      ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
        ∑ β' ∈ (P.matches_finite (j + 1) hj (Fin.snoc α a)).toFinset,
          smallTaylorCoeff v y0 β' * ∏ t, P.shifted (j + 1) t x ^ β' t := by
  classical
  let matchSet := (P.matches_finite j hj.le α).toFinset
  let S := matchSet.sigma fun β => currentKept P j hj cut β
  let T := terms.sigma fun a => (P.matches_finite (j + 1) hj (Fin.snoc α a)).toFinset
  have hL : (∑ β ∈ matchSet, ∑ γ ∈ currentKept P j hj cut β,
      childTerm P j hj v y0 x (β + γ)) = ∑ p ∈ S, childTerm P j hj v y0 x (p.1 + p.2) := by
    symm
    simpa [S, matchSet] using
      (Finset.sum_sigma (s := matchSet) (t := fun β => currentKept P j hj cut β)
        (f := fun p => childTerm P j hj v y0 x (p.1 + p.2)))
  have hR : (∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
        ∑ β' ∈ (P.matches_finite (j + 1) hj (Fin.snoc α a)).toFinset,
          smallTaylorCoeff v y0 β' * ∏ t, P.shifted (j + 1) t x ^ β' t) =
      ∑ q ∈ T, Complex.exp (-(q.1 : ℂ) * flagScales E x ⟨j, hj⟩) *
        (smallTaylorCoeff v y0 q.2 * ∏ t, P.shifted (j + 1) t x ^ q.2 t) := by
    simp only [T, Finset.sum_sigma, Finset.mul_sum]
  rw [hL, hR]
  refine Finset.sum_bij'
    (fun p (_ : p ∈ S) => (⟨P.nodeExponent j hj (p.1 + p.2), p.1 + p.2⟩ : Σ _ : ℝ, Fin P.count → ℕ))
    (fun q (_ : q ∈ T) =>
      (⟨fun t => if P.Early j t then q.2 t else 0,
        fun t => if P.Current j t then q.2 t else 0⟩ : Σ _ : Fin P.count → ℕ, Fin P.count → ℕ))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hβmem, hγmem⟩ := Finset.mem_sigma.mp hp
    have hβ : P.Matches j hj.le α p.1 := (matches_mem_iff P j hj.le α p.1).mp hβmem
    have hsupp : ∀ t, ¬ P.Current j t → p.2 t = 0 := (Finset.mem_filter.mp hγmem).2.1
    have hnode : P.nodeExponent j hj (p.1 + p.2) < cut := (Finset.mem_filter.mp hγmem).2.2
    have hchild : P.Matches (j + 1) hj (Fin.snoc α (P.nodeExponent j hj (p.1 + p.2))) (p.1 + p.2) :=
      (transition_matches_succ_iff P hj α (P.nodeExponent j hj (p.1 + p.2)) (p.1 + p.2)).2
        ⟨p.1, p.2, hβ, hsupp, rfl, rfl⟩
    have ha : P.nodeExponent j hj (p.1 + p.2) ∈ terms :=
      htermsCover _ hnode ⟨p.1 + p.2, hchild⟩
    refine Finset.mem_sigma.mpr ⟨ha, ?_⟩
    exact (matches_mem_iff P (j + 1) hj (Fin.snoc α (P.nodeExponent j hj (p.1 + p.2)))
      (p.1 + p.2)).mpr hchild
  · intro q hq
    obtain ⟨ha, hβ'mem⟩ := Finset.mem_sigma.mp hq
    have hβ' : P.Matches (j + 1) hj (Fin.snoc α q.1) q.2 :=
      (matches_mem_iff P (j + 1) hj (Fin.snoc α q.1) q.2).mp hβ'mem
    rcases transition_matches_succ_explicit P hj α q.1 q.2 hβ' with ⟨hM, hsupp, hsum, hnode⟩
    have hcut : P.nodeExponent j hj q.2 < cut := by
      rw [hnode]
      exact htermsCut q.1 ha
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · exact (matches_mem_iff P j hj.le α _).mpr hM
    · rw [hsum] at hcut
      exact mem_currentKept P hj hsupp hcut
  · intro p hp
    obtain ⟨hβmem, hγmem⟩ := Finset.mem_sigma.mp hp
    have hβ : P.Matches j hj.le α p.1 := (matches_mem_iff P j hj.le α p.1).mp hβmem
    have hsupp : ∀ t, ¬ P.Current j t → p.2 t = 0 := (Finset.mem_filter.mp hγmem).2.1
    obtain ⟨hearly, hcurrent⟩ := transition_early_current_split P j hj.le α hβ hsupp
    refine Sigma.ext (by simpa using hearly) (heq_of_eq (by simpa using hcurrent))
  · intro q hq
    obtain ⟨_ha, hβ'mem⟩ := Finset.mem_sigma.mp hq
    have hβ' : P.Matches (j + 1) hj (Fin.snoc α q.1) q.2 :=
      (matches_mem_iff P (j + 1) hj (Fin.snoc α q.1) q.2).mp hβ'mem
    rcases transition_matches_succ_explicit P hj α q.1 q.2 hβ' with ⟨_, _, hsum, hnode⟩
    refine Sigma.ext ?_ (heq_of_eq hsum.symm)
    · rw [← hsum, hnode]
  · intro p _hp
    unfold childTerm
    rw [mul_comm (smallTaylorCoeff v y0 (p.1 + p.2))
        (Complex.exp (-((P.nodeExponent j hj (p.1 + p.2) : ℝ) : ℂ) *
          flagScales E x ⟨j, hj⟩)),
      mul_assoc]


/-! ### Auxiliary facts for the first-index transition

Bookkeeping for the transition estimate: shifted monomials, the displacement of the current arguments, the
Cauchy bound of a next-band term, the splitting of a next-band term along a current-supported multi-index, and
the geometric sums over multi-indices. -/

/-- Shift monomials of an exponent vanishing before `j` agree at node `0` and node `j`. -/
private theorem transition_flagShiftFrom_eq_zero_before {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : RealFlagCoordinates F n b} (E : FlagChartExtension C) {j : ℕ}
    (ν : Space m) (h : ∀ l : Fin m, l.val < j → ν l = 0) (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 ν x = flagShiftFrom E j ν x := by
  classical
  unfold flagShiftFrom
  have hsum : (∑ l : Fin m, if 0 ≤ l.val then (ν l : ℂ) * flagScales E x l else 0) =
      ∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0 := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l.val < j
    · rw [h l hl]
      simp [not_le_of_gt hl]
    · have hge : j ≤ l.val := Nat.le_of_not_lt hl
      have h0 : 0 ≤ l.val := Nat.zero_le _
      simp [hge, h0]
  rw [hsum]

/-- A small argument that is not extracted at band `j` equals its shifted base there. -/
private theorem transition_argument_eq_shifted (P : FlagPresentation E) (j : ℕ)
    (t : Fin P.count) (ht : ¬ P.Early j t) (x : ComplexSpace (n + k)) :
    P.argument t x = P.shifted j t x := by
  unfold FlagPresentation.argument FlagPresentation.shifted
  rw [transition_flagShiftFrom_eq_zero_before E (P.exponent t) ?_ x]
  intro l hl
  have hle : j ≤ flagFirstIndex (P.exponent t) := Nat.le_of_not_lt ht
  exact transition_flagFirstIndex_zero_before l.isLt (lt_of_lt_of_le hl hle)

/-- The shifted power bases at node `j` multiply by adding the multi-indices. -/
private theorem transition_prod_shifted_pow_mul (P : FlagPresentation E) (j : ℕ)
    (x : ComplexSpace (n + k)) (β γ : Fin P.count → ℕ) :
    (∏ t, P.shifted j t x ^ β t) * (∏ t, P.shifted j t x ^ γ t) =
      ∏ t, P.shifted j t x ^ (β + γ) t := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Pi.add_apply, pow_add]

/-- On the current arguments the displacement monomial is the band-`j` shifted monomial. -/
private theorem transition_prod_displace (P : FlagPresentation E) (j : ℕ)
    (x : ComplexSpace (n + k)) (γ : Fin P.count → ℕ)
    (hγ : ∀ t, ¬ P.Current j t → γ t = 0) :
    (∏ t, (fun s => if P.Current j s then P.argument s x else 0) t ^ γ t) =
      ∏ t, P.shifted j t x ^ γ t := by
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases ht : P.Current j t
  · have ht' : (fun s => if P.Current j s then P.argument s x else 0) t = P.argument t x := by
      simp [ht]
    rw [ht', transition_argument_eq_shifted P j t (transition_not_early_of_current P j t ht) x]
  · have ht' : (fun s => if P.Current j s then P.argument s x else 0) t = 0 := by
      simp [ht]
    rw [ht', hγ t ht, pow_zero, pow_zero]

/-- A multi-index power of a coordinatewise bounded family is bounded by the power of the bound. -/
private theorem transition_norm_prod_pow_le {p : ℕ} {z : Fin p → ℂ} {B : ℝ}
    (hz : ∀ t, ‖z t‖ ≤ B) (γ : Fin p → ℕ) :
    ‖∏ t, z t ^ γ t‖ ≤ B ^ ∑ t, γ t := by
  rw [norm_prod]
  have hpow : ∀ t, ‖z t ^ γ t‖ ≤ B ^ γ t := by
    intro t
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz t) _
  refine le_trans (Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) fun t _ => hpow t) ?_
  rw [Finset.prod_pow_eq_pow_sum]

/-- A monomial vanishes when a base coordinate vanishes at a positive exponent. -/
private theorem transition_prod_pow_eq_zero {p : ℕ} {z : Fin p → ℂ} {γ : Fin p → ℕ}
    {t : Fin p} (hz : z t = 0) (hγ : γ t ≠ 0) : (∏ i, z i ^ γ i) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
  rw [hz, zero_pow hγ]

/-- The scale bookkeeping of the transition: `ρ⁻¹^(d+n) W^d (ρ/4)^n = (W/ρ)^d (1/4)^n`. -/
private theorem transition_arith (M ρ W : ℝ) (s n : ℕ) (hρ : 0 < ρ) :
    M * ρ⁻¹ ^ (s + n) * W ^ s * (ρ / 4) ^ n = M * (W / ρ) ^ s * (1 / 4) ^ n := by
  have hinv : ρ⁻¹ ^ n * ρ ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow]
  calc M * ρ⁻¹ ^ (s + n) * W ^ s * (ρ / 4) ^ n
      = M * (W ^ s * ρ⁻¹ ^ s) * (ρ⁻¹ ^ n * ρ ^ n) * (1 / 4) ^ n := by
        rw [pow_add, show (ρ / 4) ^ n = ρ ^ n * (1 / 4) ^ n by
          rw [← mul_pow]; congr 1; ring]
        ring
    _ = M * (W / ρ) ^ s * (1 / 4) ^ n := by
        rw [hinv, show (W / ρ) ^ s = W ^ s * ρ⁻¹ ^ s by rw [div_eq_mul_inv, mul_pow]]
        ring

/-- The Cauchy bound of a small Taylor coefficient at the evaluation point, from the polydisc estimate
`smallTaylorCoeff_norm_le_polydisc`. -/
private theorem transition_coeff_norm_le {p : ℕ} {room : Set ((Fin p → ℂ) × ComplexSpace n)}
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin p → ℂ) × ComplexSpace n} {ρ M : ℝ} (hρ : 0 < ρ)
    (hpoly : ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = y0.2 →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M)
    (β : Fin p → ℕ) :
    ‖smallTaylorCoeff v y0 β‖ ≤ M * ρ⁻¹ ^ (∑ t, β t) := by
  have h := smallTaylorCoeff_norm_le_polydisc (f := v) (c := y0) hρ
    (fun y hy2 hd => ⟨hv y (hpoly y hy2 hd).1, (hpoly y hy2 hd).2⟩) β
  rwa [div_eq_mul_inv, ← inv_pow] at h

/-- A next-band term is bounded by the Cauchy factor, the node-`j` exponential and `(W / ρ)` to the degree. -/
private theorem transition_childTerm_norm_le (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    {room : Set ((Fin P.count → ℂ) × ComplexSpace n)}
    {v : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin P.count → ℂ) × ComplexSpace n} {ρ M W : ℝ} (hρ : 0 < ρ)
    (hpoly : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = y0.2 →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M)
    (x : ComplexSpace (n + k))
    (hshift : ∀ t, ‖P.shifted (j + 1) t x‖ ≤ W) (β' : Fin P.count → ℕ) :
    ‖childTerm P j hj v y0 x β'‖ ≤
      M * (W / ρ) ^ (∑ t, β' t) *
        ‖Complex.exp (-((P.nodeExponent j hj β' : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
  unfold childTerm
  have hc := transition_coeff_norm_le hv hρ hpoly β'
  have hp := transition_norm_prod_pow_le hshift β'
  rw [norm_mul, norm_mul]
  have hpow : ρ⁻¹ ^ (∑ t, β' t) * W ^ (∑ t, β' t) = (W / ρ) ^ (∑ t, β' t) := by
    rw [div_eq_mul_inv, mul_pow, mul_comm]
  have hMc : 0 ≤ M * ρ⁻¹ ^ (∑ t, β' t) := (norm_nonneg _).trans hc
  calc ‖smallTaylorCoeff v y0 β'‖ *
        ‖Complex.exp (-((P.nodeExponent j hj β' : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ *
          ‖∏ t, P.shifted (j + 1) t x ^ β' t‖
      ≤ (M * ρ⁻¹ ^ (∑ t, β' t)) *
          ‖Complex.exp (-((P.nodeExponent j hj β' : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ *
            W ^ (∑ t, β' t) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) hp (norm_nonneg _)
          (mul_nonneg hMc (norm_nonneg _))
    _ = M * (ρ⁻¹ ^ (∑ t, β' t) * W ^ (∑ t, β' t)) *
          ‖Complex.exp (-((P.nodeExponent j hj β' : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
        ring
    _ = M * (W / ρ) ^ (∑ t, β' t) *
          ‖Complex.exp (-((P.nodeExponent j hj β' : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
        rw [hpow]

/-- Splitting a next-band term along a current-supported multi-index `η`: the node exponential of `β + γ`
and the displacement monomial of `η`. -/
private theorem transition_childTerm_split (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (y0 : (Fin P.count → ℂ) × ComplexSpace n) (x : ComplexSpace (n + k))
    (β γ η : Fin P.count → ℕ) (hη : ∀ t, ¬ P.Current j t → η t = 0) :
    childTerm P j hj v y0 x (β + γ + η) =
      smallTaylorCoeff v y0 (β + γ + η) *
        Complex.exp (-((P.nodeExponent j hj (β + γ) : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
          (∏ t, P.shifted (j + 1) t x ^ (β + γ) t) *
            ∏ t, (fun s => if P.Current j s then P.argument s x else 0) t ^ η t := by
  unfold childTerm
  have hprod : (∏ t, P.shifted (j + 1) t x ^ (β + γ + η) t) =
      (∏ t, P.shifted (j + 1) t x ^ (β + γ) t) * ∏ t, P.shifted (j + 1) t x ^ η t :=
    (transition_prod_shifted_pow_mul P (j + 1) x (β + γ) η).symm
  have hexp : Complex.exp (-((P.nodeExponent j hj (β + γ + η) : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) =
      Complex.exp (-((P.nodeExponent j hj (β + γ) : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
        Complex.exp (-((P.nodeExponent j hj η : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) := by
    rw [← Complex.exp_add, transition_nodeExponent_add P j hj (β + γ) η]
    congr 1
    push_cast
    ring
  have hdisp : (∏ t, (fun s => if P.Current j s then P.argument s x else 0) t ^ η t) =
      Complex.exp (-((P.nodeExponent j hj η : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
        ∏ t, P.shifted (j + 1) t x ^ η t := by
    rw [transition_prod_displace P j x η hη, transition_prod_shifted_eq P hj η x]
  rw [hexp, hprod, hdisp]
  ring

/-- The norm of a split next-band term: the Cauchy factor of `β + γ + η`, the node exponential of `β + γ`
and `(1/4)` to the degree of `η`. -/
private theorem transition_childTerm_split_norm (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    {room : Set ((Fin P.count → ℂ) × ComplexSpace n)}
    {v : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin P.count → ℂ) × ComplexSpace n} {ρ M W : ℝ} (hρ : 0 < ρ)
    (hpoly : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = y0.2 →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M)
    (x : ComplexSpace (n + k))
    (hshift : ∀ t, ‖P.shifted (j + 1) t x‖ ≤ W)
    (harg : ∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρ / 4)
    (β γ η : Fin P.count → ℕ) (hη : ∀ t, ¬ P.Current j t → η t = 0) :
    ‖childTerm P j hj v y0 x (β + γ + η)‖ ≤
      M * (W / ρ) ^ (∑ t, (β + γ) t) * (1 / 4 : ℝ) ^ (∑ t, η t) *
        ‖Complex.exp (-((P.nodeExponent j hj (β + γ) : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
  rw [transition_childTerm_split P hj v y0 x β γ η hη]
  have hz : ∀ t, ‖(fun s => if P.Current j s then P.argument s x else 0) t‖ ≤ ρ / 4 := by
    intro t
    by_cases ht : P.Current j t
    · simpa [ht] using harg t ht
    · have h0 : (fun s => if P.Current j s then P.argument s x else 0) t = 0 := by simp [ht]
      rw [h0, norm_zero]
      exact div_nonneg hρ.le (by norm_num)
  have hc := transition_coeff_norm_le hv hρ hpoly (β + γ + η)
  have hp := transition_norm_prod_pow_le hshift (β + γ)
  have hu := transition_norm_prod_pow_le hz η
  have hdeg : ∑ t, (β + γ + η) t = ∑ t, (β + γ) t + ∑ t, η t := by
    simp [Pi.add_apply, Finset.sum_add_distrib]
  rw [hdeg] at hc
  rw [norm_mul, norm_mul, norm_mul]
  have hE := norm_nonneg (Complex.exp (-((P.nodeExponent j hj (β + γ) : ℝ) : ℂ) *
    flagScales E x ⟨j, hj⟩))
  have hM : 0 ≤ M * ρ⁻¹ ^ (∑ t, (β + γ) t + ∑ t, η t) :=
    (norm_nonneg _).trans hc
  have hW : 0 ≤ W ^ (∑ t, (β + γ) t) := (norm_nonneg _).trans hp
  have hρ4 : 0 ≤ (ρ / 4) ^ (∑ t, η t) := pow_nonneg (div_nonneg hρ.le (by norm_num)) _
  calc ‖smallTaylorCoeff v y0 (β + γ + η)‖ *
        ‖Complex.exp (-((P.nodeExponent j hj (β + γ) : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ *
          ‖∏ t, P.shifted (j + 1) t x ^ (β + γ) t‖ *
            ‖∏ t, (fun s => if P.Current j s then P.argument s x else 0) t ^ η t‖
      ≤ (M * ρ⁻¹ ^ (∑ t, (β + γ) t + ∑ t, η t)) *
          ‖Complex.exp (-((P.nodeExponent j hj (β + γ) : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ *
            W ^ (∑ t, (β + γ) t) * (ρ / 4) ^ (∑ t, η t) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hc hE) hp (norm_nonneg _)
          (mul_nonneg hM hE)) hu (norm_nonneg _) (mul_nonneg (mul_nonneg hM hE) hW)
    _ = M * (W / ρ) ^ (∑ t, (β + γ) t) * (1 / 4 : ℝ) ^ (∑ t, η t) *
          ‖Complex.exp (-((P.nodeExponent j hj (β + γ) : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
        rw [← transition_arith M ρ W _ _ hρ]
        ring

/-- The geometric sum of the quarter-powers over multi-indices above `γ'`, and its summability. -/
private theorem transition_tsum_above {p : ℕ} (γ' : Fin p → ℕ) (c : ℝ) :
    Summable (fun γ : Fin p → ℕ =>
      if γ' ≤ γ then c * (1 / 4 : ℝ) ^ (∑ t, (γ - γ') t) else 0) ∧
    ∑' γ : Fin p → ℕ, (if γ' ≤ γ then c * (1 / 4 : ℝ) ^ (∑ t, (γ - γ') t) else 0) =
      c * (4 / 3 : ℝ) ^ p := by
  classical
  let g : (Fin p → ℕ) → (Fin p → ℕ) := fun η => η + γ'
  have hg : Function.Injective g := add_left_injective γ'
  let f : (Fin p → ℕ) → ℝ := fun γ =>
    if γ' ≤ γ then c * (1 / 4 : ℝ) ^ (∑ t, (γ - γ') t) else 0
  have hcomp : ∀ η, f (g η) = c * (1 / 4 : ℝ) ^ (∑ t, η t) := by
    intro η
    have h1 : γ' ≤ g η := by
      intro t
      show γ' t ≤ η t + γ' t
      exact Nat.le_add_left _ _
    have h2 : g η - γ' = η := by
      funext t
      simp [g]
    simp only [f, if_pos h1, h2]
  have hsupp : Function.support f ⊆ Set.range g := by
    intro γ hγ
    by_cases h : γ' ≤ γ
    · refine ⟨γ - γ', ?_⟩
      funext t
      have : γ' t ≤ γ t := h t
      simp only [g, Pi.add_apply, Pi.sub_apply]
      omega
    · exact absurd (by simp only [f, if_neg h]) hγ
  have hzero : ∀ γ ∉ Set.range g, f γ = 0 := by
    intro γ hγ
    by_contra hne
    exact hγ (hsupp (Function.mem_support.mpr hne))
  have hsum : Summable (fun η : Fin p → ℕ => c * (1 / 4 : ℝ) ^ (∑ t, η t)) :=
    (geom_pi_summable (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left c
  refine ⟨?_, ?_⟩
  · refine (hg.summable_iff hzero).mp ?_
    refine hsum.congr fun η => ?_
    exact (hcomp η).symm
  · rw [← hg.tsum_eq hsupp]
    simp_rw [hcomp]
    rw [tsum_mul_left, geom_fourth]

/-- Every multi-index of total degree at least `k` dominates one of total degree `k`. -/
private theorem transition_exists_le_sum {p : ℕ} :
    ∀ (k : ℕ) (γ : Fin p → ℕ), k ≤ ∑ t, γ t → ∃ γ' : Fin p → ℕ, γ' ≤ γ ∧ ∑ t, γ' t = k := by
  intro k
  induction k with
  | zero => intro γ _; exact ⟨0, fun t => Nat.zero_le _, by simp⟩
  | succ k ih =>
    intro γ hγ
    obtain ⟨t, ht⟩ : ∃ t, 0 < γ t := by
      by_contra hc
      push_neg at hc
      have : ∑ s, γ s = 0 := Finset.sum_eq_zero fun s _ => Nat.le_zero.mp (hc s)
      omega
    have hγ₁eq : (γ - Pi.single t 1) + Pi.single t 1 = γ := by
      funext s
      by_cases hs : s = t
      · subst hs
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [Pi.single_eq_of_ne hs]
    have hsum₁ : ∑ s, (γ - (Pi.single t (1 : ℕ) : Fin p → ℕ)) s +
        ∑ s, (Pi.single t (1 : ℕ) : Fin p → ℕ) s = ∑ s, γ s := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => congrFun hγ₁eq s
    have hone : ∑ s, (Pi.single t (1 : ℕ) : Fin p → ℕ) s = 1 := by
      simp
    obtain ⟨γ', hγ'le, hγ'sum⟩ := ih (γ - (Pi.single t (1 : ℕ) : Fin p → ℕ)) (by omega)
    refine ⟨γ' + Pi.single t 1, ?_, ?_⟩
    · rw [← hγ₁eq]
      exact add_le_add hγ'le (le_refl _)
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, hγ'sum, hone]

/-- The Taylor contribution of one multi-index: the next-band term when the multi-index is current-supported. -/
private def seriesTerm (P : FlagPresentation E) (j : ℕ) (hj : j < m)
    (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (y0 : (Fin P.count → ℂ) × ComplexSpace n) (x : ComplexSpace (n + k))
    (β γ : Fin P.count → ℕ) : ℂ :=
  if ∀ t, ¬ P.Current j t → γ t = 0 then childTerm P j hj v y0 x (β + γ) else 0

/-- The small Taylor coefficient of a fixed order is analytic in the evaluation point. -/
private theorem transition_smallTaylorCoeff_analyticOn {p : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)}
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room) (β : Fin p → ℕ) :
    AnalyticOnNhd ℂ (fun y => smallTaylorCoeff v y β) room := by
  intro y hy
  unfold smallTaylorCoeff
  have hI : AnalyticAt ℂ (iteratedFDeriv ℂ (multiIndexList β).length v) y :=
    (hv.iteratedFDeriv _) y hy
  have hL := (ContinuousMultilinearMap.apply ℂ
    (fun _ : Fin (multiIndexList β).length => (Fin p → ℂ) × ComplexSpace n) ℂ
    (fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n)))).analyticAt
    (iteratedFDeriv ℂ (multiIndexList β).length v y)
  exact ((hL.comp hI).div_const (c := ∏ t, ((β t).factorial : ℂ)))

open scoped ContDiff

/-- The sum of a function over `finRange` is the corresponding finite sum. -/
private theorem transition_list_sum_finRange {p : ℕ} (f : Fin p → ℕ) :
    ((List.finRange p).map f).sum = ∑ i, f i := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (fun n => f 0 + n) (ih (fun i => f i.succ))

/-- Each index occurs in `multiIndexList β` with multiplicity `β`. -/
private theorem transition_multiIndexList_count {p : ℕ} (β : Fin p → ℕ) (t : Fin p) :
    (multiIndexList β).count t = β t := by
  unfold multiIndexList
  rw [List.count_flatMap]
  simp only [Function.comp_def]
  rw [transition_list_sum_finRange]
  rw [Finset.sum_eq_single t (fun s _ hs => ?_) (fun ht => absurd (Finset.mem_univ t) ht)]
  · simp [List.count_replicate_self]
  · rw [List.count_replicate]; simp [beq_iff_eq, hs]

/-- Concatenating the words of two multi-indices permutes the word of their sum. -/
private theorem transition_multiIndexList_append_perm {p : ℕ} (β γ : Fin p → ℕ) :
    List.Perm (multiIndexList γ ++ multiIndexList β) (multiIndexList (β + γ)) := by
  rw [List.perm_iff_count]
  intro t
  rw [List.count_append, transition_multiIndexList_count, transition_multiIndexList_count,
    transition_multiIndexList_count, Pi.add_apply]
  simp [Nat.add_comm]

/-- Factorials multiply when the multi-indices have disjoint supports. -/
private theorem transition_prod_factorial_add {p : ℕ} {β γ : Fin p → ℕ}
    (h : ∀ t, β t = 0 ∨ γ t = 0) :
    (∏ t, (((β + γ) t).factorial : ℂ)) =
      (∏ t, ((β t).factorial : ℂ)) * ∏ t, ((γ t).factorial : ℂ) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rcases h t with ht | ht
  · simp [Pi.add_apply, ht, Nat.factorial_zero]
  · simp [Pi.add_apply, ht, Nat.factorial_zero]

/-- The directions of a word of coordinate derivatives of the small arguments (zero ordinary part). -/
private def transitionDirs {p n : ℕ} (w : List (Fin p)) :
    Fin w.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (w.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem transitionDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    transitionDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [transitionDirs]

private theorem transitionDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (transitionDirs (n := n) (i :: w)) = transitionDirs w := by
  funext r
  change transitionDirs (n := n) (i :: w) r.succ = transitionDirs (n := n) w r
  simp [transitionDirs]

/-- The derivative along the coordinate direction `i` of the small arguments. -/
private def transitionCoordDeriv {p n : ℕ} (i : Fin p)
    (g : (Fin p → ℂ) × ComplexSpace n → ℂ) (y : (Fin p → ℂ) × ComplexSpace n) : ℂ :=
  fderiv ℂ g y ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

/-- Iterated coordinate derivatives along a word; the head of the word is the outermost derivative. -/
private def transitionJet {p n : ℕ} : List (Fin p) →
    ((Fin p → ℂ) × ComplexSpace n → ℂ) → (Fin p → ℂ) × ComplexSpace n → ℂ
  | [], g => g
  | i :: w, g => transitionCoordDeriv i (transitionJet w g)

private theorem transitionCoordDeriv_congr {p n : ℕ} {U : Set ((Fin p → ℂ) × ComplexSpace n)}
    (hU : IsOpen U) {g₁ g₂ : (Fin p → ℂ) × ComplexSpace n → ℂ} (h : ∀ z ∈ U, g₁ z = g₂ z)
    (i : Fin p) {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ U) :
    transitionCoordDeriv i g₁ y = transitionCoordDeriv i g₂ y := by
  unfold transitionCoordDeriv
  refine congrArg (fun L : ((Fin p → ℂ) × ComplexSpace n) →L[ℂ] ℂ =>
    L ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))) (Filter.EventuallyEq.fderiv_eq ?_)
  filter_upwards [hU.mem_nhds hy] with z hz
  exact h z hz

private theorem transitionJet_congr {p n : ℕ} {U : Set ((Fin p → ℂ) × ComplexSpace n)}
    (hU : IsOpen U) {g₁ g₂ : (Fin p → ℂ) × ComplexSpace n → ℂ} (h : ∀ z ∈ U, g₁ z = g₂ z)
    (w : List (Fin p)) : ∀ y ∈ U, transitionJet w g₁ y = transitionJet w g₂ y := by
  induction w with
  | nil => intro y hy; exact h y hy
  | cons i w ih => intro y hy; exact transitionCoordDeriv_congr hU ih i hy

private theorem transitionJet_analyticOn {p n : ℕ} {U : Set ((Fin p → ℂ) × ComplexSpace n)}
    {f : (Fin p → ℂ) × ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f U) (w : List (Fin p)) :
    AnalyticOnNhd ℂ (transitionJet w f) U := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    intro y hy
    have hd : AnalyticAt ℂ (fderiv ℂ (transitionJet w f)) y := (ih y hy).fderiv
    exact ((ContinuousLinearMap.apply ℂ ℂ
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))).analyticAt _).comp hd

/-- Coordinate derivatives of an analytic function commute. -/
private theorem transitionCoordDeriv_comm {p n : ℕ}
    {g : (Fin p → ℂ) × ComplexSpace n → ℂ} {y : (Fin p → ℂ) × ComplexSpace n}
    (hg : AnalyticAt ℂ g y) (i j : Fin p) :
    transitionCoordDeriv i (transitionCoordDeriv j g) y =
      transitionCoordDeriv j (transitionCoordDeriv i g) y := by
  have hC : ContDiffAt ℂ ω g y := hg.contDiffAt
  have hfd : ContDiffAt ℂ 1 (fderiv ℂ g) y := hC.fderiv_right (m := 1) (by exact le_top)
  have hdiff : DifferentiableAt ℂ (fderiv ℂ g) y := hfd.differentiableAt (by norm_num)
  set a : (Fin p → ℂ) × ComplexSpace n := ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))
    with ha
  set b : (Fin p → ℂ) × ComplexSpace n := ((Pi.single j (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))
    with hb
  have hleft : fderiv ℂ (fun z => fderiv ℂ g z b) y a = fderiv ℂ (fderiv ℂ g) y a b := by
    have hconst : DifferentiableAt ℂ (fun _ : (Fin p → ℂ) × ComplexSpace n => b) y :=
      differentiableAt_const (𝕜 := ℂ) (E := (Fin p → ℂ) × ComplexSpace n) (x := y) (c := b)
    have h := fderiv_clm_apply hdiff hconst
    simpa using congrArg (fun L : ((Fin p → ℂ) × ComplexSpace n) →L[ℂ] ℂ => L a) h
  have hright : fderiv ℂ (fun z => fderiv ℂ g z a) y b = fderiv ℂ (fderiv ℂ g) y b a := by
    have hconst : DifferentiableAt ℂ (fun _ : (Fin p → ℂ) × ComplexSpace n => a) y :=
      differentiableAt_const (𝕜 := ℂ) (E := (Fin p → ℂ) × ComplexSpace n) (x := y) (c := a)
    have h := fderiv_clm_apply hdiff hconst
    simpa using congrArg (fun L : ((Fin p → ℂ) × ComplexSpace n) →L[ℂ] ℂ => L b) h
  unfold transitionCoordDeriv
  rw [hleft, hright]
  exact hC.isSymmSndFDerivAt_of_omega.eq a b

/-- Iterated coordinate derivatives of an analytic function depend only on the multiset of the word. -/
private theorem transitionJet_perm {p n : ℕ} {U : Set ((Fin p → ℂ) × ComplexSpace n)}
    (hU : IsOpen U) {f : (Fin p → ℂ) × ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {w1 w2 : List (Fin p)} (hperm : List.Perm w1 w2) :
    ∀ y ∈ U, transitionJet w1 f y = transitionJet w2 f y := by
  induction hperm with
  | nil => intro y _; rfl
  | cons a _h ih => intro y hy; exact transitionCoordDeriv_congr hU ih a hy
  | swap x y' l =>
    intro z hz
    exact transitionCoordDeriv_comm (transitionJet_analyticOn hf l z hz) y' x
  | trans _h12 _h23 ih12 ih23 =>
    intro z hz
    exact (ih12 z hz).trans (ih23 z hz)

/-- Iterated coordinate derivatives along a concatenated word are iterated along the two parts. -/
private theorem transitionJet_append {p n : ℕ} {U : Set ((Fin p → ℂ) × ComplexSpace n)}
    (hU : IsOpen U) {f : (Fin p → ℂ) × ComplexSpace n → ℂ} (w1 w2 : List (Fin p)) :
    ∀ y ∈ U, transitionJet (w1 ++ w2) f y = transitionJet w1 (transitionJet w2 f) y := by
  induction w1 with
  | nil => intro y _; rfl
  | cons i w1 ih => intro y hy; exact transitionCoordDeriv_congr hU ih i hy

/-- A constant factor passes through iterated coordinate derivatives. -/
private theorem transitionJet_const_mul {p n : ℕ} {U : Set ((Fin p → ℂ) × ComplexSpace n)}
    (hU : IsOpen U) {g : (Fin p → ℂ) × ComplexSpace n → ℂ} (hg : AnalyticOnNhd ℂ g U) (c : ℂ)
    (w : List (Fin p)) : ∀ y ∈ U, transitionJet w (fun z => c * g z) y = c * transitionJet w g y := by
  induction w with
  | nil => intro y _; rfl
  | cons i w ih =>
    intro y hy
    show transitionCoordDeriv i (transitionJet w (fun z => c * g z)) y = c * transitionCoordDeriv i (transitionJet w g) y
    rw [transitionCoordDeriv_congr hU ih i hy]
    have hd : DifferentiableAt ℂ (transitionJet w g) y :=
      ((transitionJet_analyticOn hg w) y hy).differentiableAt
    unfold transitionCoordDeriv
    rw [(hd.hasFDerivAt.const_mul c).fderiv]
    simp

/-- The derivative of a multilinear-valued function evaluated at fixed directions. -/
private theorem transition_fderiv_multilinear_apply {k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {T : E → ContinuousMultilinearMap ℂ (fun _ : Fin k => E) ℂ} {y : E}
    (hT : DifferentiableAt ℂ T y) (ds : Fin k → E) (v : E) :
    fderiv ℂ (fun z => T z ds) y v = fderiv ℂ T y v ds := by
  let L : ContinuousMultilinearMap ℂ (fun _ : Fin k => E) ℂ →L[ℂ] ℂ :=
    ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => E) ℂ ds
  have h := (L.hasFDerivAt.comp y hT.hasFDerivAt).fderiv
  have h2 : fderiv ℂ (fun z => L (T z)) y = L.comp (fderiv ℂ T y) := h
  have hfun : (fun z => T z ds) = fun z => L (T z) := rfl
  rw [hfun, h2]
  simp [L]

/-- The iterated coordinate derivative along a word is the iterated Fréchet derivative in the directions
of the word, at points of an open set where the function is analytic. -/
private theorem transitionJet_eq_iteratedFDeriv {p n : ℕ} {U : Set ((Fin p → ℂ) × ComplexSpace n)}
    (hU : IsOpen U) {f : (Fin p → ℂ) × ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (w : List (Fin p)) :
    ∀ y ∈ U, transitionJet w f y = iteratedFDeriv ℂ w.length f y (transitionDirs w) := by
  induction w with
  | nil => intro y _; exact (iteratedFDeriv_zero_apply _).symm
  | cons i w ih =>
    intro y hy
    have h1 : iteratedFDeriv ℂ (i :: w).length f y (transitionDirs (i :: w)) =
        fderiv ℂ (iteratedFDeriv ℂ w.length f) y
          ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) (transitionDirs w) := by
      have h0 := iteratedFDeriv_succ_apply_left (𝕜 := ℂ) (f := f) (x := y)
        (transitionDirs (n := n) (i :: w))
      rw [transitionDirs_cons_zero, transitionDirs_cons_tail] at h0
      exact h0
    have hT : DifferentiableAt ℂ (iteratedFDeriv ℂ w.length f) y :=
      ((hf.iteratedFDeriv w.length) y hy).differentiableAt
    have hev : transitionJet w f =ᶠ[nhds y]
        (fun z => iteratedFDeriv ℂ w.length f z (transitionDirs w)) := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact ih z hz
    show transitionCoordDeriv i (transitionJet w f) y = _
    unfold transitionCoordDeriv
    rw [hev.fderiv_eq, transition_fderiv_multilinear_apply hT, h1]

/-- The small Taylor coefficient is the jet of the value, divided by the factorials. -/
private theorem transition_smallTaylorCoeff_eq_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room) (w : Fin p → ℕ)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) :
    smallTaylorCoeff v y w = transitionJet (multiIndexList w) v y / ∏ t, ((w t).factorial : ℂ) := by
  unfold smallTaylorCoeff
  rw [transitionJet_eq_iteratedFDeriv hroom hv (multiIndexList w) y hy]
  rfl

/-- The Taylor coefficient of a Taylor coefficient: the shift identity for disjoint multi-indices. -/
private theorem transition_smallTaylorCoeff_of_smallTaylorCoeff {p : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin p → ℂ) × ComplexSpace n} (hy0 : y0 ∈ room) (β γ : Fin p → ℕ)
    (hdisj : ∀ t, β t = 0 ∨ γ t = 0) :
    smallTaylorCoeff (fun y => smallTaylorCoeff v y β) y0 γ = smallTaylorCoeff v y0 (β + γ) := by
  have hg : AnalyticOnNhd ℂ (fun y => smallTaylorCoeff v y β) room :=
    transition_smallTaylorCoeff_analyticOn hv β
  have hgeq : ∀ z ∈ room, smallTaylorCoeff v z β =
      (∏ t, ((β t).factorial : ℂ))⁻¹ * transitionJet (multiIndexList β) v z := by
    intro z hz
    rw [transition_smallTaylorCoeff_eq_jet hroom hv β hz, div_eq_inv_mul]
  have hL : smallTaylorCoeff (fun y => smallTaylorCoeff v y β) y0 γ =
      transitionJet (multiIndexList γ) (fun y => smallTaylorCoeff v y β) y0 /
        ∏ t, ((γ t).factorial : ℂ) :=
    transition_smallTaylorCoeff_eq_jet hroom hg γ hy0
  have hjet : transitionJet (multiIndexList γ) (fun y => smallTaylorCoeff v y β) y0 =
      (∏ t, ((β t).factorial : ℂ))⁻¹ *
        transitionJet (multiIndexList γ) (transitionJet (multiIndexList β) v) y0 := by
    rw [transitionJet_congr hroom hgeq (multiIndexList γ) y0 hy0,
      transitionJet_const_mul hroom (transitionJet_analyticOn hv (multiIndexList β))
        _ (multiIndexList γ) y0 hy0]
  have hcomp := transitionJet_append hroom (f := v) (multiIndexList γ) (multiIndexList β) y0 hy0
  have hperm := transitionJet_perm hroom hv (transition_multiIndexList_append_perm β γ) y0 hy0
  have hR : smallTaylorCoeff v y0 (β + γ) =
      transitionJet (multiIndexList (β + γ)) v y0 / ∏ t, (((β + γ) t).factorial : ℂ) :=
    transition_smallTaylorCoeff_eq_jet hroom hv (β + γ) hy0
  have hfac := transition_prod_factorial_add hdisj
  have hβne : (∏ t, ((β t).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hγne : (∏ t, ((γ t).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hL, hjet, ← hcomp, hperm, hR, hfac]
  field_simp


/-- The displaced Taylor expansion of a band-`j` coefficient in the current arguments. -/
private theorem transition_seriesTerm_hasSum (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (α : Space j) {room : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin P.count → ℂ) × ComplexSpace n} (hy0 : y0 ∈ room)
    (x : ComplexSpace (n + k)) {ρ M : ℝ} (hρ : 0 < ρ)
    (hpoly : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = y0.2 →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M)
    {β : Fin P.count → ℕ} (hβ : P.Matches j hj.le α β)
    (hu : ∀ t, ‖(fun s => if P.Current j s then P.argument s x else 0) t‖ ≤ ρ / 4) :
    HasSum (seriesTerm P j hj v y0 x β)
      (smallTaylorCoeff v (y0.1 + (fun s => if P.Current j s then P.argument s x else 0), y0.2) β *
        ∏ t, P.shifted j t x ^ β t) := by
  have hcβ := transition_smallTaylorCoeff_analyticOn hv β
  have hf : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = y0.2 →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ) →
        AnalyticAt ℂ (fun y => smallTaylorCoeff v y β) y :=
    fun y hy2 hd => hcβ y (hpoly y hy2 hd).1
  have hh : ∀ t, ‖(fun s => if P.Current j s then P.argument s x else 0) t‖ < ρ :=
    fun t => lt_of_le_of_lt (hu t) (by linarith)
  have hH := hasSum_smallTaylorCoeff_polydisc hρ hf hh
  have hH2 := hH.mul_right (∏ t, P.shifted j t x ^ β t)
  have hfun : seriesTerm P j hj v y0 x β = fun γ =>
      smallTaylorCoeff (fun y => smallTaylorCoeff v y β) y0 γ *
        (∏ t, (fun s => if P.Current j s then P.argument s x else 0) t ^ γ t) *
          (∏ t, P.shifted j t x ^ β t) := by
    funext γ
    unfold seriesTerm
    by_cases hsup : ∀ t, ¬ P.Current j t → γ t = 0
    · rw [if_pos hsup]
      have hdisj : ∀ t, β t = 0 ∨ γ t = 0 := by
        intro t
        by_cases ht : P.Current j t
        · exact Or.inl (hβ.1 t (transition_not_early_of_current P j t ht))
        · exact Or.inr (hsup t ht)
      rw [transition_smallTaylorCoeff_of_smallTaylorCoeff hroom hv hy0 β γ hdisj,
        transition_prod_displace P j x γ hsup, mul_assoc]
      have hm : (∏ t, P.shifted j t x ^ γ t) * (∏ t, P.shifted j t x ^ β t) =
          Complex.exp (-((P.nodeExponent j hj (β + γ) : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
            ∏ t, P.shifted (j + 1) t x ^ (β + γ) t := by
        rw [mul_comm, transition_prod_shifted_pow_mul P j x β γ,
          transition_prod_shifted_eq P hj (β + γ) x]
      rw [hm]
      unfold childTerm
      ring
    · rw [if_neg hsup]
      obtain ⟨t, ht, hγt⟩ : ∃ t, ¬ P.Current j t ∧ γ t ≠ 0 := by
        push_neg at hsup
        exact hsup
      have hzero : (∏ s, (fun s => if P.Current j s then P.argument s x else 0) s ^ γ s) = 0 :=
        transition_prod_pow_eq_zero (t := t) (by simp [ht]) hγt
      rw [hzero]
      simp
  rw [hfun]
  exact hH2

/-- The node-`j` charge of a multi-index `β` at degree `N`: the exponentials of its dropped partners. -/
private noncomputable def transitionCharge (P : FlagPresentation E) (j : ℕ) (hj : j < m) (cut : ℝ)
    (N : ℕ) (x : ComplexSpace (n + k)) (β : Fin P.count → ℕ) : ℝ :=
  ∑ γ ∈ Fintype.piFinset (fun _ : Fin P.count => Finset.range (N + 2)),
    if (∀ t, γ t ≠ 0 → P.Current j t) ∧ ∑ t, γ t ≤ N + 1 ∧
        (∑ t, γ t = N + 1 ∨ cut ≤ P.nodeExponent j hj (β + γ)) then
      ‖Complex.exp (-(P.nodeExponent j hj (β + γ) : ℂ) * flagScales E x ⟨j, hj⟩)‖
    else 0

/-- The charges of the matching multi-indices add up to the sum over the dropped pairs. -/
private theorem transition_charge_sum (P : FlagPresentation E) (j : ℕ) (hj : j < m)
    (α : Space j) (cut : ℝ) (N : ℕ) (x : ComplexSpace (n + k)) :
    ∑ β ∈ (P.matches_finite j hj.le α).toFinset, transitionCharge P j hj cut N x β =
      ∑ p ∈ P.droppedPairs j hj α cut N,
        ‖Complex.exp (-(P.nodeExponent j hj (p.1 + p.2) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
  classical
  unfold transitionCharge FlagPresentation.droppedPairs
  rw [Finset.sum_filter, Finset.sum_product]

/-- The tail of the displaced expansion at one matching multi-index is bounded by its charge. The
dropped partners of degree at most `N + 1` are bounded directly, and the partners of higher degree are
split along a partner of degree `N + 1`, whose quarter-power geometric sum gives the factor `(4/3)^count`. -/
private theorem transition_tail_bound (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (α : Space j) (cut : ℝ) (N : ℕ) {room : Set ((Fin P.count → ℂ) × ComplexSpace n)}
    {v : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin P.count → ℂ) × ComplexSpace n} {ρ M W : ℝ} (hρ : 0 < ρ)
    (hratio : 1 ≤ W / ρ)
    (hpoly : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = y0.2 →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M)
    (x : ComplexSpace (n + k))
    (hshift : ∀ t, ‖P.shifted (j + 1) t x‖ ≤ W)
    (harg : ∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρ / 4)
    {β : Fin P.count → ℕ} (hβ : P.Matches j hj.le α β) :
    ‖∑' γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β},
        seriesTerm P j hj v y0 x β γ.1‖ ≤
      (1 + (4 / 3 : ℝ) ^ P.count) * (M * (W / ρ) ^ (P.matchDegree j hj.le α + N + 1)) *
        transitionCharge P j hj cut N x β := by
  classical
  have hM : 0 ≤ M := by
    have hy := hpoly y0 rfl (fun _ => by simpa using hρ.le)
    exact (norm_nonneg _).trans hy.2
  have hratio0 : 0 ≤ W / ρ := by linarith
  have hdeg : ∑ t, β t ≤ P.matchDegree j hj.le α := by
    unfold FlagPresentation.matchDegree
    exact Finset.le_sup (f := fun β' : Fin P.count → ℕ => ∑ t, β' t)
      ((Set.Finite.mem_toFinset (P.matches_finite j hj.le α)).mpr hβ)
  set Nw := P.matchDegree j hj.le α + N + 1 with hNw
  have hpow : ∀ d, d ≤ Nw → (W / ρ) ^ d ≤ (W / ρ) ^ Nw :=
    fun d hd => pow_le_pow_right₀ hratio hd
  -- the three families of majorants
  let R : Finset (Fin P.count → ℕ) := Fintype.piFinset fun _ : Fin P.count => Finset.range (N + 2)
  let a : (Fin P.count → ℕ) → ℝ := fun γ' =>
    if (∀ t, γ' t ≠ 0 → P.Current j t) ∧ ∑ t, γ' t = N + 1 then
      M * (W / ρ) ^ (∑ t, (β + γ') t) *
        ‖Complex.exp (-((P.nodeExponent j hj (β + γ') : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖
    else 0
  let G : (Fin P.count → ℕ) → (Fin P.count → ℕ) → ℝ := fun γ' γ =>
    if γ' ≤ γ then a γ' * (1 / 4 : ℝ) ^ (∑ t, (γ - γ') t) else 0
  let S1 : (Fin P.count → ℕ) → ℝ := fun γ =>
    if γ ∉ currentKept P j hj cut β ∧ (∀ t, ¬ P.Current j t → γ t = 0) ∧ ∑ t, γ t ≤ N then
      M * (W / ρ) ^ Nw *
        ‖Complex.exp (-((P.nodeExponent j hj (β + γ) : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖
    else 0
  let second : (Fin P.count → ℕ) → ℝ := fun γ => ∑ γ' ∈ R, G γ' γ
  let mj : (Fin P.count → ℕ) → ℝ := fun γ => S1 γ + second γ
  have ha_nonneg : ∀ γ', 0 ≤ a γ' := by
    intro γ'
    dsimp only [a]
    split_ifs
    · exact mul_nonneg (mul_nonneg hM (pow_nonneg hratio0 _)) (norm_nonneg _)
    · exact le_refl _
  have hG_nonneg : ∀ γ' γ, 0 ≤ G γ' γ := by
    intro γ' γ
    dsimp only [G]
    split_ifs
    · exact mul_nonneg (ha_nonneg γ') (pow_nonneg (by norm_num) _)
    · exact le_refl _
  have hS1_nonneg : ∀ γ, 0 ≤ S1 γ := by
    intro γ
    dsimp only [S1]
    split_ifs
    · exact mul_nonneg (mul_nonneg hM (pow_nonneg hratio0 _)) (norm_nonneg _)
    · exact le_refl _
  have hmj_nonneg : ∀ γ, 0 ≤ mj γ := fun γ =>
    add_nonneg (hS1_nonneg γ) (Finset.sum_nonneg fun γ' _ => hG_nonneg γ' γ)
  -- summability
  have hG_summable : ∀ γ', Summable (fun γ => G γ' γ) := fun γ' =>
    (transition_tsum_above γ' (a γ')).1
  have hsecond_summable : Summable second :=
    summable_sum fun γ' _ => hG_summable γ'
  have hS1_zero : ∀ γ, γ ∉ R → S1 γ = 0 := by
    intro γ hγ
    dsimp only [S1]
    rw [if_neg]
    rintro ⟨_, _, hc⟩
    apply hγ
    refine Fintype.mem_piFinset.mpr fun t => Finset.mem_range.mpr ?_
    have h1 : γ t ≤ ∑ s, γ s :=
      Finset.single_le_sum (f := fun s => γ s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    omega
  have hS1_summable : Summable S1 := summable_of_ne_finset_zero hS1_zero
  have hmj_summable : Summable mj := hS1_summable.add hsecond_summable
  -- the pointwise majorant
  have hpt_T0 : ∀ γ : Fin P.count → ℕ, (∀ t, ¬ P.Current j t → γ t = 0) → ∑ t, γ t ≤ N →
      ‖childTerm P j hj v y0 x (β + γ)‖ ≤ M * (W / ρ) ^ Nw *
        ‖Complex.exp (-((P.nodeExponent j hj (β + γ) : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
    intro γ _ hγN
    have h := transition_childTerm_norm_le P hj hv hρ hpoly x hshift (β + γ)
    have hsumβγ : ∑ t, (β + γ) t ≤ Nw := by
      have : ∑ t, (β + γ) t = ∑ t, β t + ∑ t, γ t := by
        simp [Pi.add_apply, Finset.sum_add_distrib]
      omega
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow _ hsumβγ) hM) (norm_nonneg _)
  have hpt_T2 : ∀ γ γ' : Fin P.count → ℕ, (∀ t, ¬ P.Current j t → γ t = 0) →
      (∀ t, γ' t ≠ 0 → P.Current j t) → ∑ t, γ' t = N + 1 → γ' ≤ γ →
      ‖childTerm P j hj v y0 x (β + γ)‖ ≤ G γ' γ := by
    intro γ γ' hγ hγ'sup hγ'sum hle
    have hsplit : β + γ = β + γ' + (γ - γ') := by
      funext t
      have hle' : γ' t ≤ γ t := hle t
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    have hη : ∀ t, ¬ P.Current j t → (γ - γ') t = 0 := by
      intro t ht
      have h0 := hγ t ht
      simp only [Pi.sub_apply, h0, Nat.zero_sub]
    rw [hsplit]
    have h := transition_childTerm_split_norm P hj hv hρ hpoly x hshift harg β γ' (γ - γ') hη
    have hGeq : G γ' γ = a γ' * (1 / 4 : ℝ) ^ (∑ t, (γ - γ') t) := by
      dsimp only [G]
      rw [if_pos hle]
    have haeq : a γ' = M * (W / ρ) ^ (∑ t, (β + γ') t) *
        ‖Complex.exp (-((P.nodeExponent j hj (β + γ') : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
      dsimp only [a]
      rw [if_pos ⟨hγ'sup, hγ'sum⟩]
    rw [hGeq, haeq]
    exact h.trans (le_of_eq (by ring))
  -- every tail term is bounded by the majorant
  have hpoint : ∀ γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β},
      ‖seriesTerm P j hj v y0 x β γ.1‖ ≤ mj γ.1 := by
    intro γ
    obtain ⟨γ, hγS⟩ := γ
    unfold seriesTerm
    by_cases hsup : ∀ t, ¬ P.Current j t → γ t = 0
    · rw [if_pos hsup]
      by_cases hdeg' : ∑ t, γ t ≤ N
      · have hS : S1 γ = M * (W / ρ) ^ Nw *
            ‖Complex.exp (-((P.nodeExponent j hj (β + γ) : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
          dsimp only [S1]
          rw [if_pos ⟨hγS, hsup, hdeg'⟩]
        have h1 := hpt_T0 γ hsup hdeg'
        have h2 : 0 ≤ second γ := Finset.sum_nonneg fun γ' _ => hG_nonneg γ' γ
        show ‖childTerm P j hj v y0 x (β + γ)‖ ≤ S1 γ + second γ
        rw [hS]
        linarith
      · have hge : N + 1 ≤ ∑ t, γ t := by omega
        obtain ⟨γ', hle, hγ'sum⟩ := transition_exists_le_sum (N + 1) γ hge
        have hγ'sup : ∀ t, γ' t ≠ 0 → P.Current j t := by
          intro t ht
          by_contra hc
          have h0 := hsup t hc
          have : γ' t ≤ γ t := hle t
          exact ht (by omega)
        have hγ'R : γ' ∈ R := by
          refine Fintype.mem_piFinset.mpr fun t => Finset.mem_range.mpr ?_
          have h1 : γ' t ≤ ∑ s, γ' s :=
            Finset.single_le_sum (f := fun s => γ' s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
          omega
        have h1 := hpt_T2 γ γ' hsup hγ'sup hγ'sum hle
        have h2 : G γ' γ ≤ second γ :=
          Finset.single_le_sum (f := fun γ'' => G γ'' γ) (fun γ'' _ => hG_nonneg γ'' γ) hγ'R
        have h3 : 0 ≤ S1 γ := hS1_nonneg γ
        show ‖childTerm P j hj v y0 x (β + γ)‖ ≤ S1 γ + second γ
        linarith
    · rw [if_neg hsup, norm_zero]
      exact hmj_nonneg γ
  -- summing the majorant over the complement of the kept multi-indices
  have hsum_norm : Summable (fun γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β} =>
      ‖seriesTerm P j hj v y0 x β γ.1‖) :=
    (hmj_summable.subtype _).of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  have hmj_sub : Summable (fun γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β} =>
      mj γ.1) :=
    hmj_summable.subtype _
  have hGsum : ∀ γ', ∑' γ, G γ' γ = a γ' * (4 / 3 : ℝ) ^ P.count :=
    fun γ' => (transition_tsum_above γ' (a γ')).2
  have hsplit_mj : ∑' γ, mj γ = ∑ γ ∈ R, S1 γ + ∑ γ' ∈ R, a γ' * (4 / 3 : ℝ) ^ P.count := by
    rw [show mj = fun γ => S1 γ + second γ from rfl]
    rw [hS1_summable.tsum_add hsecond_summable, tsum_eq_sum (s := R) hS1_zero]
    congr 1
    dsimp only [second]
    rw [Summable.tsum_finsetSum (fun γ' _ => hG_summable γ')]
    refine Finset.sum_congr rfl fun γ' _ => hGsum γ'
  -- the two charge inequalities
  set K : ℝ := M * (W / ρ) ^ Nw with hK
  have hK0 : 0 ≤ K := mul_nonneg hM (pow_nonneg hratio0 _)
  have hpred_nonneg : ∀ γ : Fin P.count → ℕ, 0 ≤ (if (∀ t, γ t ≠ 0 → P.Current j t) ∧
      ∑ t, γ t ≤ N + 1 ∧ (∑ t, γ t = N + 1 ∨ cut ≤ P.nodeExponent j hj (β + γ)) then
        ‖Complex.exp (-(P.nodeExponent j hj (β + γ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ else 0) := by
    intro γ
    split_ifs
    · exact norm_nonneg _
    · exact le_refl _
  have hA : ∑ γ ∈ R, S1 γ ≤ K * transitionCharge P j hj cut N x β := by
    unfold transitionCharge
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ => ?_
    by_cases hc : γ ∉ currentKept P j hj cut β ∧ (∀ t, ¬ P.Current j t → γ t = 0) ∧
        ∑ t, γ t ≤ N
    · have hpred : (∀ t, γ t ≠ 0 → P.Current j t) ∧ ∑ t, γ t ≤ N + 1 ∧
          (∑ t, γ t = N + 1 ∨ cut ≤ P.nodeExponent j hj (β + γ)) := by
        refine ⟨fun t ht => ?_, by omega, Or.inr ?_⟩
        · by_contra hcur
          exact ht (hc.2.1 t hcur)
        · by_contra hlt
          push_neg at hlt
          exact hc.1 (mem_currentKept P hj hc.2.1 hlt)
      have hS : S1 γ = K * ‖Complex.exp (-((P.nodeExponent j hj (β + γ) : ℝ) : ℂ) *
          flagScales E x ⟨j, hj⟩)‖ := by
        dsimp only [S1]
        rw [if_pos hc, hK, mul_assoc]
      rw [hS, if_pos hpred]
    · have hS : S1 γ = 0 := by
        dsimp only [S1]
        rw [if_neg hc]
      rw [hS]
      exact mul_nonneg hK0 (hpred_nonneg γ)
  have hB : ∑ γ' ∈ R, a γ' ≤ K * transitionCharge P j hj cut N x β := by
    unfold transitionCharge
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun γ' _ => ?_
    by_cases hD : (∀ t, γ' t ≠ 0 → P.Current j t) ∧ ∑ t, γ' t = N + 1
    · have hpred : (∀ t, γ' t ≠ 0 → P.Current j t) ∧ ∑ t, γ' t ≤ N + 1 ∧
          (∑ t, γ' t = N + 1 ∨ cut ≤ P.nodeExponent j hj (β + γ')) :=
        ⟨hD.1, by omega, Or.inl hD.2⟩
      have hsle : ∑ t, (β + γ') t ≤ Nw := by
        have : ∑ t, (β + γ') t = ∑ t, β t + ∑ t, γ' t := by
          simp [Pi.add_apply, Finset.sum_add_distrib]
        omega
      have hao : a γ' = M * (W / ρ) ^ (∑ t, (β + γ') t) *
          ‖Complex.exp (-((P.nodeExponent j hj (β + γ') : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
        dsimp only [a]
        rw [if_pos hD]
      rw [hao, if_pos hpred, hK]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (hpow _ hsle) hM
    · have hao : a γ' = 0 := by
        dsimp only [a]
        rw [if_neg hD]
      rw [hao]
      exact mul_nonneg hK0 (hpred_nonneg γ')
  -- assemble
  have hc4 : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ P.count := pow_nonneg (by norm_num) _
  calc ‖∑' γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β},
          seriesTerm P j hj v y0 x β γ.1‖
      ≤ ∑' γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β},
          ‖seriesTerm P j hj v y0 x β γ.1‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β}, mj γ.1 :=
        hsum_norm.tsum_le_tsum hpoint hmj_sub
    _ ≤ ∑' γ, mj γ := Summable.tsum_subtype_le mj _ hmj_nonneg hmj_summable
    _ = ∑ γ ∈ R, S1 γ + ∑ γ' ∈ R, a γ' * (4 / 3 : ℝ) ^ P.count := hsplit_mj
    _ = ∑ γ ∈ R, S1 γ + (∑ γ' ∈ R, a γ') * (4 / 3 : ℝ) ^ P.count := by
        rw [Finset.sum_mul]
    _ ≤ K * transitionCharge P j hj cut N x β + (K * transitionCharge P j hj cut N x β) *
          (4 / 3 : ℝ) ^ P.count :=
        add_le_add hA (mul_le_mul_of_nonneg_right hB hc4)
    _ = (1 + (4 / 3 : ℝ) ^ P.count) * (M * (W / ρ) ^ Nw) * transitionCharge P j hj cut N x β := by
        rw [hK]
        ring

/- Proof sketch. `withValue` keeps `count`, exponents, factors and room, so `pointAt`, `Matches`, `shifted` are those of `P`
and `N`, `Nw`, `Cst` only depend on them (combinatorics of the finite matching set and Cauchy factors). Let `y₀ := P.pointAt (j+1) x`; `P.pointAt j x` differs from it exactly in the current arguments `t`
(first index `j`), where it takes the actual values `u_t := P.argument t x` (`FlagPresentation.pointAt`, `Early`).
By `extract_eq_sum` (finite matching sets, `matches_finite`), `extract j α x = ∑_{β ∈ M_j(α)} c_β(y₀ + u) ∏ shifted_j^β`
with `c_β(y) := smallTaylorCoeff P.value y β`. Taylor-expand `c_β` at `y₀` in the current coordinates to degree `N`: its
coefficient of `u^γ` is `c_{β+γ}(y₀)` (supports of `β` (early) and `γ` (current) are disjoint, so the binomial factor is
`1`: iterated derivatives commute, `smallTaylorCoeff` of `smallTaylorCoeff`), and the remainder is bounded on the polydisc
of radius `ρ` (Cauchy estimates for `c_β` on the radius-`ρ/2` polydisc: `‖c_β‖ ≤ M (2/ρ)^{|β|}`; multivariable Taylor
remainder `≤ M' ∑_{|γ| = N+1} ∏ (2 σ_t/ρ)^{γ_t}`, as in `multiTaylor_remainder_isBigO`, Pending/TaylorRemainder.lean).
For a current `t`, `u_t = shifted_j t x = exp (-ν_{t,j} Z_j) shifted_{j+1} t x` (`argument_eq_shifted`; `ν_t` vanishes before
`j`), so `∏ shifted_j^β ∏ u^γ = exp (-a Z_j) ∏ shifted_{j+1}^{β+γ}` with `a := ∑_t γ_t ν_{t,j}` (early `t` have no `j`-th
coordinate in `shifted_j` versus `shifted_{j+1}`: also split off `exp (-β_t ν_{t,j} Z_j)`; then `a` collects all of them and
equals the `j`-th coordinate of the matching sum, i.e. `β + γ` matches `snoc α a` at band `j + 1`). Group the retained
`(β, γ)` by `a`: the multi-indices `β' = β + γ` matching `snoc α a` with `a < cut` are exactly the decompositions with
`|γ| ≤ N` once `(N + 1) · min_t ν_{t,j} ≥ cut + max_β |nodeExponent β|` (choose `N` so; `ν_{t,j} > 0` for current `t`:
lexicographic positivity, `exponent_positive`), giving `∑_{a ∈ terms} exp (-a Z_j) extract (j+1) (snoc α a) x` (terms with no matching index contribute
`0`; `hterms`). Each dropped pair contributes `c_{β+γ}(y₀) exp (-a Z_j) ∏ shifted_{j+1}^{β+γ}` (or the Taylor
remainder term of the same shape at an intermediate point of the polydisc), bounded by
`M (2/ρ)^{|β|+|γ|} ‖exp (-a Z_j)‖ W^{|β|+|γ|}`; `|β| ≤ matchDegree` and `|γ| ≤ N + 1` give the explicit count
`Nw = matchDegree + N + 1` (`W / ρ ≥ 1`). The degree is explicit, `N := transitionDegree`: with `ν_min :=
currentExponentMin > 0` and `E := matchExponentBound ≥ |nodeExponent β|`, a pair with `|γ| = N + 1` has node exponent
`≥ -E + (N + 1) ν_min > cut` (`N ν_min ≥ cut + E`, `Nat.le_ceil`), and the other dropped pairs have it `≥ cut` by
definition: this is the first conjunct, and it also gives the grouping of the retained pairs by `a < cut` above.
The constants are explicit so that a plan's side weight can absorb `(W / ρ)^Nw` (the consumers need `θ · Nw ≤ 1/4`
for `W = exp (θ Re Z_j)`). -/
/-- The transition of the extraction of a flag presentation from band `j` to band `j + 1`, with the explicit
Taylor degree `transitionDegree` and exponent count `matchDegree + transitionDegree + 1` and a constant
depending only on the arguments (not on the value): every dropped monomial has node exponent at least the
cutoff, and the extraction at `j`
minus the retained children, each with its extracted exponential `exp (-a Z_j)`, is bounded by the sizes of the
dropped monomials in the arguments of first index `j` (Taylor remainder and exponents beyond the cutoff), when
the value is bounded on a polydisc of radius `ρ` about the evaluation point of band `j + 1`.
Source: `07-regular.tex:478–509`; `06-additive.tex` (dispersal by first indices). -/
theorem FlagPresentation.extract_transition_bound (P : FlagPresentation E) (j : ℕ) (hj : j < m)
    (α : Space j) (cut : ℝ) :
    (∀ p ∈ P.droppedPairs j hj α cut (P.transitionDegree j hj α cut), cut ≤ P.nodeExponent j hj (p.1 + p.2)) ∧
    ∃ Cst : ℝ, 0 ≤ Cst ∧
      ∀ (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hv : AnalyticOnNhd ℂ v P.room) (terms : Finset ℝ),
        (∀ a ∈ terms, a < cut) →
        (∀ a, a < cut → (∃ β, P.Matches (j + 1) hj (Fin.snoc α a) β) → a ∈ terms) →
        ∀ (x : ComplexSpace (n + k)) (M ρ W : ℝ), 0 < ρ → ρ ≤ 1 → 1 ≤ W →
          (∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = (P.pointAt (j + 1) x).2 →
            (∀ t, ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ ≤ ρ) → y ∈ P.room ∧ ‖v y‖ ≤ M) →
          (∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρ / 4) →
          (∀ t, ‖P.shifted (j + 1) t x‖ ≤ W) →
          ‖(P.withValue v hv).extract j hj.le α x -
              ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
                (P.withValue v hv).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
            Cst * M * (W / ρ) ^ (P.matchDegree j hj.le α + P.transitionDegree j hj α cut + 1) *
              ∑ p ∈ P.droppedPairs j hj α cut (P.transitionDegree j hj α cut),
                ‖Complex.exp (-(P.nodeExponent j hj (p.1 + p.2) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
  refine ⟨transition_droppedPair_exponent P j hj α cut, ?_⟩
  refine ⟨1 + (4 / 3 : ℝ) ^ P.count, by positivity, ?_⟩
  intro v hv terms htermsCut htermsCover x M ρ W hρ hρle hW hpoly harg hshift
  classical
  set N := P.transitionDegree j hj α cut with hN
  have hy0mem : P.pointAt (j + 1) x ∈ P.room :=
    (hpoly (P.pointAt (j + 1) x) rfl (fun t => by simpa using hρ.le)).1
  have hratio : 1 ≤ W / ρ := (one_le_div hρ).mpr (hρle.trans hW)
  set u : Fin P.count → ℂ := fun t => if P.Current j t then P.argument t x else 0 with hu_def
  have hu : ∀ t, ‖u t‖ ≤ ρ / 4 := by
    intro t
    by_cases ht : P.Current j t
    · simp only [hu_def, if_pos ht]
      exact harg t ht
    · simp only [hu_def, if_neg ht, norm_zero]
      exact div_nonneg hρ.le (by norm_num)
  have hpt : P.pointAt j x = ((P.pointAt (j + 1) x).1 + u, (P.pointAt (j + 1) x).2) :=
    transition_pointAt_succ_displace P j x
  have hexj : (P.withValue v hv).extract j hj.le α x =
      ∑ β ∈ (P.matches_finite j hj.le α).toFinset,
        smallTaylorCoeff v ((P.pointAt (j + 1) x).1 + u, (P.pointAt (j + 1) x).2) β *
          ∏ t, P.shifted j t x ^ β t := by
    rw [FlagPresentation.extract_eq_sum (P.withValue v hv) j hj.le α
      (P.matches_finite j hj.le α) x]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← hpt]
    rfl
  have hex1 : ∀ a : ℝ, (P.withValue v hv).extract (j + 1) hj (Fin.snoc α a) x =
      ∑ β' ∈ (P.matches_finite (j + 1) hj (Fin.snoc α a)).toFinset,
        smallTaylorCoeff v (P.pointAt (j + 1) x) β' * ∏ t, P.shifted (j + 1) t x ^ β' t := by
    intro a
    rw [FlagPresentation.extract_eq_sum (P.withValue v hv) (j + 1) hj (Fin.snoc α a)
      (P.matches_finite (j + 1) hj (Fin.snoc α a)) x]
    refine Finset.sum_congr rfl fun β' _ => ?_
    rfl
  have hterms : ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
        (P.withValue v hv).extract (j + 1) hj (Fin.snoc α a) x =
      ∑ β ∈ (P.matches_finite j hj.le α).toFinset, ∑ γ ∈ currentKept P j hj cut β,
        childTerm P j hj v (P.pointAt (j + 1) x) x (β + γ) := by
    have hk := kept_child_sum_eq P hj α cut terms htermsCut htermsCover v (P.pointAt (j + 1) x) x
    have hex : ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
        (P.withValue v hv).extract (j + 1) hj (Fin.snoc α a) x =
        ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
          ∑ β' ∈ (P.matches_finite (j + 1) hj (Fin.snoc α a)).toFinset,
            smallTaylorCoeff v (P.pointAt (j + 1) x) β' * ∏ t, P.shifted (j + 1) t x ^ β' t :=
      Finset.sum_congr rfl fun a _ => by rw [hex1 a]
    rw [hex, hk]
  have hroom : IsOpen P.room := P.room_open
  have hmon : ∀ β ∈ (P.matches_finite j hj.le α).toFinset,
      smallTaylorCoeff v ((P.pointAt (j + 1) x).1 + u, (P.pointAt (j + 1) x).2) β *
          ∏ t, P.shifted j t x ^ β t =
        ∑ γ ∈ currentKept P j hj cut β, childTerm P j hj v (P.pointAt (j + 1) x) x (β + γ) +
          ∑' γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β},
            seriesTerm P j hj v (P.pointAt (j + 1) x) x β γ.1 := by
    intro β hβ
    have hmatch : P.Matches j hj.le α β := (matches_mem_iff P j hj.le α β).mp hβ
    have hHas := transition_seriesTerm_hasSum P hj α hroom hv hy0mem x hρ hpoly hmatch hu
    have hsplit := hHas.summable.sum_add_tsum_subtype_compl (currentKept P j hj cut β)
    have hkept : ∑ γ ∈ currentKept P j hj cut β, seriesTerm P j hj v (P.pointAt (j + 1) x) x β γ =
        ∑ γ ∈ currentKept P j hj cut β, childTerm P j hj v (P.pointAt (j + 1) x) x (β + γ) := by
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [seriesTerm, if_pos (Finset.mem_filter.mp hγ).2.1]
    rw [← hkept, hsplit, hHas.tsum_eq]
  have hdiff : (P.withValue v hv).extract j hj.le α x -
        ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
          (P.withValue v hv).extract (j + 1) hj (Fin.snoc α a) x =
      ∑ β ∈ (P.matches_finite j hj.le α).toFinset,
        ∑' γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β},
          seriesTerm P j hj v (P.pointAt (j + 1) x) x β γ.1 := by
    rw [hexj, hterms, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [hmon β hβ]
    ring
  calc ‖(P.withValue v hv).extract j hj.le α x -
          ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
            (P.withValue v hv).extract (j + 1) hj (Fin.snoc α a) x‖
      = ‖∑ β ∈ (P.matches_finite j hj.le α).toFinset,
          ∑' γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β},
            seriesTerm P j hj v (P.pointAt (j + 1) x) x β γ.1‖ := by rw [hdiff]
    _ ≤ ∑ β ∈ (P.matches_finite j hj.le α).toFinset,
          ‖∑' γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β},
            seriesTerm P j hj v (P.pointAt (j + 1) x) x β γ.1‖ := norm_sum_le _ _
    _ ≤ ∑ β ∈ (P.matches_finite j hj.le α).toFinset,
          (1 + (4 / 3 : ℝ) ^ P.count) * (M * (W / ρ) ^ (P.matchDegree j hj.le α + N + 1)) *
            transitionCharge P j hj cut N x β :=
        Finset.sum_le_sum fun β hβ =>
          transition_tail_bound P hj α cut N hv hρ hratio hpoly x hshift harg
            ((matches_mem_iff P j hj.le α β).mp hβ)
    _ = (1 + (4 / 3 : ℝ) ^ P.count) * (M * (W / ρ) ^ (P.matchDegree j hj.le α + N + 1)) *
          ∑ β ∈ (P.matches_finite j hj.le α).toFinset, transitionCharge P j hj cut N x β := by
        rw [Finset.mul_sum]
    _ = (1 + (4 / 3 : ℝ) ^ P.count) * (M * (W / ρ) ^ (P.matchDegree j hj.le α + N + 1)) *
          ∑ p ∈ P.droppedPairs j hj α cut N,
            ‖Complex.exp (-(P.nodeExponent j hj (p.1 + p.2) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
        rw [transition_charge_sum]
    _ = (1 + (4 / 3 : ℝ) ^ P.count) * M * (W / ρ) ^ (P.matchDegree j hj.le α + N + 1) *
          ∑ p ∈ P.droppedPairs j hj α cut N,
            ‖Complex.exp (-(P.nodeExponent j hj (p.1 + p.2) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
        ring

end Hilbert16.OneRateLayers
