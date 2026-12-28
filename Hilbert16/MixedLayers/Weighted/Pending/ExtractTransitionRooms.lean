import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.Retest.PrefixSupport
/-!
# The first-index Taylor transition with constants common to all rooms and values
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/-! ## Auxiliary facts about first indices, shifts and node exponents

These are the bookkeeping facts that the transition estimate uses: the first nonzero
coordinate of a lexicographically positive exponent is positive, the entries before it
vanish, and the shift monomials split off one node at a time. -/

/-- A tuple whose first nonzero coordinate is negative is negative in the lexicographic
flag order. -/
private theorem exponentOfCoordinates_neg_of_leading {m : ℕ} {v : Space m} {j : Fin m}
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
      · simpa [hzeroHead]
      · rw [exponentOfCoordinates_zero m]
        exact ih (v := Fin.tail v) (j := j')
          (by simpa only [Fin.tail, hj'] using hj) (by
            intro l hl
            apply hzero l.succ
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hl)

private theorem flagFirstIndex_eq_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

private theorem flagFirstIndex_lt_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν < m := by
  rw [flagFirstIndex_eq_of_exists h]
  exact (Nat.find_spec h).1

private theorem flagFirstIndex_ne_zero_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) {hf : flagFirstIndex ν < m} :
    ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, hf⟩ : Fin m) = ⟨Nat.find h, (Nat.find_spec h).1⟩ := by
    apply Fin.ext
    exact flagFirstIndex_eq_of_exists h
  intro hzero
  exact (Nat.find_spec h).2 (by rwa [hidx] at hzero)

private theorem flagFirstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [flagFirstIndex_eq_of_exists hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

/-- The first nonzero coordinate of a lexicographically positive exponent tuple is positive. -/
private theorem flagFirstIndex_pos {m : ℕ} {ν : Space m} (hpos : 0 < exponentOfCoordinates m ν)
    {hf : flagFirstIndex ν < m} : 0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (funext fun l => h l.val l.isLt)
  have hnor : ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := flagFirstIndex_ne_zero_of_exists hex
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, hf⟩) 0 with hneg | heq | hgt
  · have hbefore : ∀ l, l < (⟨flagFirstIndex ν, hf⟩ : Fin m) → ν l = 0 := by
      intro l hl
      exact flagFirstIndex_zero_of_lt l.isLt hl
    have := exponentOfCoordinates_neg_of_leading hneg hbefore
    exact absurd this (not_lt.mpr hpos.le)
  · exact absurd heq hnor
  · exact hgt

/-- The shift monomial at node `j` splits off the node-`j` factor. -/
private theorem flagShiftFrom_succ {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C) {j : ℕ} (hj : j < m)
    (ν : Space m) (x : ComplexSpace (n + k)) :
    flagShiftFrom E j ν x =
      Complex.exp (-((ν ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
        flagShiftFrom E (j + 1) ν x := by
  classical
  set a : Fin m → ℂ := fun l => (ν l : ℂ) * flagScales E x l with ha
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

/-- The shift monomials at node `0` and node `j` agree when the exponent vanishes before `j`. -/
private theorem flagShiftFrom_eq_of_zero_before {m n k : ℕ} {F : FlagSignature m k}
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
private theorem FlagPresentation.argument_eq_shifted' (P : FlagPresentation E) (j : ℕ)
    (t : Fin P.count) (ht : ¬ P.Early j t) (x : ComplexSpace (n + k)) :
    P.argument t x = P.shifted j t x := by
  unfold FlagPresentation.argument FlagPresentation.shifted
  rw [flagShiftFrom_eq_of_zero_before E (P.exponent t) ?_ x]
  intro l hl
  have hle : j ≤ flagFirstIndex (P.exponent t) := Nat.le_of_not_lt ht
  exact flagFirstIndex_zero_of_lt l.isLt (lt_of_lt_of_le hl hle)

/-- The shifted power base at node `j` splits off the node-`j` exponential. -/
private theorem FlagPresentation.shifted_eq_mul (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (t : Fin P.count) (x : ComplexSpace (n + k)) :
    P.shifted j t x =
      Complex.exp (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
        P.shifted (j + 1) t x := by
  unfold FlagPresentation.shifted
  rw [flagShiftFrom_succ E hj, mul_assoc]

/-- Extraction at band `j + 1` is extraction at band `j` together with the arguments whose
first index is `j`. -/
private theorem FlagPresentation.early_succ_iff (P : FlagPresentation E) (j : ℕ)
    (t : Fin P.count) : P.Early (j + 1) t ↔ P.Early j t ∨ P.Current j t := by
  unfold FlagPresentation.Early FlagPresentation.Current
  omega

/-- An argument of first index `j` is not extracted at band `j`. -/
private theorem FlagPresentation.not_early_of_current (P : FlagPresentation E) (j : ℕ)
    (t : Fin P.count) (h : P.Current j t) : ¬ P.Early j t := by
  unfold FlagPresentation.Early FlagPresentation.Current at *
  omega

/-- The product of the shifted power bases at node `j` splits off the node-`j`
exponential of the node exponent. -/
private theorem FlagPresentation.prod_shifted_eq (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (β : Fin P.count → ℕ) (x : ComplexSpace (n + k)) :
    (∏ t, P.shifted j t x ^ β t) =
      Complex.exp (-((P.nodeExponent j hj β : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
        ∏ t, P.shifted (j + 1) t x ^ β t := by
  classical
  calc ∏ t, P.shifted j t x ^ β t
      = ∏ t, (Complex.exp (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
          P.shifted (j + 1) t x) ^ β t :=
        Finset.prod_congr rfl fun t _ => by rw [P.shifted_eq_mul hj t x]
    _ = ∏ t, (Complex.exp (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) ^ β t *
          P.shifted (j + 1) t x ^ β t) :=
        Finset.prod_congr rfl fun t _ => mul_pow _ _ _
    _ = (∏ t, Complex.exp (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) ^ β t) *
          ∏ t, P.shifted (j + 1) t x ^ β t := Finset.prod_mul_distrib
    _ = Complex.exp (∑ t, (β t : ℂ) *
            (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)) *
          ∏ t, P.shifted (j + 1) t x ^ β t := by
        congr 1
        calc (∏ t, Complex.exp (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) *
              flagScales E x ⟨j, hj⟩) ^ β t)
            = ∏ t, Complex.exp ((β t : ℂ) * (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) *
                flagScales E x ⟨j, hj⟩)) :=
              Finset.prod_congr rfl fun t _ =>
                (Complex.exp_nat_mul (x := -((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) *
                  flagScales E x ⟨j, hj⟩) (n := β t)).symm
          _ = Complex.exp (∑ t, (β t : ℂ) * (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) *
                flagScales E x ⟨j, hj⟩)) :=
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
        calc (∑ t, (β t : ℂ) * (-((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩))
            = ∑ t, -(((β t : ℝ) : ℂ) * ((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) *
                flagScales E x ⟨j, hj⟩) :=
              Finset.sum_congr rfl fun t _ => by push_cast; ring
          _ = -(∑ t, ((β t : ℝ) : ℂ) * ((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ) *
                flagScales E x ⟨j, hj⟩) := by rw [Finset.sum_neg_distrib]
          _ = -(∑ t, ((β t : ℝ) : ℂ) * ((P.exponent t ⟨j, hj⟩ : ℝ) : ℂ)) *
                flagScales E x ⟨j, hj⟩ := by
              rw [neg_mul, ← Finset.sum_mul]

/-- The node exponent is additive in the multi-index. -/
private theorem FlagPresentation.nodeExponent_add (P : FlagPresentation E) (j : ℕ) (hj : j < m)
    (β γ : Fin P.count → ℕ) :
    P.nodeExponent j hj (β + γ) = P.nodeExponent j hj β + P.nodeExponent j hj γ := by
  unfold FlagPresentation.nodeExponent
  simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

/-- A multi-index matches the prefix `snoc α a` at band `j + 1` exactly when it is the sum of a
multi-index matching `α` at band `j` and one supported on the arguments of first index `j`, with
node-`j` exponent `a`. -/
private theorem FlagPresentation.matches_succ_iff (P : FlagPresentation E) {j : ℕ} (hj : j < m)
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
          flagFirstIndex_zero_of_lt (lt_of_lt_of_le l.isLt hj.le) hlt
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
            rw [P.early_succ_iff j t]
            exact not_or.mpr ⟨h1, h2⟩
          have hz : β' t = 0 := hsupp t h3
          simp only [h1, h2, if_false, Pi.add_apply, hz, add_zero]
    · have h := hrow (Fin.last j)
      rw [Fin.snoc_last] at h
      simpa only [FlagPresentation.nodeExponent, Fin.val_last] using h
  · rintro ⟨β, γ, ⟨hβsupp, hβrows⟩, hγ, rfl, hnode⟩
    refine ⟨?_, fun l' => ?_⟩
    · intro t ht
      have h1 : ¬ P.Early j t := fun h => ht ((P.early_succ_iff j t).mpr (Or.inl h))
      have h2 : ¬ P.Current j t := fun h => ht ((P.early_succ_iff j t).mpr (Or.inr h))
      simp only [Pi.add_apply, hβsupp t h1, hγ t h2, add_zero]
    · rcases Fin.eq_castSucc_or_eq_last l' with ⟨l, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]
        have hzero : (∑ t, (γ t : ℝ) * P.exponent t ⟨l.val, lt_of_lt_of_le l.isLt hj.le⟩) = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          by_cases hc : P.Current j t
          · have hc' : flagFirstIndex (P.exponent t) = j := hc
            have hz : P.exponent t ⟨l.val, lt_of_lt_of_le l.isLt hj.le⟩ = 0 :=
              flagFirstIndex_zero_of_lt (lt_of_lt_of_le l.isLt hj.le) (by omega)
            rw [hz, mul_zero]
          · rw [hγ t hc, Nat.cast_zero, zero_mul]
        have hsplit : (∑ t, ((β + γ) t : ℝ) * P.exponent t ⟨l.val, lt_of_lt_of_le l.isLt hj.le⟩) =
            (∑ t, (β t : ℝ) * P.exponent t ⟨l.val, lt_of_lt_of_le l.isLt hj.le⟩) +
              ∑ t, (γ t : ℝ) * P.exponent t ⟨l.val, lt_of_lt_of_le l.isLt hj.le⟩ := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => by
            simp only [Pi.add_apply, Nat.cast_add, add_mul]
        have hgoal : (∑ t, ((β + γ) t : ℝ) * P.exponent t ⟨l.val, lt_of_lt_of_le l.isLt hj.le⟩) = α l := by
          rw [hsplit, hzero, add_zero, hβrows l]
        exact hgoal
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
          rw [hsum, ← P.nodeExponent_add j hj β γ, hnode]
        exact hgoal

/-- At a band `j ≤ m` only finitely many multi-indices match a given prefix: each argument
whose first index is below `j` carries a positive leading coordinate, so the matching
conditions bound every entry level by level. -/
private theorem FlagPresentation.matches_finite' (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m)
    (α : Space j) : {β : Fin P.count → ℕ | P.Matches j hj α β}.Finite := by
  classical
  have key : ∀ l : ℕ, l ≤ j → ∃ B : Fin P.count → ℕ, ∀ β : Fin P.count → ℕ,
      (∀ t, l ≤ flagFirstIndex (P.exponent t) → β t = 0) →
      (∀ l' : Fin j, l'.val < l →
        ∑ t, (β t : ℝ) * P.exponent t ⟨l'.val, lt_of_lt_of_le l'.isLt hj⟩ = α l') →
      ∀ t, β t ≤ B t := by
    intro l hl
    induction l with
    | zero => exact ⟨fun _ => 0, fun β hsupp _ t => by
        rw [hsupp t (Nat.zero_le _)]⟩
    | succ l ih =>
      obtain ⟨B, hB⟩ := ih (Nat.le_of_succ_le hl)
      have hlj : l < j := Nat.lt_of_succ_le hl
      let ν : Fin P.count → ℝ := fun t => P.exponent t ⟨l, lt_of_lt_of_le hlj hj⟩
      let R : ℝ := α ⟨l, hlj⟩ + ∑ s, (B s : ℝ) * |ν s|
      refine ⟨fun t => if flagFirstIndex (P.exponent t) = l then Nat.ceil (R / ν t) else B t, ?_⟩
      intro β hsupp hrows t
      have hνzero : ∀ s, l < flagFirstIndex (P.exponent s) → ν s = 0 :=
        fun s hs => flagFirstIndex_zero_of_lt (lt_of_lt_of_le hlj hj) hs
      have hνpos : ∀ s, flagFirstIndex (P.exponent s) = l → 0 < ν s := by
        intro s hs
        have hfm : flagFirstIndex (P.exponent s) < m := by
          rw [hs]; exact lt_of_lt_of_le hlj hj
        have hp := flagFirstIndex_pos (P.exponent_positive s) (hf := hfm)
        simpa only [ν, hs] using hp
      -- the vector with the arguments of first index `l` deleted
      let β' : Fin P.count → ℕ := fun s => if flagFirstIndex (P.exponent s) < l then β s else 0
      have hβ'supp : ∀ s, l ≤ flagFirstIndex (P.exponent s) → β' s = 0 := by
        intro s hs
        show (if flagFirstIndex (P.exponent s) < l then β s else 0) = 0
        rw [if_neg (Nat.not_lt.mpr hs)]
      have hβ'rows : ∀ l' : Fin j, l'.val < l →
          ∑ s, (β' s : ℝ) * P.exponent s ⟨l'.val, lt_of_lt_of_le l'.isLt hj⟩ = α l' := by
        intro l' hl'
        rw [← hrows l' (by omega)]
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : flagFirstIndex (P.exponent s) < l
        · simp only [β', if_pos hs]
        · have hz : P.exponent s ⟨l'.val, lt_of_lt_of_le l'.isLt hj⟩ = 0 :=
            flagFirstIndex_zero_of_lt (lt_of_lt_of_le l'.isLt hj) (by omega)
          simp only [β', if_neg hs, Nat.cast_zero, zero_mul, hz, mul_zero]
      have hβ'bound := hB β' hβ'supp hβ'rows
      by_cases ht : flagFirstIndex (P.exponent t) = l
      · have hνt : 0 < ν t := hνpos t ht
        have hrow := hrows ⟨l, hlj⟩ (Nat.lt_succ_self l)
        -- split the row sum into the levels below `l` and the level `l`
        have hoff : ∀ s, ¬ flagFirstIndex (P.exponent s) = l → ¬ flagFirstIndex (P.exponent s) < l →
            (β s : ℝ) * ν s = 0 := by
          intro s h1 h2
          have : l < flagFirstIndex (P.exponent s) := by omega
          rw [hνzero s this, mul_zero]
        have hlow : -(∑ s, (B s : ℝ) * |ν s|) ≤
            ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l),
              (β s : ℝ) * ν s := by
          have hterm : ∀ s, -((B s : ℝ) * |ν s|) ≤ (β s : ℝ) * ν s := by
            intro s
            by_cases hs : flagFirstIndex (P.exponent s) < l
            · have hbs : β s ≤ B s := by
                have := hβ'bound s
                simpa only [β', if_pos hs] using this
              have h1 : (β s : ℝ) * (-|ν s|) ≤ (β s : ℝ) * ν s :=
                mul_le_mul_of_nonneg_left (neg_abs_le (ν s)) (Nat.cast_nonneg _)
              have h2 : (B s : ℝ) * (-|ν s|) ≤ (β s : ℝ) * (-|ν s|) := by
                apply mul_le_mul_of_nonpos_right _ (neg_nonpos.mpr (abs_nonneg (ν s)))
                simpa using hbs
              nlinarith [h1, h2]
            · by_cases hsl : flagFirstIndex (P.exponent s) = l
              · have hpos := hνpos s hsl
                nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (β s)) hpos.le,
                  mul_nonneg (Nat.cast_nonneg (α := ℝ) (B s)) (abs_nonneg (ν s))]
              · have hνs : ν s = 0 := hνzero s (by omega)
                simp [hνs]
          calc -(∑ s, (B s : ℝ) * |ν s|) = ∑ s, -((B s : ℝ) * |ν s|) := by
                rw [← Finset.sum_neg_distrib]
            _ ≤ ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l),
                  -((B s : ℝ) * |ν s|) := by
                have hcomp : (∑ s ∈ Finset.univ.filter
                    (fun s => ¬ flagFirstIndex (P.exponent s) < l),
                      -((B s : ℝ) * |ν s|)) ≤ 0 :=
                  Finset.sum_nonpos fun s _ =>
                    neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
                have hsplit2 := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
                  (p := fun s => flagFirstIndex (P.exponent s) < l)
                  (f := fun s => -((B s : ℝ) * |ν s|))
                linarith [hsplit2]
            _ ≤ ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l),
                  (β s : ℝ) * ν s :=
                Finset.sum_le_sum fun s _ => hterm s
        have hgroup : (β t : ℝ) * ν t ≤
            ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) = l), (β s : ℝ) * ν s := by
          refine Finset.single_le_sum (f := fun s => (β s : ℝ) * ν s) ?_ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
          intro s hs
          by_cases hse : flagFirstIndex (P.exponent s) = l
          · exact mul_nonneg (Nat.cast_nonneg _) (hνpos s hse).le
          · have := Finset.mem_filter.mp hs
            exact absurd this.2 hse
        have hsplit : (∑ s, (β s : ℝ) * ν s) =
            (∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) = l), (β s : ℝ) * ν s) +
              ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l), (β s : ℝ) * ν s := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun s => flagFirstIndex (P.exponent s) = l)]
          congr 1
          refine (Finset.sum_subset ?_ ?_).symm
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            omega
          · intro s hst hns
            exact hoff s (by simpa using hst) (by simpa using hns)
        simp only [if_pos ht]
        have hmain : (β t : ℝ) * ν t ≤ R := by
          have hrowν : (∑ s, (β s : ℝ) * ν s) = α ⟨l, hlj⟩ := by
            have h := hrow
            simpa only [ν] using h
          have h1 : (∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) = l),
              (β s : ℝ) * ν s) = α ⟨l, hlj⟩ -
                ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l), (β s : ℝ) * ν s := by
            linarith [hsplit, hrowν]
          have h2 : α ⟨l, hlj⟩ - ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l),
              (β s : ℝ) * ν s ≤ R := by
            have hlow' := hlow
            dsimp only [R]
            linarith
          linarith
        have hb : (β t : ℝ) ≤ R / ν t := (le_div_iff₀ hνt).mpr hmain
        exact_mod_cast le_trans hb (Nat.le_ceil (R / ν t))
      · simp only [if_neg ht]
        by_cases hlt : flagFirstIndex (P.exponent t) < l
        · have := hβ'bound t
          simpa only [β', if_pos hlt] using this
        · have : β t = 0 := hsupp t (by omega)
          simp only [this, Nat.cast_zero]
          exact Nat.zero_le _
  obtain ⟨B, hB⟩ := key j le_rfl
  have hsub : {β : Fin P.count → ℕ | P.Matches j hj α β} ⊆
      ↑(Fintype.piFinset fun t => Finset.range (B t + 1)) := by
    intro β hβ
    obtain ⟨hsupp, hrows⟩ := hβ
    have hsupp' : ∀ t, j ≤ flagFirstIndex (P.exponent t) → β t = 0 := by
      intro t ht
      exact hsupp t (by
        show ¬ flagFirstIndex (P.exponent t) < j
        omega)
    refine Fintype.mem_piFinset.mpr fun t => ?_
    have hbt : β t ≤ B t := hB β hsupp' (fun l' _ => hrows l') t
    simp only [Finset.mem_range]
    omega
  exact (Fintype.piFinset fun t => Finset.range (B t + 1)).finite_toSet.subset hsub

/-- The extracted label function is the finite sum over the matching multi-indices. -/
private theorem FlagPresentation.extract_eq_sum' (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m)
    (α : Space j) (x : ComplexSpace (n + k)) :
    P.extract j hj α x = ∑ β ∈ (P.matches_finite' j hj α).toFinset,
      smallTaylorCoeff P.value (P.pointAt j x) β * ∏ t, P.shifted j t x ^ β t := by
  classical
  have hfin := P.matches_finite' j hj α
  rw [FlagPresentation.extract]
  rw [finsum_eq_sum_of_support_subset _
    (s := hfin.toFinset) (f := fun β => if P.Matches j hj α β then
      smallTaylorCoeff P.value (P.pointAt j x) β * ∏ t, P.shifted j t x ^ β t else 0)]
  · apply Finset.sum_congr rfl
    intro β hβ
    have hmem : P.Matches j hj α β := (Set.Finite.mem_toFinset hfin).mp hβ
    simp only [hmem, if_true]
  · intro β hβ
    simp only [Function.mem_support] at hβ
    by_contra hmem
    have hnot : ¬ P.Matches j hj α β := fun h => hmem ((Set.Finite.mem_toFinset hfin).mpr h)
    simp only [hnot, if_false] at hβ
    exact hβ rfl

open Hilbert16.Blueprint.Elimination
open scoped Topology

private theorem polydiscTaylor_deriv_affine_comp {n : ℕ} {G : ComplexSpace n → ℂ}
    {x v : ComplexSpace n} {z : ℂ} (hG : DifferentiableAt ℂ G (x + z • v)) :
    deriv (fun ζ : ℂ => G (x + ζ • v)) z = fderiv ℂ G (x + z • v) v := by
  let L : ℂ → ComplexSpace n := fun ζ => x + ζ • v
  have hL : HasDerivAt L v z := by
    dsimp [L]
    simpa [add_comm] using ((hasDerivAt_id z).smul_const v).add_const x
  have hG' : HasFDerivAt G (fderiv ℂ G (x + z • v)) (L z) := by
    simpa [L] using hG.hasFDerivAt
  have hcomp := HasFDerivAt.comp (x := z) hG' hL.hasFDerivAt
  calc
    deriv (fun ζ : ℂ => G (x + ζ • v)) z = deriv (G ∘ L) z := rfl
    _ = fderiv ℂ G (x + z • v) v := by
      rw [hcomp.hasDerivAt.deriv]
      simp

private theorem polydiscTaylor_replicate_line_deriv {n : ℕ}
    {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hf : AnalyticOnNhd ℂ f U) (i : Fin n) (x : ComplexSpace n) {r : ℝ}
    (hline : ∀ z ∈ Metric.ball (0 : ℂ) r,
      x + z • Pi.single i (1 : ℂ) ∈ U) :
    ∀ k z, z ∈ Metric.ball (0 : ℂ) r →
      iteratedDeriv k (fun ζ : ℂ => f (x + ζ • Pi.single i (1 : ℂ))) z =
        complexProfileJet (List.replicate k i) f (x + z • Pi.single i (1 : ℂ)) := by
  intro k
  induction k with
  | zero =>
      intro z hz
      simp [complexProfileJet]
  | succ k ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have heq : (iteratedDeriv k (fun ζ : ℂ => f (x + ζ • Pi.single i 1))) =ᶠ[𝓝 z]
          (fun ζ : ℂ => complexProfileJet (List.replicate k i) f
            (x + ζ • Pi.single i 1)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with ζ hζ
        exact ih ζ hζ
      rw [heq.deriv_eq]
      have hy : x + z • Pi.single i (1 : ℂ) ∈ U := hline z hz
      have hG : DifferentiableAt ℂ (complexProfileJet (List.replicate k i) f)
          (x + z • Pi.single i 1) :=
        (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf (List.replicate k i)
          _ hy).differentiableAt
      simpa only [List.replicate_succ, Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        Hilbert16.AdditivePrimitives.coordDeriv] using
        (polydiscTaylor_deriv_affine_comp
          (G := complexProfileJet (List.replicate k i) f)
          (x := x) (v := Pi.single i 1) (z := z) hG)

private theorem polydiscTaylor_snoc_add_last {n : ℕ} (X : ComplexSpace n) (z : ℂ) :
    Fin.snoc X z = Fin.snoc X (0 : ℂ) + z • Pi.single (Fin.last n) (1 : ℂ) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc]

private theorem polydiscTaylor_snoc_mem_closedBall {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {X : ComplexSpace n} {z : ℂ}
    (hX : X ∈ Metric.closedBall 0 r) (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    Fin.snoc X z ∈ Metric.closedBall (0 : ComplexSpace (n + 1)) r := by
  have hXnorm : ‖X‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hX
  have hznorm : ‖z‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa [Fin.snoc_last] using hznorm
  · rw [Fin.snoc_castSucc]
    exact (norm_le_pi_norm X i).trans hXnorm

private theorem polydiscTaylor_init_norm_le {n : ℕ} (X : ComplexSpace (n + 1)) :
    ‖Fin.init X‖ ≤ ‖X‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg X)).2
  intro i
  change ‖X (Fin.castSucc i)‖ ≤ ‖X‖
  exact norm_le_pi_norm X (Fin.castSucc i)

private theorem polydiscTaylor_last_norm_le {n : ℕ} (X : ComplexSpace (n + 1)) :
    ‖X (Fin.last n)‖ ≤ ‖X‖ := norm_le_pi_norm X (Fin.last n)

private def polydiscTaylor_snocCLM (n : ℕ) :
    ComplexSpace n →L[ℂ] ComplexSpace (n + 1) :=
  ContinuousLinearMap.pi (Fin.lastCases 0 (fun i => ContinuousLinearMap.proj i))

private theorem polydiscTaylor_snocCLM_apply (n : ℕ) (X : ComplexSpace n) :
    polydiscTaylor_snocCLM n X = Fin.snoc X 0 := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [polydiscTaylor_snocCLM]
  · simp [polydiscTaylor_snocCLM, Fin.castSucc_inj]

private theorem polydiscTaylor_snocCLM_single (n : ℕ) (i : Fin n) :
    polydiscTaylor_snocCLM n (Pi.single i (1 : ℂ)) =
      Pi.single (Fin.castSucc i) 1 := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [polydiscTaylor_snocCLM]
  · by_cases h : k = i
    · subst k
      simp [polydiscTaylor_snocCLM]
    · have h' : k.castSucc ≠ i.castSucc := fun hki => h (Fin.castSucc_inj.mp hki)
      simp [polydiscTaylor_snocCLM, h, h']

private theorem polydiscTaylor_fderiv_snoc {n : ℕ} {G : ComplexSpace (n + 1) → ℂ}
    {X : ComplexSpace n} (hG : DifferentiableAt ℂ G (Fin.snoc X 0)) (i : Fin n) :
    fderiv ℂ (fun Y : ComplexSpace n => G (Fin.snoc Y 0)) X (Pi.single i 1) =
      fderiv ℂ G (Fin.snoc X 0) (Pi.single (Fin.castSucc i) 1) := by
  let S := polydiscTaylor_snocCLM n
  have hmap : HasFDerivAt S S X := S.hasFDerivAt
  have hG' : DifferentiableAt ℂ G (S X) := by
    change DifferentiableAt ℂ G (polydiscTaylor_snocCLM n X)
    rw [polydiscTaylor_snocCLM_apply]
    exact hG
  have hcomp := hG'.hasFDerivAt.comp X hmap
  rw [show (fun Y : ComplexSpace n => G (Fin.snoc Y 0)) = G ∘ S by
      funext Y
      change G (Fin.snoc Y 0) = G (polydiscTaylor_snocCLM n Y)
      rw [← polydiscTaylor_snocCLM_apply],
    hcomp.fderiv, ContinuousLinearMap.comp_apply, polydiscTaylor_snocCLM_single,
    polydiscTaylor_snocCLM_apply]

private theorem polydiscTaylor_slice_jet {n : ℕ}
    {f : ComplexSpace (n + 1) → ℂ} {U : Set (ComplexSpace (n + 1))}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) (m : ℕ) (w : List (Fin n)) :
    ∀ X : ComplexSpace n, Fin.snoc X (0 : ℂ) ∈ U →
      complexProfileJet w
        (fun Y => complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) X =
      complexProfileJet (List.map Fin.castSucc w ++ List.replicate m (Fin.last n)) f
        (Fin.snoc X (0 : ℂ)) := by
  induction w with
  | nil =>
      intro X hX
      rfl
  | cons i w ih =>
      intro X hX
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons]
      have hnear : {Y : ComplexSpace n | Fin.snoc Y (0 : ℂ) ∈ U} ∈ 𝓝 X := by
        let S := polydiscTaylor_snocCLM n
        have hX' : S X ∈ U := by
          simpa [S, polydiscTaylor_snocCLM_apply] using hX
        have hpre := S.continuous.continuousAt.preimage_mem_nhds
            (hU.mem_nhds hX')
        have hpre' : {Y : ComplexSpace n | S Y ∈ U} ∈ 𝓝 X := by
          convert hpre using 1 <;> rfl
        simpa [S, polydiscTaylor_snocCLM_apply] using hpre'
      have hfun : complexProfileJet w
          (fun Y => complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) =ᶠ[𝓝 X]
          (fun Y => complexProfileJet (List.map Fin.castSucc w ++
            List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) := by
        filter_upwards [hnear] with Y hY
        exact ih Y hY
      rw [Hilbert16.AdditivePrimitives.coordDeriv, hfun.fderiv_eq]
      have hG : DifferentiableAt ℂ
          (complexProfileJet (List.map Fin.castSucc w ++
            List.replicate m (Fin.last n)) f) (Fin.snoc X (0 : ℂ)) := by
        exact (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf
          (List.map Fin.castSucc w ++ List.replicate m (Fin.last n))
          (Fin.snoc X (0 : ℂ)) hX).differentiableAt
      rw [polydiscTaylor_fderiv_snoc hG i]
      change fderiv ℂ
          (complexProfileJet (List.map Fin.castSucc w ++ List.replicate m (Fin.last n)) f)
          (Fin.snoc X (0 : ℂ)) (Pi.single (Fin.castSucc i) 1) =
        fderiv ℂ
          (complexProfileJet (List.map Fin.castSucc w ++ List.replicate m (Fin.last n)) f)
          (Fin.snoc X (0 : ℂ)) (Pi.single (Fin.castSucc i) 1)
      rfl

private theorem polydiscTaylor_sliceJet_analytic {n : ℕ}
    {f : ComplexSpace (n + 1) → ℂ} {U : Set (ComplexSpace (n + 1))}
    (hf : AnalyticOnNhd ℂ f U) (m : ℕ) {X : ComplexSpace n}
    (hX : Fin.snoc X (0 : ℂ) ∈ U) :
    AnalyticAt ℂ (fun Y : ComplexSpace n =>
      complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) X := by
  have hJet := Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf
    (List.replicate m (Fin.last n)) (Fin.snoc X (0 : ℂ)) hX
  let S := polydiscTaylor_snocCLM n
  have hJet' : AnalyticAt ℂ (complexProfileJet (List.replicate m (Fin.last n)) f) (S X) := by
    simpa only [S, polydiscTaylor_snocCLM_apply] using hJet
  have hMap : AnalyticAt ℂ (fun Y : ComplexSpace n => S Y) X := S.analyticAt X
  have hcomp := AnalyticAt.comp
    (g := complexProfileJet (List.replicate m (Fin.last n)) f)
    (f := fun Y : ComplexSpace n => S Y) (x := X) hJet' hMap
  have hEq : (fun Y : ComplexSpace n =>
      complexProfileJet (List.replicate m (Fin.last n)) f (S Y)) =ᶠ[𝓝 X]
      (fun Y => complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) := by
    filter_upwards with Y
    rw [polydiscTaylor_snocCLM_apply]
  exact hcomp.congr hEq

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

private def polydiscTaylorTerm {n : ℕ} (f : ComplexSpace n → ℂ)
    (X : ComplexSpace n) (α : Fin n → ℕ) : ℂ :=
  complexProfileJet ((List.finRange n).flatMap (fun i => List.replicate (α i) i)) f 0 /
    (∏ i, ((α i).factorial : ℂ)) * ∏ i, X i ^ α i

/-- The multi-index term in the last coordinate splits as a coefficient jet times a monomial. -/
private theorem polydiscTaylorTerm_snoc {n : ℕ}
    {f : ComplexSpace (n + 1) → ℂ} {U : Set (ComplexSpace (n + 1))}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U)
    (h0 : (0 : ComplexSpace (n + 1)) ∈ U)
    (Y : ComplexSpace n) (z : ℂ) (β : Fin n → ℕ) (m : ℕ) :
    polydiscTaylorTerm (fun V => (m.factorial : ℂ)⁻¹ *
        complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc V 0)) Y β * z ^ m =
      polydiscTaylorTerm f (Fin.snoc Y z) (Fin.snoc β m) := by
  let raw : ComplexSpace n → ℂ := fun V =>
    complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc V 0)
  let coeff : ComplexSpace n → ℂ := fun V => (m.factorial : ℂ)⁻¹ * raw V
  let U' : Set (ComplexSpace n) := polydiscTaylor_snocCLM n ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (polydiscTaylor_snocCLM n).continuous
  have hzeroSnoc : (Fin.snoc (0 : ComplexSpace n) (0 : ℂ) : ComplexSpace (n + 1)) = 0 := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
  have hzeroU : (Fin.snoc (0 : ComplexSpace n) (0 : ℂ) : ComplexSpace (n + 1)) ∈ U := by
    rw [hzeroSnoc]; exact h0
  have hzeroU' : (0 : ComplexSpace n) ∈ U' := by
    change polydiscTaylor_snocCLM n 0 ∈ U
    rw [polydiscTaylor_snocCLM_apply]
    exact hzeroU
  have hrawAn : AnalyticOnNhd ℂ raw U' := by
    intro V hV
    have hV' : Fin.snoc V (0 : ℂ) ∈ U := by
      rw [← polydiscTaylor_snocCLM_apply]
      exact hV
    exact polydiscTaylor_sliceJet_analytic hf m hV'
  let wβ := (List.finRange n).flatMap (fun i => List.replicate (β i) i)
  have hconst := Hilbert16.AdditivePrimitives.complexProfileJet_const_mul
    hU' hrawAn ((m.factorial : ℂ)⁻¹) wβ 0 hzeroU'
  have hjetConst : complexProfileJet wβ coeff 0 =
      (m.factorial : ℂ)⁻¹ * complexProfileJet wβ raw 0 := by
    simpa [coeff, raw] using hconst
  have hslice := polydiscTaylor_slice_jet hf hU m wβ 0 hzeroU
  have hjet : complexProfileJet wβ coeff 0 =
      (m.factorial : ℂ)⁻¹ *
        complexProfileJet (List.map Fin.castSucc wβ ++
          List.replicate m (Fin.last n)) f 0 := by
    rw [hjetConst, hslice, hzeroSnoc]
  let αsnoc : Fin (n + 1) → ℕ := Fin.snoc β m
  have hword :
      (List.finRange (n + 1)).flatMap (fun i => List.replicate (αsnoc i) i) =
        List.map Fin.castSucc wβ ++ List.replicate m (Fin.last n) := by
    have hcast : ∀ i : Fin n, αsnoc i.castSucc = β i := by
      intro i
      simp [αsnoc, Fin.snoc_castSucc]
    have hlast : αsnoc (Fin.last n) = m := by simp [αsnoc, Fin.snoc_last]
    simp [wβ, hcast, hlast, List.finRange_succ_last, List.flatMap_append,
      List.flatMap_map, List.map_flatMap]
  have hfactorial :
      (∏ i : Fin (n + 1), ((αsnoc i).factorial : ℂ)) =
        (∏ i : Fin n, ((β i).factorial : ℂ)) * (m.factorial : ℂ) := by
    rw [Fin.prod_univ_castSucc]
    simp [αsnoc, Fin.snoc_castSucc, Fin.snoc_last]
  have hmonomial :
      (∏ i : Fin (n + 1), (Fin.snoc Y z i) ^ (αsnoc i)) =
        (∏ i : Fin n, Y i ^ β i) * z ^ m := by
    rw [Fin.prod_univ_castSucc]
    simp [αsnoc, Fin.snoc_castSucc, Fin.snoc_last]
  have hβfact : (∏ i : Fin n, ((β i).factorial : ℂ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmfact : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  simp only [polydiscTaylorTerm, coeff, raw]
  rw [hjet, hword, hfactorial, hmonomial]
  field_simp [hβfact, hmfact]

/-- Taylor expansion of one coordinate on a disc that stays inside the domain. -/
private theorem polydiscTaylor_line_hasSum {n : ℕ}
    {f : ComplexSpace (n + 1) → ℂ} {U : Set (ComplexSpace (n + 1))}
    (hf : AnalyticOnNhd ℂ f U) {Y : ComplexSpace n} {s : ℝ} (hs : 0 < s)
    (hline : ∀ w : ℂ, ‖w‖ ≤ s → Fin.snoc Y w ∈ U) {z : ℂ} (hz : ‖z‖ < s) :
    HasSum (fun m : ℕ => (m.factorial : ℂ)⁻¹ *
        complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y 0) * z ^ m)
      (f (Fin.snoc Y z)) := by
  let g : ℂ → ℂ := fun w => f (Fin.snoc Y w : ComplexSpace (n + 1))
  have hmap : DifferentiableOn ℂ
      (fun w : ℂ => (Fin.snoc Y w : ComplexSpace (n + 1))) (Metric.closedBall 0 s) := by
    have heq : (fun w : ℂ => (Fin.snoc Y w : ComplexSpace (n + 1))) =
        fun w => (Fin.snoc Y (0 : ℂ) : ComplexSpace (n + 1)) +
          w • Pi.single (Fin.last n) (1 : ℂ) := by
      funext w
      exact polydiscTaylor_snoc_add_last Y w
    rw [heq]
    simpa [add_comm] using
      ((differentiable_id.smul_const (Pi.single (Fin.last n) (1 : ℂ))).add_const
        ((Fin.snoc Y (0 : ℂ) : ComplexSpace (n + 1)))).differentiableOn
  have hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) s) := by
    refine hf.differentiableOn.comp hmap ?_
    intro w hw
    exact hline w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
  let ρ : NNReal := ⟨s, le_of_lt hs⟩
  have hρ : 0 < ρ := by exact_mod_cast hs
  have hp := hg.hasFPowerSeriesOnBall hρ
  have hzE : z ∈ Metric.eball (0 : ℂ) ↑ρ := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
    exact hz
  have hsum := hp.hasSum_iteratedFDeriv hzE
  have hge : g = fun ζ =>
      f (Fin.snoc Y (0 : ℂ) + ζ • Pi.single (Fin.last n) (1 : ℂ)) := by
    funext ζ
    unfold g
    rw [polydiscTaylor_snoc_add_last]
  have hlineOpen : ∀ w ∈ Metric.ball (0 : ℂ) s,
      Fin.snoc Y (0 : ℂ) + w • Pi.single (Fin.last n) (1 : ℂ) ∈ U := by
    intro w hw
    rw [← polydiscTaylor_snoc_add_last]
    apply hline
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact hw.le
  have hrep := polydiscTaylor_replicate_line_deriv hf (Fin.last n) (Fin.snoc Y (0 : ℂ))
    hlineOpen
  have hterm (m : ℕ) :
      (m.factorial : ℂ)⁻¹ • (iteratedFDeriv ℂ m g 0 fun _ => z) =
        (m.factorial : ℂ)⁻¹ *
          complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y 0) * z ^ m := by
    have hjet : iteratedDeriv m g 0 =
        complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y 0) := by
      have hrep0 := hrep m 0 (Metric.mem_ball_self hs)
      simp only [zero_smul, add_zero] at hrep0
      rw [hge]
      exact hrep0
    have hmapS := (iteratedFDeriv ℂ m g 0).map_smul_univ
      (fun _ : Fin m => z) (fun _ => (1 : ℂ))
    have hpow : (∏ _ : Fin m, z) = z ^ m := by simp
    calc
      (m.factorial : ℂ)⁻¹ • (iteratedFDeriv ℂ m g 0 fun _ => z)
          = (m.factorial : ℂ)⁻¹ • (z ^ m • iteratedDeriv m g 0) := by
            rw [show (fun _ : Fin m => z) = fun i => z • (fun _ => (1 : ℂ)) i by
              funext i; simp, hmapS, hpow, iteratedDeriv_eq_iteratedFDeriv]
          _ = (m.factorial : ℂ)⁻¹ *
              complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y 0) * z ^ m := by
            rw [hjet, smul_eq_mul, smul_eq_mul]
            ring
  have hsum' : HasSum (fun m => (m.factorial : ℂ)⁻¹ *
      complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y 0) * z ^ m)
      (g (0 + z)) := HasSum.congr_fun hsum fun m => (hterm m).symm
  simpa [g, zero_add] using hsum'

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

/-- Cauchy bound for one monomial of the Taylor series, inside a closed polydisc. -/
private theorem polydiscTaylorTerm_norm_le {n : ℕ}
    {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)} {R M s0 : ℝ}
    (hf : AnalyticOnNhd ℂ f U) (hs0 : 0 < s0) (hs0R : s0 ≤ R)
    (hball : Metric.closedBall (0 : ComplexSpace n) R ⊆ U)
    (hbound : ∀ X ∈ Metric.closedBall (0 : ComplexSpace n) R, ‖f X‖ ≤ M)
    {X : ComplexSpace n} (hX : ∀ i, ‖X i‖ ≤ s0) (α : Fin n → ℕ) :
    ‖polydiscTaylorTerm f X α‖ ≤ M * ∏ i, (‖X i‖ / s0) ^ α i := by
  have hr : ∀ i : Fin n, 0 < s0 := fun _ => hs0
  have hR0 : 0 ≤ R := hs0.le.trans hs0R
  have hUpoly : ∀ Y : ComplexSpace n, (∀ i, ‖Y i - (0 : ComplexSpace n) i‖ ≤ s0) → Y ∈ U := by
    intro Y hY
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR0]
    intro i
    have hYi : ‖Y i‖ ≤ s0 := by simpa using hY i
    exact hYi.trans hs0R
  have hMpoly : ∀ Y : ComplexSpace n, (∀ i, ‖Y i - (0 : ComplexSpace n) i‖ ≤ s0) → ‖f Y‖ ≤ M := by
    intro Y hY
    apply hbound
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR0]
    intro i
    have hYi : ‖Y i‖ ≤ s0 := by simpa using hY i
    exact hYi.trans hs0R
  have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
    (c := (0 : ComplexSpace n)) (r := fun _ : Fin n => s0) hf hr hUpoly hMpoly α
  have hmono : ‖∏ i, X i ^ α i‖ = ∏ i, ‖X i‖ ^ α i := by
    rw [norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_pow]
  have hnonneg : 0 ≤ ∏ i, ‖X i‖ ^ α i :=
    Finset.prod_nonneg fun i _ => pow_nonneg (norm_nonneg _) _
  have hsplit : (∏ i, (s0)⁻¹ ^ α i) * ∏ i, ‖X i‖ ^ α i =
      ∏ i, (‖X i‖ / s0) ^ α i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_pow, div_eq_mul_inv, mul_comm]
  calc
    ‖polydiscTaylorTerm f X α‖ =
        ‖complexProfileJet ((List.finRange n).flatMap (fun i => List.replicate (α i) i)) f 0 /
            ∏ i, ((α i).factorial : ℂ)‖ * ‖∏ i, X i ^ α i‖ := by
      rw [polydiscTaylorTerm, norm_mul]
    _ = ‖complexProfileJet ((List.finRange n).flatMap (fun i => List.replicate (α i) i)) f 0 /
            ∏ i, ((α i).factorial : ℂ)‖ * ∏ i, ‖X i‖ ^ α i := by rw [hmono]
    _ ≤ (M * ∏ i, (s0)⁻¹ ^ α i) * ∏ i, ‖X i‖ ^ α i :=
      mul_le_mul_of_nonneg_right hjet hnonneg
    _ = M * ∏ i, (‖X i‖ / s0) ^ α i := by rw [mul_assoc, hsplit]

private theorem polydiscTaylorTerm_norm_summable {n : ℕ}
    {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)} {R M : ℝ}
    (hf : AnalyticOnNhd ℂ f U) (hR : 0 < R)
    (hball : Metric.closedBall (0 : ComplexSpace n) R ⊆ U)
    (hbound : ∀ X ∈ Metric.closedBall (0 : ComplexSpace n) R, ‖f X‖ ≤ M)
    {X : ComplexSpace n} (hX : ‖X‖ < R) :
    Summable (fun α : Fin n → ℕ => ‖polydiscTaylorTerm f X α‖) := by
  have hM0 : 0 ≤ M := by
    have hzero : (0 : ComplexSpace n) ∈ Metric.closedBall 0 R := by
      simpa [Metric.mem_closedBall, dist_self] using hR.le
    exact (norm_nonneg (f 0)).trans (hbound 0 hzero)
  set s0 : ℝ := (‖X‖ + R) / 2 with hs0def
  have hs0 : 0 < s0 := by rw [hs0def]; linarith [norm_nonneg X, hX, hR]
  have hs0X : ‖X‖ < s0 := by rw [hs0def]; linarith [hX]
  have hs0R : s0 ≤ R := by rw [hs0def]; linarith [norm_nonneg X]
  let r : Fin n → ℝ := fun i => ‖X i‖ / s0
  have hr0 : ∀ i, 0 ≤ r i := fun i => div_nonneg (norm_nonneg _) hs0.le
  have hr1 : ∀ i, r i < 1 := by
    intro i
    rw [div_lt_one hs0]
    exact (norm_le_pi_norm X i).trans_lt hs0X
  have hle : ∀ α : Fin n → ℕ, ‖polydiscTaylorTerm f X α‖ ≤ M * ∏ i, r i ^ α i := by
    intro α
    have hcoord : ∀ i, ‖X i‖ ≤ s0 := fun i => (norm_le_pi_norm X i).trans hs0X.le
    simpa [r, div_pow] using
      polydiscTaylorTerm_norm_le hf hs0 hs0R hball hbound hcoord α
  have hgeom : Summable (fun α : Fin n → ℕ => M * ∏ i, r i ^ α i) :=
    (summable_geom_pi r hr0 hr1).mul_left M
  exact hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hle

/-- A function analytic and bounded on a closed polydisc is the sum of its Taylor series
on the concentric open polydisc of the same radius. -/
private theorem polydiscTaylorTerm_hasSum_full (n : ℕ) :
    ∀ {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)} {R M : ℝ}
      (hR : 0 < R) (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
      (hball : Metric.closedBall (0 : ComplexSpace n) R ⊆ U)
      (hbound : ∀ X ∈ Metric.closedBall (0 : ComplexSpace n) R, ‖f X‖ ≤ M)
      {X : ComplexSpace n} (hX : ‖X‖ < R),
      HasSum (polydiscTaylorTerm f X) (f X) := by
  induction n with
  | zero =>
    intro f U R M hR hU hf hball hbound X hX
    have hX0 : X = 0 := Subsingleton.elim _ _
    subst hX0
    classical
    have hF : Fintype (Fin 0 → ℕ) := Fintype.ofSubsingleton default
    have hs := hasSum_fintype (polydiscTaylorTerm f (0 : ComplexSpace 0))
    have hsum : (∑ α : Fin 0 → ℕ, polydiscTaylorTerm f 0 α) = f 0 := by
      rw [Fintype.sum_unique]
      simp [polydiscTaylorTerm, complexProfileJet, List.finRange_zero, List.flatMap_nil]
    rw [← hsum]
    exact hs
  | succ n ih =>
    intro f U R M hR hU hf hball hbound X hX
    have h0 : (0 : ComplexSpace (n + 1)) ∈ U := by
      apply hball
      simpa [Metric.mem_closedBall, dist_self] using hR.le
    let Y : ComplexSpace n := Fin.init X
    let z : ℂ := X (Fin.last n)
    have hY : ‖Y‖ < R := lt_of_le_of_lt (polydiscTaylor_init_norm_le X) hX
    have hz : ‖z‖ < R := lt_of_le_of_lt (polydiscTaylor_last_norm_le X) hX
    set s : ℝ := (‖z‖ + R) / 2 with hsdef
    have hs : 0 < s := by rw [hsdef]; linarith [norm_nonneg z, hz, hR]
    have hzs : ‖z‖ < s := by rw [hsdef]; linarith [hz]
    have hsR : s < R := by rw [hsdef]; linarith [norm_nonneg z]
    have hline : ∀ w : ℂ, ‖w‖ ≤ s → Fin.snoc Y w ∈ U := by
      intro w hw
      apply hball
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [Fin.snoc_last] using hw.trans hsR.le
      · rw [Fin.snoc_castSucc]
        exact (norm_le_pi_norm Y i).trans (le_of_lt hY)
    have hOuter := polydiscTaylor_line_hasSum hf hs hline hzs
    set R1 : ℝ := (‖Y‖ + R) / 2 with hR1def
    have hR1 : 0 < R1 := by rw [hR1def]; linarith [norm_nonneg Y, hY, hR]
    have hYR1 : ‖Y‖ < R1 := by rw [hR1def]; linarith [hY]
    have hR1R : R1 < R := by rw [hR1def]; linarith [norm_nonneg Y]
    set s1 : ℝ := (R1 + R) / 2 with hs1def
    have hs1 : 0 < s1 := by rw [hs1def]; linarith [hR1, hR]
    have hR1s1 : R1 < s1 := by rw [hs1def]; linarith [hR1R]
    have hs1R : s1 < R := by rw [hs1def]; linarith [hR1R]
    let raw : ℕ → ComplexSpace n → ℂ := fun m V =>
      complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc V 0)
    let coeff : ℕ → ComplexSpace n → ℂ := fun m V => (m.factorial : ℂ)⁻¹ * raw m V
    have hball1 : Metric.closedBall (0 : ComplexSpace n) R1 ⊆ Metric.ball 0 R := by
      intro V hV
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hV) hR1R
    have hcoeffAn (m : ℕ) : AnalyticOnNhd ℂ (coeff m) (Metric.ball (0 : ComplexSpace n) R) := by
      intro V hV
      have hVU : Fin.snoc V (0 : ℂ) ∈ U := by
        apply hball
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa [Fin.snoc_last, norm_zero] using hR.le
        · rw [Fin.snoc_castSucc]
          have hVn : ‖V‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hV
          exact (norm_le_pi_norm V i).trans hVn.le
      exact analyticAt_const.mul (polydiscTaylor_sliceJet_analytic hf m hVU)
    have hcoeffBound (m : ℕ) : ∀ V ∈ Metric.closedBall (0 : ComplexSpace n) R1,
        ‖coeff m V‖ ≤ M * s1⁻¹ ^ m := by
      intro V hV
      let x0 : ComplexSpace (n + 1) := Fin.snoc V 0
      let e : ComplexSpace (n + 1) := Pi.single (Fin.last n) 1
      let g : ℂ → ℂ := fun w => f (x0 + w • e)
      have hVnorm : ‖V‖ ≤ R1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hV
      have hclosed : ∀ w : ℂ, ‖w‖ ≤ s1 → x0 + w • e ∈ Metric.closedBall 0 R := by
        intro w hw
        rw [Metric.mem_closedBall, dist_zero_right]
        have heq : x0 + w • e = Fin.snoc V w := by
          dsimp [x0, e]
          rw [← polydiscTaylor_snoc_add_last]
        rw [heq, pi_norm_le_iff_of_nonneg hR.le]
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa [Fin.snoc_last] using hw.trans hs1R.le
        · rw [Fin.snoc_castSucc]
          exact (norm_le_pi_norm V i).trans (hVnorm.trans hR1R.le)
      have hUline : ∀ w : ℂ, ‖w‖ ≤ s1 → x0 + w • e ∈ U := fun w hw => hball (hclosed w hw)
      have hAff : DifferentiableOn ℂ (fun w : ℂ => x0 + w • e) (Metric.closedBall 0 s1) := by
        simpa [add_comm] using
          ((differentiable_id.smul_const e).add_const x0).differentiableOn
      have hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) s1) :=
        hf.differentiableOn.comp hAff (fun w hw =>
          hUline w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw))
      have hC : ∀ w ∈ Metric.sphere (0 : ℂ) s1, ‖g w‖ ≤ M := by
        intro w hw
        rw [mem_sphere_zero_iff_norm] at hw
        exact hbound _ (hclosed w hw.le)
      have hsub : closure (Metric.ball (0 : ℂ) s1) ⊆ Metric.closedBall (0 : ℂ) s1 :=
        Metric.closure_ball_subset_closedBall
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hs1
        ((hg.mono hsub).diffContOnCl) hC
      have hlineOpen : ∀ w ∈ Metric.ball (0 : ℂ) s1, x0 + w • e ∈ U := by
        intro w hw
        apply hUline
        rw [Metric.mem_ball, dist_zero_right] at hw
        exact hw.le
      have hrep := polydiscTaylor_replicate_line_deriv hf (Fin.last n) x0 hlineOpen m 0
        (Metric.mem_ball_self hs1)
      simp only [zero_smul, add_zero] at hrep
      have hdiv : ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m g 0‖ =
          ‖iteratedDeriv m g 0‖ / (m.factorial : ℝ) := by
        rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv, mul_comm]
      have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      calc
        ‖coeff m V‖ = ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m g 0‖ := by
          dsimp [coeff, raw, x0]
          rw [← hrep]
        _ = ‖iteratedDeriv m g 0‖ / (m.factorial : ℝ) := hdiv
        _ ≤ (m.factorial * M / s1 ^ m) / (m.factorial : ℝ) :=
          div_le_div_of_nonneg_right hcauchy (Nat.cast_nonneg _)
        _ = M * s1⁻¹ ^ m := by
          calc
            ((m.factorial : ℝ) * M / s1 ^ m) / (m.factorial : ℝ)
                = ((m.factorial : ℝ) * M) / (s1 ^ m * (m.factorial : ℝ)) := by
                  rw [div_div]
            _ = ((m.factorial : ℝ) * M) / ((m.factorial : ℝ) * s1 ^ m) := by
                  rw [mul_comm (s1 ^ m)]
            _ = M / s1 ^ m := by rw [mul_div_mul_left _ _ hfac]
            _ = M * (s1 ^ m)⁻¹ := by rw [div_eq_mul_inv]
            _ = M * s1⁻¹ ^ m := by rw [inv_pow]
    have hIH (m : ℕ) : HasSum (polydiscTaylorTerm (coeff m) Y) (coeff m Y) :=
      ih hR1 Metric.isOpen_ball (hcoeffAn m) hball1 (hcoeffBound m) hYR1
    let pairTerm : (Σ _ : ℕ, Fin n → ℕ) → ℂ := fun p =>
      polydiscTaylorTerm (coeff p.1) Y p.2 * z ^ p.1
    have hInner (m : ℕ) : HasSum (fun β : Fin n → ℕ => pairTerm ⟨m, β⟩)
        (coeff m Y * z ^ m) := by
      simpa [pairTerm, smul_eq_mul, mul_comm] using (hIH m).smul_const (z ^ m)
    have hEq (m : ℕ) (β : Fin n → ℕ) :
        pairTerm ⟨m, β⟩ = polydiscTaylorTerm f (Fin.snoc Y z) (Fin.snoc β m) := by
      simpa [pairTerm, coeff, raw] using polydiscTaylorTerm_snoc hf hU h0 Y z β m
    let E := polydiscTaylorIndexEquiv n
    have hPairNorm : Summable (fun p : Σ _ : ℕ, Fin n → ℕ => ‖pairTerm p‖) := by
      have hterm : Summable (fun α : Fin (n + 1) → ℕ =>
          ‖polydiscTaylorTerm f (Fin.snoc Y z) α‖) := by
        have hXsnoc : ‖(Fin.snoc Y z : ComplexSpace (n + 1))‖ < R := by
          rw [pi_norm_lt_iff hR]
          intro j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simpa [Fin.snoc_last] using hz
          · rw [Fin.snoc_castSucc]
            exact (norm_le_pi_norm Y i).trans_lt hY
        exact polydiscTaylorTerm_norm_summable hf hR hball hbound hXsnoc
      have hre : Summable (fun α : Fin (n + 1) → ℕ => ‖pairTerm (E.symm α)‖) := by
        refine hterm.congr fun α => ?_
        have hα : Fin.snoc (Fin.init α) (α (Fin.last n)) = α := Fin.snoc_init_self α
        have hpair := hEq (α (Fin.last n)) (Fin.init α)
        have hEs : E.symm α = ⟨α (Fin.last n), Fin.init α⟩ := by
          simp [E, polydiscTaylorIndexEquiv]
        rw [hEs, hpair, hα]
      exact (E.symm.summable_iff).1 hre
    have hPair : Summable pairTerm := hPairNorm.of_norm
    have hFlat : HasSum pairTerm (f (Fin.snoc Y z)) :=
      HasSum.sigma_of_hasSum hOuter hInner hPair
    have hRe : HasSum (fun α : Fin (n + 1) → ℕ => pairTerm (E.symm α))
        (f (Fin.snoc Y z)) := (E.symm.hasSum_iff).2 hFlat
    have hTaylor : HasSum (polydiscTaylorTerm f (Fin.snoc Y z)) (f (Fin.snoc Y z)) := by
      refine HasSum.congr_fun hRe ?_
      intro α
      have hα : Fin.snoc (Fin.init α) (α (Fin.last n)) = α := Fin.snoc_init_self α
      have hpair := hEq (α (Fin.last n)) (Fin.init α)
      have hEs : E.symm α = ⟨α (Fin.last n), Fin.init α⟩ := by
        simp [E, polydiscTaylorIndexEquiv]
      rw [hEs, hpair, hα]
    have hXeq : (Fin.snoc Y z : ComplexSpace (n + 1)) = X := Fin.snoc_init_self X
    simpa [hXeq, Y, z] using hTaylor

open Hilbert16.AdditivePrimitives
open scoped ContDiff

/-- Directions of a profile word, viewed in the product of small arguments and ordinary inputs. -/
private def sliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem sliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    sliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [sliceDirs]

private theorem sliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (sliceDirs (n := n) (i :: w)) = sliceDirs w := by
  funext r
  change sliceDirs (n := n) (i :: w) r.succ = sliceDirs (n := n) w r
  simp [sliceDirs]

/-- Coordinate derivatives of an analytic function commute. -/
private theorem coordDeriv_comm {p : ℕ} {f : ComplexSpace p → ℂ} {x : ComplexSpace p}
    (hf : AnalyticAt ℂ f x) (i j : Fin p) :
    coordDeriv i (coordDeriv j f) x = coordDeriv j (coordDeriv i f) x := by
  have hC : ContDiffAt ℂ ω f x := hf.contDiffAt
  have hfd : ContDiffAt ℂ 1 (fderiv ℂ f) x := hC.fderiv_right (m := 1) (by exact le_top)
  have hdiff : DifferentiableAt ℂ (fderiv ℂ f) x := hfd.differentiableAt (by norm_num)
  have hleft : fderiv ℂ (fun y => fderiv ℂ f y (Pi.single j (1 : ℂ))) x (Pi.single i 1) =
      fderiv ℂ (fderiv ℂ f) x (Pi.single i 1) (Pi.single j 1) := by
    have hconst : DifferentiableAt ℂ
        (fun _ : ComplexSpace p => (Pi.single j (1 : ℂ) : ComplexSpace p)) x :=
      differentiableAt_const (𝕜 := ℂ) (E := ComplexSpace p) (x := x)
        (c := (Pi.single j (1 : ℂ) : ComplexSpace p))
    have h := fderiv_clm_apply hdiff hconst
    simpa using congrArg (fun L : ComplexSpace p →L[ℂ] ℂ => L (Pi.single i (1 : ℂ))) h
  have hright : fderiv ℂ (fun y => fderiv ℂ f y (Pi.single i (1 : ℂ))) x (Pi.single j 1) =
      fderiv ℂ (fderiv ℂ f) x (Pi.single j 1) (Pi.single i 1) := by
    have hconst : DifferentiableAt ℂ
        (fun _ : ComplexSpace p => (Pi.single i (1 : ℂ) : ComplexSpace p)) x :=
      differentiableAt_const (𝕜 := ℂ) (E := ComplexSpace p) (x := x)
        (c := (Pi.single i (1 : ℂ) : ComplexSpace p))
    have h := fderiv_clm_apply hdiff hconst
    simpa using congrArg (fun L : ComplexSpace p →L[ℂ] ℂ => L (Pi.single j (1 : ℂ))) h
  unfold coordDeriv
  rw [hleft, hright]
  exact hC.isSymmSndFDerivAt_of_omega.eq (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ))

/-- A profile jet depends on the derivative word only through its multiset of indices. -/
private theorem complexProfileJet_of_perm {p : ℕ} {U : Set (ComplexSpace p)} (hU : IsOpen U)
    {f : ComplexSpace p → ℂ} (hf : AnalyticOnNhd ℂ f U) {w1 w2 : List (Fin p)}
    (hperm : List.Perm w1 w2) : EqOn (complexProfileJet w1 f) (complexProfileJet w2 f) U := by
  induction hperm with
  | nil =>
    intro _ _; rfl
  | cons a _h ih =>
    intro z hz
    rw [complexProfileJet_cons, complexProfileJet_cons, coordDeriv, coordDeriv]
    refine congrArg (fun L : ComplexSpace p →L[ℂ] ℂ => L (Pi.single a (1 : ℂ)))
      (Filter.EventuallyEq.fderiv_eq ?_)
    filter_upwards [hU.mem_nhds hz] with w hw
    exact ih (x := w) hw
  | swap x y l =>
    intro z hz
    simp only [complexProfileJet_cons]
    exact coordDeriv_comm (analyticOnNhd_jet hf l z hz) y x
  | trans _h12 _h23 ih12 ih23 =>
    intro z hz
    exact (ih12 (x := z) hz).trans (ih23 (x := z) hz)

/-- The sum of a function over `finRange` is the corresponding finite sum. -/
private theorem list_sum_finRange {p : ℕ} (f : Fin p → ℕ) :
    ((List.finRange p).map f).sum = ∑ i, f i := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (fun n => f 0 + n) (ih (fun i => f i.succ))

/-- Each index occurs in `multiIndexList β` with multiplicity `β`. -/
private theorem multiIndexList_count {p : ℕ} (β : Fin p → ℕ) (t : Fin p) :
    (multiIndexList β).count t = β t := by
  unfold multiIndexList
  rw [List.count_flatMap]
  simp only [Function.comp_def]
  rw [list_sum_finRange]
  rw [Finset.sum_eq_single t (fun s _ hs => ?_) (fun ht => absurd (Finset.mem_univ t) ht)]
  · simp [List.count_replicate_self]
  · rw [List.count_replicate]; simp [beq_iff_eq, hs]

/-- Concatenating the words of two multi-indices permutes the word of their sum. -/
private theorem multiIndexList_append_perm {p : ℕ} (β γ : Fin p → ℕ) :
    List.Perm (multiIndexList γ ++ multiIndexList β) (multiIndexList (β + γ)) := by
  rw [List.perm_iff_count]
  intro t
  rw [List.count_append, multiIndexList_count, multiIndexList_count, multiIndexList_count,
    Pi.add_apply]
  simp [Nat.add_comm]

/-- Factorials multiply when the multi-indices have disjoint supports. -/
private theorem prod_factorial_add_of_disjoint {p : ℕ} {β γ : Fin p → ℕ}
    (h : ∀ t, β t = 0 ∨ γ t = 0) :
    (∏ t, (((β + γ) t).factorial : ℂ)) =
      (∏ t, ((β t).factorial : ℂ)) * ∏ t, ((γ t).factorial : ℂ) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rcases h t with ht | ht
  · simp [Pi.add_apply, ht, Nat.factorial_zero]
  · simp [Pi.add_apply, ht, Nat.factorial_zero]

/-- Outer jets concatenate. -/
private theorem complexProfileJet_append {p : ℕ} (w2 w1 : List (Fin p))
    (f : ComplexSpace p → ℂ) :
    complexProfileJet w2 (complexProfileJet w1 f) = complexProfileJet (w2 ++ w1) f := by
  induction w2 with
  | nil => rfl
  | cons i w2 ih =>
    funext x
    simp only [List.cons_append, complexProfileJet_cons, coordDeriv]
    rw [ih]

/-- Profile jets commute with translation. -/
private theorem complexProfileJet_translate {p : ℕ} (word : List (Fin p))
    (f : ComplexSpace p → ℂ) (a : ComplexSpace p) :
    complexProfileJet word (fun z => f (a + z)) = fun x => complexProfileJet word f (a + x) := by
  induction word with
  | nil => rfl
  | cons i rest ih =>
    funext x
    rw [complexProfileJet_cons, complexProfileJet_cons, coordDeriv, coordDeriv]
    apply congrArg (fun L : ComplexSpace p →L[ℂ] ℂ => L (Pi.single i (1 : ℂ)))
    have h := congrArg (fun g : ComplexSpace p → ℂ => fderiv ℂ g x) ih
    rw [h, fderiv_comp_add_left]

/-- A profile jet in the small arguments is the iterated derivative in those directions. -/
private theorem profileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (sliceDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[𝓝 X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (sliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    rw [complexProfileJet_cons, coordDeriv, hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (sliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (sliceDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := sliceDirs (n := n) (i :: rest))
    rw [sliceDirs_cons_zero, sliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

/-- The small-argument Taylor coefficient is the profile jet of the frozen ordinary slice. -/
private theorem smallTaylorCoeff_eq_slice_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := profileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β) (hyeta.symm ▸ hy)
  unfold sliceDirs at h
  rw [← h]

/-- Shifting the small arguments and differentiating in disjoint directions adds the multi-indices. -/
private theorem smallTaylorCoeff_shift_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) {β γ : Fin p → ℕ}
    (hdisj : ∀ t, β t = 0 ∨ γ t = 0) :
    complexProfileJet (multiIndexList γ)
        (fun X => smallTaylorCoeff v (y.1 + X, y.2) β) 0 /
      ∏ t, ((γ t).factorial : ℂ) =
      smallTaylorCoeff v y (β + γ) := by
  let g : ComplexSpace p → ℂ := fun X => v (X, y.2)
  let U : Set (ComplexSpace p) := {X | (X, y.2) ∈ room}
  have hU : IsOpen U := hroom.preimage (Continuous.prodMk continuous_id continuous_const)
  have hyU : y.1 ∈ U := hy
  have hg : AnalyticOnNhd ℂ g U := by
    intro X hX
    exact (hv (X, y.2) hX).comp₂ analyticAt_id analyticAt_const
  let V : Set (ComplexSpace p) := {X | y.1 + X ∈ U}
  have hcont : Continuous (fun X : ComplexSpace p => y.1 + X) :=
    continuous_const.add continuous_id
  have hV : IsOpen V := hU.preimage hcont
  have h0V : (0 : ComplexSpace p) ∈ V := by
    simpa [V] using hyU
  let cβ : ℂ := (∏ t, ((β t).factorial : ℂ))⁻¹
  let inner : ComplexSpace p → ℂ := fun X => complexProfileJet (multiIndexList β) g (y.1 + X)
  let ψ : ComplexSpace p → ℂ := fun X => cβ * inner X
  have hφψ : ∀ X ∈ V, smallTaylorCoeff v (y.1 + X, y.2) β = ψ X := by
    intro X hX
    have hpt : (y.1 + X, y.2) ∈ room := by
      simpa [V, U] using hX
    rw [smallTaylorCoeff_eq_slice_jet hroom hv hpt β]
    simp [ψ, inner, g, cβ, div_eq_mul_inv, mul_comm]
  have hjetφ := complexProfileJet_congr hV hφψ (multiIndexList γ) 0 h0V
  have hinner : AnalyticOnNhd ℂ inner V := by
    intro X hX
    have hjet := analyticOnNhd_jet hg (multiIndexList β) (y.1 + X) hX
    exact hjet.comp ((analyticAt_const).add analyticAt_id)
  have hmul := complexProfileJet_const_mul hV hinner cβ (multiIndexList γ) 0 h0V
  have htrans := congrFun (complexProfileJet_translate (multiIndexList γ)
    (complexProfileJet (multiIndexList β) g) y.1) 0
  have happ := congrFun (complexProfileJet_append (multiIndexList γ) (multiIndexList β) g) y.1
  have hperm := complexProfileJet_of_perm hU hg (multiIndexList_append_perm β γ) hyU
  have hslice := smallTaylorCoeff_eq_slice_jet hroom hv hy (β + γ)
  have hfact := prod_factorial_add_of_disjoint hdisj
  have hγ : (∏ t, ((γ t).factorial : ℂ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro t _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hβne : (∏ t, ((β t).factorial : ℂ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro t _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod : (∏ t, (((β + γ) t).factorial : ℂ)) ≠ 0 := by
    rw [hfact]
    exact mul_ne_zero hβne hγ
  have htrans0 : complexProfileJet (multiIndexList γ) inner 0 =
      complexProfileJet (multiIndexList γ) (complexProfileJet (multiIndexList β) g) y.1 := by
    rw [htrans, add_zero]
  have hjetβγ : complexProfileJet (multiIndexList (β + γ)) g y.1 =
      smallTaylorCoeff v y (β + γ) * ∏ t, (((β + γ) t).factorial : ℂ) :=
    (div_eq_iff hprod).mp hslice.symm
  have hmain : complexProfileJet (multiIndexList γ)
      (fun X => smallTaylorCoeff v (y.1 + X, y.2) β) 0 =
      smallTaylorCoeff v y (β + γ) * ∏ t, ((γ t).factorial : ℂ) := by
    rw [hjetφ, hmul, htrans0, happ, hperm, hjetβγ, hfact]
    simp only [cβ]
    calc (∏ t, ((β t).factorial : ℂ))⁻¹ *
          (smallTaylorCoeff v y (β + γ) *
            ((∏ t, ((β t).factorial : ℂ)) * ∏ t, ((γ t).factorial : ℂ)))
        = (∏ t, ((β t).factorial : ℂ))⁻¹ *
            ((smallTaylorCoeff v y (β + γ) * ∏ t, ((β t).factorial : ℂ)) *
              ∏ t, ((γ t).factorial : ℂ)) := by
          rw [mul_assoc (smallTaylorCoeff v y (β + γ))]
      _ = (∏ t, ((β t).factorial : ℂ))⁻¹ *
            ((∏ t, ((β t).factorial : ℂ)) * smallTaylorCoeff v y (β + γ) *
              ∏ t, ((γ t).factorial : ℂ)) := by
          rw [mul_comm (smallTaylorCoeff v y (β + γ)) (∏ t, ((β t).factorial : ℂ))]
      _ = smallTaylorCoeff v y (β + γ) * ∏ t, ((γ t).factorial : ℂ) := by
          rw [mul_assoc (∏ t, ((β t).factorial : ℂ)), inv_mul_cancel_left₀ hβne]
  rw [hmain, mul_div_cancel_right₀ _ hγ]

/-- Cauchy bound for one small-argument coefficient on the closed polydisc of radius `ρ`. -/
private theorem smallTaylorCoeff_norm_le {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin p → ℂ) × ComplexSpace n} {ρ M : ℝ} (hρ : 0 < ρ)
    (hpoly : ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = y0.2 →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M)
    (β : Fin p → ℕ) :
    ‖smallTaylorCoeff v y0 β‖ ≤ M * ρ⁻¹ ^ (∑ t, β t) := by
  have hy0 : y0 ∈ room ∧ ‖v y0‖ ≤ M := by
    apply hpoly y0 rfl
    intro t
    simpa using hρ.le
  let g : ComplexSpace p → ℂ := fun X => v (X, y0.2)
  let U : Set (ComplexSpace p) := {X | (X, y0.2) ∈ room}
  have hUopen : IsOpen U := hroom.preimage (Continuous.prodMk continuous_id continuous_const)
  have hg : AnalyticOnNhd ℂ g U := by
    intro X hX
    exact (hv (X, y0.2) hX).comp₂ analyticAt_id analyticAt_const
  have hUp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y0.1 i‖ ≤ ρ) → Y ∈ U := by
    intro Y hY
    exact (hpoly (Y, y0.2) rfl hY).1
  have hMp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y0.1 i‖ ≤ ρ) → ‖g Y‖ ≤ M := by
    intro Y hY
    exact (hpoly (Y, y0.2) rfl hY).2
  have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
    (c := y0.1) (r := fun _ : Fin p => ρ) hg (fun _ => hρ) hUp hMp β
  have hpow : (∏ i, ρ ^ β i)⁻¹ = ρ⁻¹ ^ ∑ i, β i := by
    rw [Finset.prod_pow_eq_pow_sum, inv_pow]
  rw [smallTaylorCoeff_eq_slice_jet hroom hv hy0.1 β]
  simpa [g, hpow, multiIndexList] using hjet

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

open Classical

/-- At band `j` the evaluation point is the band-`j + 1` point plus the current arguments. -/
private theorem FlagPresentation.pointAt_succ_displace (P : FlagPresentation E) (j : ℕ)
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
    · have hC : ¬ P.Current j t := fun h => P.not_early_of_current j t h hE
      have hE1 : P.Early (j + 1) t := (P.early_succ_iff j t).mpr (Or.inl hE)
      simp [hE, hC, hE1, Pi.add_apply]
    · by_cases hC : P.Current j t
      · have hE1 : P.Early (j + 1) t := (P.early_succ_iff j t).mpr (Or.inr hC)
        simp [hE, hC, hE1, Pi.add_apply]
      · have hE1 : ¬ P.Early (j + 1) t := by
          rw [P.early_succ_iff j t]
          exact not_or.mpr ⟨hE, hC⟩
        simp [hE, hC, hE1, Pi.add_apply]
  · rfl

/-- An argument of first index `j` has positive node-`j` exponent. -/
private theorem FlagPresentation.current_exponent_pos (P : FlagPresentation E) {j : ℕ}
    (hj : j < m) {t : Fin P.count} (ht : P.Current j t) :
    0 < P.exponent t ⟨j, hj⟩ := by
  have hidx : flagFirstIndex (P.exponent t) = j := ht
  have hf : flagFirstIndex (P.exponent t) < m := by
    rw [hidx]
    exact hj
  have hpos := flagFirstIndex_pos (P.exponent_positive t) (hf := hf)
  have hfin : (⟨flagFirstIndex (P.exponent t), hf⟩ : Fin m) = ⟨j, hj⟩ := by
    apply Fin.ext
    simp [hidx]
  rw [← hfin]
  exact hpos

/-- On the current arguments the node exponent of a standard basis multi-index is one coordinate. -/
private theorem FlagPresentation.nodeExponent_single (P : FlagPresentation E) (j : ℕ) (hj : j < m)
    (t : Fin P.count) :
    P.nodeExponent j hj (Pi.single t 1) = P.exponent t ⟨j, hj⟩ := by
  classical
  unfold FlagPresentation.nodeExponent
  rw [Finset.sum_eq_single t]
  · simp [Pi.single]
  · intro s _ hs
    simp [Pi.single_eq_of_ne hs]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

/-- Replacing the room and the value does not change shifted monomials. -/
private theorem FlagPresentation.withRoomValue_shifted (P : FlagPresentation E)
    (room : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hroom : IsOpen room)
    (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hv : AnalyticOnNhd ℂ v room) :
    (P.withRoomValue room hroom v hv).shifted = P.shifted := rfl

/-- Replacing the room and the value does not change evaluation points. -/
private theorem FlagPresentation.withRoomValue_pointAt (P : FlagPresentation E)
    (room : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hroom : IsOpen room)
    (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hv : AnalyticOnNhd ℂ v room) :
    (P.withRoomValue room hroom v hv).pointAt = P.pointAt := rfl

/-- Replacing the room and the value does not change matching. -/
private theorem FlagPresentation.withRoomValue_matches (P : FlagPresentation E)
    (room : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hroom : IsOpen room)
    (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hv : AnalyticOnNhd ℂ v room)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (β : Fin P.count → ℕ) :
    (P.withRoomValue room hroom v hv).Matches j hj α β ↔ P.Matches j hj α β := by
  rfl

/-- Replacing the room and the value does not change the analytic value. -/
private theorem FlagPresentation.withRoomValue_value (P : FlagPresentation E)
    (room : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hroom : IsOpen room)
    (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hv : AnalyticOnNhd ℂ v room) :
    (P.withRoomValue room hroom v hv).value = v := rfl

/-- Powers of one shifted base multiply by adding the multi-indices. -/
private theorem prod_shifted_pow_mul (P : FlagPresentation E) (j : ℕ)
    (x : ComplexSpace (n + k)) (β γ : Fin P.count → ℕ) :
    (∏ t, P.shifted j t x ^ β t) * (∏ t, P.shifted j t x ^ γ t) =
      ∏ t, P.shifted j t x ^ (β + γ) t := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Pi.add_apply, pow_add]

/-- On a current-supported multi-index the displacement monomial is the band-`j` shift. -/
private theorem FlagPresentation.prod_displace_eq_shifted (P : FlagPresentation E) (j : ℕ)
    (x : ComplexSpace (n + k)) (γ : Fin P.count → ℕ)
    (hγ : ∀ t, ¬ P.Current j t → γ t = 0) :
    (∏ t, (fun s => if P.Current j s then P.argument s x else 0) t ^ γ t) =
      ∏ t, P.shifted j t x ^ γ t := by
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases ht : P.Current j t
  · have ht' : (fun s => if P.Current j s then P.argument s x else 0) t = P.argument t x := by
      simp [ht]
    rw [ht', P.argument_eq_shifted' j t (P.not_early_of_current j t ht) x]
  · have ht' : (fun s => if P.Current j s then P.argument s x else 0) t = 0 := by
      simp [ht]
    rw [ht', hγ t ht, pow_zero, pow_zero]

/-- A matching multi-index is supported away from the current arguments. -/
private theorem FlagPresentation.matches_disjoint_current (P : FlagPresentation E) (j : ℕ)
    (hj : j ≤ m) (α : Space j) {β γ : Fin P.count → ℕ}
    (hβ : P.Matches j hj α β) (hγ : ∀ t, ¬ P.Current j t → γ t = 0) :
    ∀ t, β t = 0 ∨ γ t = 0 := by
  intro t
  by_cases ht : P.Current j t
  · exact Or.inl (hβ.1 t (P.not_early_of_current j t ht))
  · exact Or.inr (hγ t ht)

/-- A Taylor monomial of the shifted coefficient is the coefficient of the summed multi-index. -/
private theorem polydiscTaylorTerm_of_smallShift {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) {β γ : Fin p → ℕ}
    (hdisj : ∀ t, β t = 0 ∨ γ t = 0) (u : ComplexSpace p) :
    polydiscTaylorTerm (fun X => smallTaylorCoeff v (y.1 + X, y.2) β) u γ =
      smallTaylorCoeff v y (β + γ) * ∏ t, u t ^ γ t := by
  rw [polydiscTaylorTerm]
  have hword :
      (List.finRange p).flatMap (fun i => List.replicate (γ i) i) = multiIndexList γ := rfl
  rw [hword, smallTaylorCoeff_shift_jet hroom hv hy hdisj]

/-- The coefficient, as a function of the displacement, is analytic on the room slice. -/
private theorem smallTaylorCoeff_displace_analytic {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ) :
    AnalyticOnNhd ℂ (fun X : ComplexSpace p => smallTaylorCoeff v (y.1 + X, y.2) β)
      {X | (y.1 + X, y.2) ∈ room} := by
  let g : ComplexSpace p → ℂ := fun X => v (X, y.2)
  let U : Set (ComplexSpace p) := {X | (X, y.2) ∈ room}
  have hU : IsOpen U := hroom.preimage (Continuous.prodMk continuous_id continuous_const)
  have hg : AnalyticOnNhd ℂ g U := by
    intro X hX
    exact (hv (X, y.2) hX).comp₂ analyticAt_id analyticAt_const
  let V : Set (ComplexSpace p) := {X | y.1 + X ∈ U}
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hVeq : V = {X | (y.1 + X, y.2) ∈ room} := by
    ext X
    simp [V, U]
  let cβ : ℂ := (∏ t, ((β t).factorial : ℂ))⁻¹
  let inner : ComplexSpace p → ℂ := fun X =>
    complexProfileJet (multiIndexList β) g (y.1 + X)
  have hinner : AnalyticOnNhd ℂ inner V := by
    intro X hX
    exact (analyticOnNhd_jet hg (multiIndexList β) (y.1 + X) hX).comp
      (analyticAt_const.add analyticAt_id)
  have hψ : AnalyticOnNhd ℂ (fun X => cβ * inner X) V := by
    intro X hX
    exact analyticAt_const.mul (hinner X hX)
  have hagree : V.EqOn (fun X => cβ * inner X)
      (fun X => smallTaylorCoeff v (y.1 + X, y.2) β) := by
    intro X hX
    have hpt : (y.1 + X, y.2) ∈ room := by
      simpa [V, U] using hX
    change cβ * inner X = smallTaylorCoeff v (y.1 + X, y.2) β
    rw [smallTaylorCoeff_eq_slice_jet hroom hv hpt β]
    simp [inner, g, cβ, div_eq_mul_inv, mul_comm]
  have hopen : IsOpen {X | (y.1 + X, y.2) ∈ room} := by
    rw [← hVeq]
    exact hV
  rw [hVeq] at hψ hagree
  exact hψ.congr hopen hagree

/-- A monomial is bounded by the coordinatewise bound on its base. -/
private theorem norm_prod_pow_le {p : ℕ} {z : Fin p → ℂ} {B : ℝ}
    (hz : ∀ t, ‖z t‖ ≤ B) (γ : Fin p → ℕ) :
    ‖∏ t, z t ^ γ t‖ ≤ B ^ ∑ t, γ t := by
  rw [norm_prod]
  have hpow : ∀ t, ‖z t ^ γ t‖ ≤ B ^ γ t := by
    intro t
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz t) _
  refine le_trans (Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) fun t _ => hpow t) ?_
  rw [Finset.prod_pow_eq_pow_sum]

/-- Adding one at a single coordinate increases the total degree by one. -/
private theorem sum_add_single {p : ℕ} (t : Fin p) (η : Fin p → ℕ) :
    (∑ i, (η i + if i = t then 1 else 0)) = (∑ i, η i) + 1 := by
  have hsingle : (∑ i, if i = t then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs
      simp [hs]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  calc
    ∑ i, (η i + if i = t then 1 else 0)
        = (∑ i, η i) + ∑ i, (if i = t then (1 : ℕ) else 0) := Finset.sum_add_distrib
    _ = (∑ i, η i) + 1 := by rw [hsingle]

/-- The standard basis vector is one at its index and zero elsewhere. -/
private theorem single_one_apply {p : ℕ} (t i : Fin p) :
    (Pi.single t (1 : ℕ) : Fin p → ℕ) i = if i = t then 1 else 0 := by
  by_cases h : i = t
  · simp [h, Pi.single_eq_same]
  · simp [h, Pi.single_eq_of_ne h]

/-- Shifting a multi-index by one basis vector. -/
private def addBasisEquiv {p : ℕ} (t : Fin p) :
    (Fin p → ℕ) ≃ {γ : Fin p → ℕ // 0 < γ t} where
  toFun η := ⟨fun i => η i + if i = t then 1 else 0, by
    simp⟩
  invFun γ := fun i => if i = t then γ.1 i - 1 else γ.1 i
  left_inv η := by
    funext i
    by_cases h : i = t
    · subst h
      simp [Nat.add_sub_cancel]
    · simp [h]
  right_inv γ := by
    apply Subtype.ext
    funext i
    by_cases h : i = t
    · subst h
      have hle : 1 ≤ γ.1 i := Nat.succ_le_of_lt γ.2
      simp [Nat.sub_add_cancel hle]
    · simp [h]

/-- The basis shift increases total degree by one. -/
private theorem addBasisEquiv_degree {p : ℕ} (t : Fin p) (η : Fin p → ℕ) :
    (∑ i, (addBasisEquiv t η).1 i) = (∑ i, η i) + 1 := by
  change (∑ i, (η i + if i = t then 1 else 0)) = (∑ i, η i) + 1
  exact sum_add_single t η

/-- The displaced coefficient is the sum of its Taylor monomials inside the polydisc. -/
private theorem smallTaylorCoeff_displace_hasSum {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin p → ℂ) × ComplexSpace n} {ρ M : ℝ} (hρ : 0 < ρ)
    (hpoly : ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = y0.2 →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M)
    (β : Fin p → ℕ) {u : ComplexSpace p} (hu : ∀ t, ‖u t‖ ≤ ρ / 4) :
    HasSum (polydiscTaylorTerm (fun X => smallTaylorCoeff v (y0.1 + X, y0.2) β) u)
      (smallTaylorCoeff v (y0.1 + u, y0.2) β) := by
  let f : ComplexSpace p → ℂ := fun X => smallTaylorCoeff v (y0.1 + X, y0.2) β
  let U : Set (ComplexSpace p) := {X | (y0.1 + X, y0.2) ∈ room}
  have hU : IsOpen U :=
    hroom.preimage (Continuous.prodMk (continuous_const.add continuous_id) continuous_const)
  have hf : AnalyticOnNhd ℂ f U := smallTaylorCoeff_displace_analytic hroom hv y0 β
  set R : ℝ := ρ / 2 with hRdef
  have hR : 0 < R := by
    rw [hRdef]
    linarith
  have hhalf : ρ / 4 < R := by
    rw [hRdef]
    linarith
  have hball : Metric.closedBall (0 : ComplexSpace p) R ⊆ U := by
    intro X hX
    rw [Metric.mem_closedBall, dist_zero_right] at hX
    have hle : ∀ t, ‖(y0.1 + X) t - y0.1 t‖ ≤ ρ := by
      intro t
      have hXt : ‖X t‖ ≤ R := (norm_le_pi_norm X t).trans hX
      rw [Pi.add_apply, add_sub_cancel_left]
      exact hXt.trans (by rw [hRdef]; linarith)
    exact (hpoly (y0.1 + X, y0.2) rfl hle).1
  have hbound : ∀ X ∈ Metric.closedBall (0 : ComplexSpace p) R,
      ‖f X‖ ≤ M * R⁻¹ ^ ∑ t, β t := by
    intro X hX
    rw [Metric.mem_closedBall, dist_zero_right] at hX
    have hpolyR : ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = (y0.1 + X, y0.2).2 →
        (∀ t, ‖y.1 t - (y0.1 + X) t‖ ≤ R) → y ∈ room ∧ ‖v y‖ ≤ M := by
      intro y hy2 hdist
      have hy2' : y.2 = y0.2 := by simpa using hy2
      have hdist' : ∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ := by
        intro t
        have hXt : ‖X t‖ ≤ R := (norm_le_pi_norm X t).trans hX
        have hsplit : y.1 t - y0.1 t = (y.1 t - (y0.1 + X) t) + X t := by
          simp [Pi.add_apply]
          ring
        rw [hsplit]
        exact (norm_add_le _ _).trans (by
          have h1 : ‖y.1 t - (y0.1 + X) t‖ ≤ R := hdist t
          have h2 : ‖X t‖ ≤ R := hXt
          linarith [hRdef])
      exact hpoly y hy2' hdist'
    have hcoef := smallTaylorCoeff_norm_le hroom hv hR hpolyR β
    simpa [f, Pi.add_apply] using hcoef
  have huR : ‖u‖ < R := by
    have hu_norm : ‖u‖ ≤ ρ / 4 := by
      rw [pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ ρ / 4)]
      exact hu
    exact lt_of_le_of_lt hu_norm hhalf
  exact polydiscTaylorTerm_hasSum_full p hR hU hf hball hbound huR

/-- A current-supported multi-index has nonnegative node-`j` exponent. -/
private theorem FlagPresentation.nodeExponent_current_nonneg (P : FlagPresentation E) {j : ℕ}
    (hj : j < m) {γ : Fin P.count → ℕ} (hγ : ∀ t, ¬ P.Current j t → γ t = 0) :
    0 ≤ P.nodeExponent j hj γ := by
  unfold FlagPresentation.nodeExponent
  refine Finset.sum_nonneg fun t _ => ?_
  by_cases ht : P.Current j t
  · exact mul_nonneg (Nat.cast_nonneg _) (P.current_exponent_pos hj ht).le
  · rw [hγ t ht, Nat.cast_zero, zero_mul]

/-- A monomial with a zero coordinate at a positive power vanishes. -/
private theorem prod_pow_eq_zero_of_coord {p : ℕ} {z : Fin p → ℂ} {γ : Fin p → ℕ}
    {t : Fin p} (hz : z t = 0) (hγ : γ t ≠ 0) :
    (∏ i, z i ^ γ i) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
  rw [hz, zero_pow hγ]

/-- A Taylor monomial vanishes when its displacement monomial does. -/
private theorem polydiscTaylorTerm_of_prod_zero {p : ℕ} (f : ComplexSpace p → ℂ)
    (u : ComplexSpace p) (γ : Fin p → ℕ) {t : Fin p} (hu : u t = 0) (hγ : γ t ≠ 0) :
    polydiscTaylorTerm f u γ = 0 := by
  unfold polydiscTaylorTerm
  rw [prod_pow_eq_zero_of_coord hu hγ, mul_zero]

/-- On a current-supported shift, the displaced monomial is the next-band extraction term. -/
private theorem transition_monomial_eq (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (x : ComplexSpace (n + k))
    {room : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin P.count → ℂ) × ComplexSpace n} (hy0 : y0 ∈ room)
    {β γ : Fin P.count → ℕ} (hdisj : ∀ t, β t = 0 ∨ γ t = 0)
    (hγ : ∀ t, ¬ P.Current j t → γ t = 0) :
    polydiscTaylorTerm (fun X => smallTaylorCoeff v (y0.1 + X, y0.2) β)
        (fun s => if P.Current j s then P.argument s x else 0) γ *
      ∏ t, P.shifted j t x ^ β t =
      smallTaylorCoeff v y0 (β + γ) *
        Complex.exp (-((P.nodeExponent j hj (β + γ) : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
        ∏ t, P.shifted (j + 1) t x ^ (β + γ) t := by
  rw [polydiscTaylorTerm_of_smallShift hroom hv hy0 hdisj
      (fun s => if P.Current j s then P.argument s x else 0)]
  rw [P.prod_displace_eq_shifted j x γ hγ]
  calc smallTaylorCoeff v y0 (β + γ) * (∏ t, P.shifted j t x ^ γ t) *
        ∏ t, P.shifted j t x ^ β t
      = smallTaylorCoeff v y0 (β + γ) *
          ((∏ t, P.shifted j t x ^ γ t) * ∏ t, P.shifted j t x ^ β t) := by
        rw [mul_assoc]
    _ = smallTaylorCoeff v y0 (β + γ) * ∏ t, P.shifted j t x ^ (β + γ) t := by
        rw [mul_comm (∏ t, P.shifted j t x ^ γ t) (∏ t, P.shifted j t x ^ β t),
          prod_shifted_pow_mul P j x β γ]
    _ = smallTaylorCoeff v y0 (β + γ) *
          (Complex.exp (-((P.nodeExponent j hj (β + γ) : ℝ) : ℂ) *
            flagScales E x ⟨j, hj⟩) *
            ∏ t, P.shifted (j + 1) t x ^ (β + γ) t) := by
        rw [P.prod_shifted_eq hj (β + γ) x]
    _ = smallTaylorCoeff v y0 (β + γ) *
          Complex.exp (-((P.nodeExponent j hj (β + γ) : ℝ) : ℂ) *
            flagScales E x ⟨j, hj⟩) *
          ∏ t, P.shifted (j + 1) t x ^ (β + γ) t := by
        rw [mul_assoc]

/-- Current-supported multi-indices for which `β + γ` stays below the cutoff. -/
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
  · have hν : 0 < P.exponent t ⟨j, hj⟩ := P.current_exponent_pos hj ht
    have hnonneg : ∀ s, 0 ≤ (γ s : ℝ) * P.exponent s ⟨j, hj⟩ := by
      intro s
      by_cases hs : P.Current j s
      · exact mul_nonneg (Nat.cast_nonneg _) (P.current_exponent_pos hj hs).le
      · rw [hγ s hs, Nat.cast_zero, zero_mul]
    have hsingle : (γ t : ℝ) * P.exponent t ⟨j, hj⟩ ≤ P.nodeExponent j hj γ := by
      unfold FlagPresentation.nodeExponent
      exact Finset.single_le_sum (fun s _ => hnonneg s) (Finset.mem_univ t)
    have hγnode : P.nodeExponent j hj γ < cut - P.nodeExponent j hj β := by
      have hadd := P.nodeExponent_add j hj β γ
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

/-- The zero multi-index is dropped at degree zero when its node meets the cutoff. -/
private theorem dropped_zero_mem (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (α : Space j) {cut : ℝ} {β : Fin P.count → ℕ}
    (hβ : P.Matches j hj.le α β) (hcut : cut ≤ P.nodeExponent j hj β) :
    (β, (0 : Fin P.count → ℕ)) ∈ P.droppedPairs j hj α cut 0 := by
  classical
  unfold FlagPresentation.droppedPairs
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact (Set.Finite.mem_toFinset (P.matches_finite j hj.le α)).mpr hβ
  · refine Fintype.mem_piFinset.mpr fun t => ?_
    simp [Finset.mem_range]
  · refine ⟨?_, ?_, Or.inr ?_⟩
    · intro t ht
      simp at ht
    · simp
    · simpa [add_zero] using hcut

/-- A current basis vector is a degree-one dropped pair. -/
private theorem dropped_single_mem (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (α : Space j) (cut : ℝ) {β : Fin P.count → ℕ} (hβ : P.Matches j hj.le α β)
    {t : Fin P.count} (ht : P.Current j t) :
    (β, fun s => if s = t then 1 else 0) ∈ P.droppedPairs j hj α cut 0 := by
  classical
  unfold FlagPresentation.droppedPairs
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact (Set.Finite.mem_toFinset (P.matches_finite j hj.le α)).mpr hβ
  · refine Fintype.mem_piFinset.mpr fun s => ?_
    by_cases hs : s = t
    · simp [hs, Finset.mem_range]
    · simp [hs, Finset.mem_range]
  · dsimp
    refine ⟨?_, ?_, Or.inl ?_⟩
    · intro s hs
      by_cases hst : s = t
      · subst hst
        exact ht
      · exact absurd (by simp [hst]) hs
    · have hsum : (∑ i, if i = t then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single t]
        · simp
        · intro s _ hs
          simp [hs]
        · intro htu
          exact absurd (Finset.mem_univ t) htu
      simpa using hsum
    · have hsum : (∑ i, if i = t then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single t]
        · simp
        · intro s _ hs
          simp [hs]
        · intro htu
          exact absurd (Finset.mem_univ t) htu
      simpa using hsum

/-- The standard basis vector is the indicator of its index. -/
private theorem single_eq_indicator {p : ℕ} (t : Fin p) :
    (Pi.single t (1 : ℕ) : Fin p → ℕ) = fun s => if s = t then 1 else 0 := by
  funext s
  exact single_one_apply t s

/-- A current basis vector, written with `Pi.single`, is a degree-one dropped pair. -/
private theorem dropped_basis_mem (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (α : Space j) (cut : ℝ) {β : Fin P.count → ℕ} (hβ : P.Matches j hj.le α β)
    {t : Fin P.count} (ht : P.Current j t) :
    (β, Pi.single t (1 : ℕ)) ∈ P.droppedPairs j hj α cut 0 := by
  rw [single_eq_indicator]
  exact dropped_single_mem P hj α cut hβ ht

/-- Early and current parts recover a matching index and a current-supported index. -/
private theorem early_current_split (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m)
    (α : Space j) {β γ : Fin P.count → ℕ} (hβ : P.Matches j hj α β)
    (hγ : ∀ t, ¬ P.Current j t → γ t = 0) :
    (fun t => if P.Early j t then (β + γ) t else 0) = β ∧
      (fun t => if P.Current j t then (β + γ) t else 0) = γ := by
  refine ⟨?_, ?_⟩
  · funext t
    by_cases he : P.Early j t
    · have hnot : ¬ P.Current j t := fun hc => P.not_early_of_current j t hc he
      simp [he, hnot, Pi.add_apply, hγ t hnot]
    · have hb : β t = 0 := hβ.1 t he
      simp [he, hb, Pi.add_apply]
  · funext t
    by_cases hc : P.Current j t
    · have hnot : ¬ P.Early j t := P.not_early_of_current j t hc
      have hb : β t = 0 := hβ.1 t hnot
      simp [hc, hb, Pi.add_apply]
    · simp [hc, hγ t hc]

/-- The band-`j + 1` matching decomposition is the early part plus the current part. -/
private theorem FlagPresentation.matches_succ_explicit (P : FlagPresentation E) {j : ℕ}
    (hj : j < m) (α : Space j) (a : ℝ) (β' : Fin P.count → ℕ)
    (h : P.Matches (j + 1) hj (Fin.snoc α a) β') :
    P.Matches j hj.le α (fun t => if P.Early j t then β' t else 0) ∧
      (∀ t, ¬ P.Current j t → (if P.Current j t then β' t else 0) = 0) ∧
      β' = (fun t => if P.Early j t then β' t else 0) +
        (fun t => if P.Current j t then β' t else 0) ∧
      P.nodeExponent j hj β' = a := by
  obtain ⟨β, γ, hβ, hγ, hsum, hnode⟩ := (P.matches_succ_iff hj α a β').1 h
  have hβeq : β = fun t => if P.Early j t then β' t else 0 := by
    funext t
    by_cases he : P.Early j t
    · have hnot : ¬ P.Current j t := fun hc => P.not_early_of_current j t hc he
      have hγ0 : γ t = 0 := hγ t hnot
      rw [hsum, Pi.add_apply, hγ0, add_zero]
      simp [he]
    · have hb0 : β t = 0 := hβ.1 t he
      simp [he, hb0]
  have hγeq : γ = fun t => if P.Current j t then β' t else 0 := by
    funext t
    by_cases hc : P.Current j t
    · have hnotE : ¬ P.Early j t := P.not_early_of_current j t hc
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

/-- Membership in the finite matching set is matching. -/
private theorem matches_mem_iff (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m)
    (α : Space j) (β : Fin P.count → ℕ) :
    β ∈ (P.matches_finite' j hj α).toFinset ↔ P.Matches j hj α β :=
  Set.Finite.mem_toFinset (P.matches_finite' j hj α)

/-- One next-band monomial with its node-`j` exponential. -/
private def childTerm (P : FlagPresentation E) (j : ℕ) (hj : j < m)
    (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (y0 : (Fin P.count → ℂ) × ComplexSpace n) (x : ComplexSpace (n + k))
    (β' : Fin P.count → ℕ) : ℂ :=
  smallTaylorCoeff v y0 β' *
    Complex.exp (-((P.nodeExponent j hj β' : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
      ∏ t, P.shifted (j + 1) t x ^ β' t

/-- The kept pairs are exactly the children whose node lies in `terms`. -/
private theorem kept_child_sum_eq (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (α : Space j) (cut : ℝ) (terms : Finset ℝ)
    (htermsCut : ∀ a ∈ terms, a < cut)
    (htermsCover : ∀ a, a < cut → (∃ β, P.Matches (j + 1) hj (Fin.snoc α a) β) → a ∈ terms)
    (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (y0 : (Fin P.count → ℂ) × ComplexSpace n) (x : ComplexSpace (n + k)) :
    ∑ β ∈ (P.matches_finite' j hj.le α).toFinset,
        ∑ γ ∈ currentKept P j hj cut β, childTerm P j hj v y0 x (β + γ) =
      ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
        ∑ β' ∈ (P.matches_finite' (j + 1) hj (Fin.snoc α a)).toFinset,
          smallTaylorCoeff v y0 β' * ∏ t, P.shifted (j + 1) t x ^ β' t := by
  classical
  let matchSet := (P.matches_finite' j hj.le α).toFinset
  let S := matchSet.sigma fun β => currentKept P j hj cut β
  let T := terms.sigma fun a => (P.matches_finite' (j + 1) hj (Fin.snoc α a)).toFinset
  have hL : (∑ β ∈ matchSet, ∑ γ ∈ currentKept P j hj cut β,
      childTerm P j hj v y0 x (β + γ)) = ∑ p ∈ S, childTerm P j hj v y0 x (p.1 + p.2) := by
    symm
    simpa [S, matchSet] using
      (Finset.sum_sigma (s := matchSet) (t := fun β => currentKept P j hj cut β)
        (f := fun p => childTerm P j hj v y0 x (p.1 + p.2)))
  have hR : (∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
        ∑ β' ∈ (P.matches_finite' (j + 1) hj (Fin.snoc α a)).toFinset,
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
      (P.matches_succ_iff hj α (P.nodeExponent j hj (p.1 + p.2)) (p.1 + p.2)).2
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
    rcases P.matches_succ_explicit hj α q.1 q.2 hβ' with ⟨hM, hsupp, hsum, hnode⟩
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
    obtain ⟨hearly, hcurrent⟩ := early_current_split P j hj.le α hβ hsupp
    refine Sigma.ext (by simpa using hearly) (heq_of_eq (by simpa using hcurrent))
  · intro q hq
    obtain ⟨_ha, hβ'mem⟩ := Finset.mem_sigma.mp hq
    have hβ' : P.Matches (j + 1) hj (Fin.snoc α q.1) q.2 :=
      (matches_mem_iff P (j + 1) hj (Fin.snoc α q.1) q.2).mp hβ'mem
    rcases P.matches_succ_explicit hj α q.1 q.2 hβ' with ⟨_, _, hsum, hnode⟩
    refine Sigma.ext ?_ (heq_of_eq hsum.symm)
    · rw [← hsum, hnode]
  · intro p _hp
    unfold childTerm
    rw [mul_comm (smallTaylorCoeff v y0 (p.1 + p.2))
        (Complex.exp (-((P.nodeExponent j hj (p.1 + p.2) : ℝ) : ℂ) *
          flagScales E x ⟨j, hj⟩)),
      mul_assoc]

/-- Cauchy factors at ratio `ρ` and a geometric `ρ / 4` collapse to `(W / ρ)` and `1 / 4`. -/
private theorem cauchy_geom_arith {M ρ W : ℝ} {d n : ℕ} (hρ : 0 < ρ) :
    M * ρ⁻¹ ^ (d + n + 1) * W ^ (d + 1) * (ρ / 4) ^ n =
      M * (W / ρ) ^ (d + 1) * (1 / 4) ^ n := by
  have hsplit : d + n + 1 = d + 1 + n := by omega
  rw [hsplit, pow_add, div_pow]
  have hcancel : ρ⁻¹ ^ n * (ρ ^ n / (4 : ℝ) ^ n) = (1 / 4) ^ n := by
    calc
      ρ⁻¹ ^ n * (ρ ^ n / (4 : ℝ) ^ n)
          = ρ⁻¹ ^ n * (ρ ^ n * (4 ^ n)⁻¹) := by rw [div_eq_mul_inv]
        _ = (ρ⁻¹ ^ n * ρ ^ n) * (4 ^ n)⁻¹ := by rw [← mul_assoc]
        _ = (ρ⁻¹ * ρ) ^ n * (4 ^ n)⁻¹ := by rw [← mul_pow]
        _ = (1 : ℝ) ^ n * (4 ^ n)⁻¹ := by rw [inv_mul_cancel₀ hρ.ne']
        _ = (4 ^ n)⁻¹ := by rw [one_pow, one_mul]
        _ = (4⁻¹) ^ n := by rw [inv_pow]
        _ = (1 / 4) ^ n := by rw [← one_div]
  have hbase : ρ⁻¹ ^ (d + 1) * W ^ (d + 1) = (W / ρ) ^ (d + 1) := by
    rw [mul_comm, ← mul_pow, div_eq_mul_inv]
  calc
    M * (ρ⁻¹ ^ (d + 1) * ρ⁻¹ ^ n) * W ^ (d + 1) * (ρ ^ n / 4 ^ n)
        = M * (ρ⁻¹ ^ (d + 1) * W ^ (d + 1)) * (ρ⁻¹ ^ n * (ρ ^ n / 4 ^ n)) := by ring
      _ = M * (W / ρ) ^ (d + 1) * (1 / 4) ^ n := by rw [hbase, hcancel]

/-- Replace the four factors of a product by larger nonnegative ones. -/
private theorem mul4_le {a a' b c c' d d' : ℝ}
    (ha : a ≤ a') (hc : c ≤ c') (hd : d ≤ d')
    (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) (ha' : 0 ≤ a') (hc'0 : 0 ≤ c') :
    a * b * c * d ≤ a' * b * c' * d' := by
  have h1 : a * b ≤ a' * b := mul_le_mul_of_nonneg_right ha hb
  have h2 : a * b * c ≤ a' * b * c := mul_le_mul_of_nonneg_right h1 hc0
  have h3 : a * b * c * d ≤ a' * b * c * d := mul_le_mul_of_nonneg_right h2 hd0
  have h4 : a' * b * c ≤ a' * b * c' :=
    mul_le_mul_of_nonneg_left hc (mul_nonneg ha' hb)
  have h5 : a' * b * c * d ≤ a' * b * c' * d := mul_le_mul_of_nonneg_right h4 hd0
  have h6 : a' * b * c' * d ≤ a' * b * c' * d' :=
    mul_le_mul_of_nonneg_left hd (mul_nonneg (mul_nonneg ha' hb) hc'0)
  exact le_trans (le_trans h3 h5) h6

/-- Pulling one factor of `1 / 4` out of a power. -/
private theorem quarter_pred (k : ℕ) :
    (1 / 4 : ℝ) ^ k = 4 * (1 / 4) ^ (k + 1) := by
  refine Eq.symm ?_
  calc
    (4 : ℝ) * (1 / 4) ^ (k + 1) = 4 * ((1 / 4) ^ k * (1 / 4)) := by rw [pow_succ]
      _ = (4 * (1 / 4)) * (1 / 4) ^ k := by ring
      _ = (1 / 4) ^ k := by norm_num

/-- The degree sum over multi-indices positive at one coordinate. -/
private theorem geom_fourth_support {p : ℕ} (t : Fin p) :
    ∑' γ : {γ : Fin p → ℕ // 0 < γ t}, (1 / 4 : ℝ) ^ ((∑ i, γ.1 i) - 1) =
      (4 / 3 : ℝ) ^ p := by
  rw [← (addBasisEquiv t).tsum_eq (fun γ => (1 / 4 : ℝ) ^ ((∑ i, γ.1 i) - 1))]
  have hterm : ∀ η : Fin p → ℕ,
      (1 / 4 : ℝ) ^ ((∑ i, (addBasisEquiv t η).1 i) - 1) = (1 / 4 : ℝ) ^ (∑ i, η i) := by
    intro η
    rw [addBasisEquiv_degree, Nat.add_sub_cancel]
  rw [tsum_congr hterm, geom_fourth]

/-- The same sum, written with an indicator on the whole cube. -/
private theorem geom_fourth_indicator {p : ℕ} (t : Fin p) :
    ∑' γ : Fin p → ℕ, (if 0 < γ t then (1 / 4 : ℝ) ^ ((∑ i, γ i) - 1) else 0) =
      (4 / 3 : ℝ) ^ p := by
  classical
  let s : Set (Fin p → ℕ) := {γ | 0 < γ t}
  let f : (Fin p → ℕ) → ℝ := fun δ => (1 / 4 : ℝ) ^ ((∑ i, δ i) - 1)
  have hsub : (∑' γ : s, f γ) = ∑' γ : Fin p → ℕ, s.indicator f γ :=
    tsum_subtype s f
  have hif : (∑' γ : Fin p → ℕ, s.indicator f γ) =
      ∑' γ : Fin p → ℕ,
        if 0 < γ t then (1 / 4 : ℝ) ^ ((∑ i, γ i) - 1) else 0 := by
    refine tsum_congr fun γ => ?_
    by_cases h : 0 < γ t
    · simp [s, f, h]
    · simp [s, f, h]
  let e : {γ : Fin p → ℕ // 0 < γ t} ≃ ↑s :=
    { toFun := fun γ => ⟨γ.1, by simpa only [s, Set.mem_setOf_eq] using γ.2⟩
      invFun := fun γ => ⟨γ.1, by simpa only [s, Set.mem_setOf_eq] using γ.2⟩
      left_inv := fun γ => Subtype.ext rfl
      right_inv := fun γ => Subtype.ext rfl }
  have htransport : (∑' γ : ↑s, f (γ : Fin p → ℕ)) =
      ∑' γ : {γ : Fin p → ℕ // 0 < γ t}, f γ.1 := by
    have hsum := e.tsum_eq (fun γ : ↑s => f (γ : Fin p → ℕ))
    rw [← hsum]
    refine tsum_congr fun γ => ?_
    simp [e, f]
  rw [← hif, ← hsub, htransport]
  simpa [f] using geom_fourth_support t

/-- A next-band monomial is at most the Cauchy factor times the node exponential. -/
private theorem childTerm_norm_le (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    {room : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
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
  have hc := smallTaylorCoeff_norm_le hroom hv hρ hpoly β'
  have hp := norm_prod_pow_le hshift β'
  rw [norm_mul, norm_mul]
  have hpow : ρ⁻¹ ^ (∑ t, β' t) * W ^ (∑ t, β' t) = (W / ρ) ^ (∑ t, β' t) := by
    rw [← mul_pow, div_eq_mul_inv, mul_comm]
  have hMc : 0 ≤ M * ρ⁻¹ ^ (∑ t, β' t) := (norm_nonneg _).trans hc
  calc
    ‖smallTaylorCoeff v y0 β'‖ *
          ‖Complex.exp (-((P.nodeExponent j hj β' : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ *
        ‖∏ t, P.shifted (j + 1) t x ^ β' t‖
        ≤ (M * ρ⁻¹ ^ (∑ t, β' t)) *
            ‖Complex.exp (-((P.nodeExponent j hj β' : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ *
          ‖∏ t, P.shifted (j + 1) t x ^ β' t‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (M * ρ⁻¹ ^ (∑ t, β' t)) *
            ‖Complex.exp (-((P.nodeExponent j hj β' : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ *
          W ^ (∑ t, β' t) := by
          exact mul_le_mul_of_nonneg_left hp (mul_nonneg hMc (norm_nonneg _))
      _ = M * (ρ⁻¹ ^ (∑ t, β' t) * W ^ (∑ t, β' t)) *
            ‖Complex.exp (-((P.nodeExponent j hj β' : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
          ring
      _ = M * (W / ρ) ^ (∑ t, β' t) *
            ‖Complex.exp (-((P.nodeExponent j hj β' : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
          rw [hpow]

/-- Peeling one current basis vector splits the monomial into a dropped exponential and a displacement. -/
private theorem childTerm_peel (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (x : ComplexSpace (n + k))
    (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (y0 : (Fin P.count → ℂ) × ComplexSpace n)
    {β γ : Fin P.count → ℕ} (hγ : ∀ t, ¬ P.Current j t → γ t = 0)
    {t : Fin P.count} (ht : P.Current j t) (hpos : 0 < γ t) :
    childTerm P j hj v y0 x (β + γ) =
      smallTaylorCoeff v y0 (β + γ) *
        Complex.exp (-((P.nodeExponent j hj
            (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℝ) : ℂ) *
          flagScales E x ⟨j, hj⟩) *
        (∏ s, P.shifted (j + 1) s x ^
          (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) s) *
        ∏ s, (fun i => if P.Current j i then P.argument i x else 0) s ^
          ((addBasisEquiv t).symm ⟨γ, hpos⟩) s := by
  classical
  set η : Fin P.count → ℕ := (addBasisEquiv t).symm ⟨γ, hpos⟩
  set e : Fin P.count → ℕ := Pi.single t (1 : ℕ)
  set Z : ℂ := flagScales E x ⟨j, hj⟩
  have hval : (addBasisEquiv t η).1 = γ := by
    simpa [η] using congrArg Subtype.val ((addBasisEquiv t).right_inv ⟨γ, hpos⟩)
  have hγeq : γ = η + e := by
    funext s
    have hs : (addBasisEquiv t η).1 s = η s + (if s = t then 1 else 0) := rfl
    have he : e s = if s = t then 1 else 0 := by simpa [e] using single_one_apply t s
    rw [← congrFun hval s, hs, Pi.add_apply, he]
  have hsum : (β + e) + η = β + γ := by
    rw [hγeq]
    funext s
    simp only [Pi.add_apply]
    omega
  have hη : ∀ s, ¬ P.Current j s → η s = 0 := by
    intro s hs
    have hne : s ≠ t := fun hst => hs (hst ▸ ht)
    have hγ0 : γ s = 0 := hγ s hs
    have hηs : η s = if s = t then γ s - 1 else γ s := rfl
    rw [hηs, if_neg hne, hγ0]
  have hnode : P.nodeExponent j hj (β + γ) =
      P.nodeExponent j hj (β + e) + P.nodeExponent j hj η := by
    rw [← hsum]
    exact P.nodeExponent_add j hj (β + e) η
  have hprod : (∏ s, P.shifted (j + 1) s x ^ (β + γ) s) =
      (∏ s, P.shifted (j + 1) s x ^ (β + e) s) *
        ∏ s, P.shifted (j + 1) s x ^ η s := by
    rw [← hsum]
    exact (prod_shifted_pow_mul P (j + 1) x (β + e) η).symm
  have hexp : Complex.exp (-((P.nodeExponent j hj (β + γ) : ℝ) : ℂ) * Z) =
      Complex.exp (-((P.nodeExponent j hj (β + e) : ℝ) : ℂ) * Z) *
        Complex.exp (-((P.nodeExponent j hj η : ℝ) : ℂ) * Z) := by
    rw [hnode]
    set a : ℝ := P.nodeExponent j hj (β + e)
    set b : ℝ := P.nodeExponent j hj η
    have hcast : ((a + b : ℝ) : ℂ) = (a : ℂ) + (b : ℂ) := by norm_cast
    rw [hcast, ← Complex.exp_add]
    congr 1
    ring
  unfold childTerm
  rw [hexp, hprod]
  set cβ : ℂ := smallTaylorCoeff v y0 (β + γ)
  set E1 : ℂ := Complex.exp (-((P.nodeExponent j hj (β + e) : ℝ) : ℂ) * Z)
  set E2 : ℂ := Complex.exp (-((P.nodeExponent j hj η : ℝ) : ℂ) * Z)
  set P1 : ℂ := ∏ s, P.shifted (j + 1) s x ^ (β + e) s
  set P2 : ℂ := ∏ s, P.shifted (j + 1) s x ^ η s
  have hback : E2 * P2 = ∏ s, P.shifted j s x ^ η s := by
    simpa [E2, P2, Z] using (P.prod_shifted_eq hj η x).symm
  have hdisp : (∏ s, P.shifted j s x ^ η s) =
      ∏ s, (fun i => if P.Current j i then P.argument i x else 0) s ^ η s :=
    (P.prod_displace_eq_shifted j x η hη).symm
  calc
    cβ * (E1 * E2) * (P1 * P2) = cβ * E1 * P1 * (E2 * P2) := by ring
    _ = cβ * E1 * P1 * ∏ s, P.shifted j s x ^ η s := by rw [hback]
    _ = cβ * E1 * P1 *
          ∏ s, (fun i => if P.Current j i then P.argument i x else 0) s ^ η s := by
        rw [hdisp]

/-- After peeling one current step, the monomial is a dropped factor times `(1 / 4)` to the leftover degree. -/
private theorem childTerm_peel_norm (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    {room : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin P.count → ℂ) × ComplexSpace n} (_hy0 : y0 ∈ room) {ρ M W : ℝ} (hρ : 0 < ρ)
    (hW : 1 ≤ W)
    (hpoly : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = y0.2 →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M)
    (x : ComplexSpace (n + k))
    (hshift : ∀ t, ‖P.shifted (j + 1) t x‖ ≤ W)
    (harg : ∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρ / 4)
    {β γ : Fin P.count → ℕ} (hγ : ∀ t, ¬ P.Current j t → γ t = 0)
    {t : Fin P.count} (ht : P.Current j t) (hpos : 0 < γ t) :
    ‖childTerm P j hj v y0 x (β + γ)‖ ≤
      M * (W / ρ) ^ ((∑ s, β s) + 1) * (1 / 4) ^ ((∑ s, γ s) - 1) *
        ‖Complex.exp (-((P.nodeExponent j hj
            (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℝ) : ℂ) *
          flagScales E x ⟨j, hj⟩)‖ := by
  have hM0 : 0 ≤ M := by
    have hy := hpoly y0 rfl (fun _ => by simpa using hρ.le)
    exact (norm_nonneg _).trans hy.2
  set η : Fin P.count → ℕ := (addBasisEquiv t).symm ⟨γ, hpos⟩
  have hpeel := childTerm_peel P hj x v y0 (β := β) hγ ht hpos
  have hdegη : (∑ s, γ s) = (∑ s, η s) + 1 := by
    have hval : (addBasisEquiv t η).1 = γ := by
      simpa [η] using congrArg Subtype.val ((addBasisEquiv t).right_inv ⟨γ, hpos⟩)
    rw [← hval]
    exact addBasisEquiv_degree t η
  have hdeg : (∑ s, (β + γ) s) = (∑ s, β s) + (∑ s, η s) + 1 := by
    have hsplit : (∑ s, (β + γ) s) = (∑ s, β s) + ∑ s, γ s := by
      simp [Pi.add_apply, Finset.sum_add_distrib]
    rw [hsplit, hdegη, add_assoc]
  have hdege : (∑ s, (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) s) =
      (∑ s, β s) + 1 := by
    have hone : (∑ s, (Pi.single t (1 : ℕ) : Fin P.count → ℕ) s) = 1 := by
      rw [single_eq_indicator]
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hs
        simp [hs]
      · intro htu
        exact absurd (Finset.mem_univ t) htu
    calc
      ∑ s, (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) s
          = ∑ s, (β s + (Pi.single t (1 : ℕ) : Fin P.count → ℕ) s) := by
            simp [Pi.add_apply]
        _ = (∑ s, β s) + ∑ s, (Pi.single t (1 : ℕ) : Fin P.count → ℕ) s :=
            Finset.sum_add_distrib
        _ = (∑ s, β s) + 1 := by rw [hone]
  let z : Fin P.count → ℂ := fun i => if P.Current j i then P.argument i x else 0
  have hz : ∀ s, ‖z s‖ ≤ ρ / 4 := by
    intro s
    by_cases hs : P.Current j s
    · simpa [z, hs] using harg s hs
    · have hz0 : z s = 0 := by simp [z, hs]
      rw [hz0]
      simpa using div_nonneg hρ.le (by norm_num : (0 : ℝ) ≤ 4)
  have hc := smallTaylorCoeff_norm_le hroom hv hρ hpoly (β + γ)
  have hp := norm_prod_pow_le hshift (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ))
  have hu := norm_prod_pow_le hz η
  rw [hpeel, norm_mul, norm_mul, norm_mul]
  have hpow : (1 / 4 : ℝ) ^ (∑ s, η s) = (1 / 4 : ℝ) ^ ((∑ s, γ s) - 1) := by
    rw [hdegη, Nat.add_sub_cancel]
  set E0 : ℝ := ‖Complex.exp (-((P.nodeExponent j hj
      (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℝ) : ℂ) *
    flagScales E x ⟨j, hj⟩)‖
  have hle :
      ‖smallTaylorCoeff v y0 (β + γ)‖ * E0 *
        ‖∏ s, P.shifted (j + 1) s x ^
          (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) s‖ *
        ‖∏ s, z s ^ η s‖ ≤
      (M * ρ⁻¹ ^ (∑ s, (β + γ) s)) * E0 *
        (W ^ (∑ s, (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) s)) *
        ((ρ / 4) ^ (∑ s, η s)) :=
    mul4_le hc hp hu
      (by simpa [E0] using norm_nonneg (Complex.exp (-((P.nodeExponent j hj
        (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℝ) : ℂ) *
        flagScales E x ⟨j, hj⟩)))
      (norm_nonneg _) (norm_nonneg _)
      (mul_nonneg hM0 (pow_nonneg (inv_nonneg.mpr hρ.le) _))
      (pow_nonneg (le_trans zero_le_one hW) _)
  have hbound :
      (M * ρ⁻¹ ^ (∑ s, (β + γ) s)) * E0 *
        (W ^ (∑ s, (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) s)) *
        ((ρ / 4) ^ (∑ s, η s)) =
      M * (W / ρ) ^ ((∑ s, β s) + 1) * (1 / 4) ^ ((∑ s, γ s) - 1) * E0 := by
    rw [hdeg, hdege]
    have harith := cauchy_geom_arith (M := M) (ρ := ρ) (W := W)
      (d := ∑ s, β s) (n := ∑ s, η s) hρ
    calc
      (M * ρ⁻¹ ^ ((∑ s, β s) + (∑ s, η s) + 1)) * E0 *
            (W ^ ((∑ s, β s) + 1)) * ((ρ / 4) ^ (∑ s, η s))
          = (M * ρ⁻¹ ^ ((∑ s, β s) + (∑ s, η s) + 1) * W ^ ((∑ s, β s) + 1) *
              (ρ / 4) ^ (∑ s, η s)) * E0 := by ring
        _ = (M * (W / ρ) ^ ((∑ s, β s) + 1) * (1 / 4) ^ (∑ s, η s)) * E0 := by
            rw [harith]
        _ = (M * (W / ρ) ^ ((∑ s, β s) + 1) *
              (1 / 4) ^ ((∑ s, γ s) - 1)) * E0 :=
            congrArg (fun r => (M * (W / ρ) ^ ((∑ s, β s) + 1) * r) * E0) hpow
        _ = M * (W / ρ) ^ ((∑ s, β s) + 1) * (1 / 4) ^ ((∑ s, γ s) - 1) * E0 := by
            ring
  exact le_trans hle (le_of_eq hbound)

/-- The Taylor contribution of one multi-index, or zero when it leaves the current arguments. -/
private def seriesTerm (P : FlagPresentation E) (j : ℕ) (hj : j < m)
    (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (y0 : (Fin P.count → ℂ) × ComplexSpace n) (x : ComplexSpace (n + k))
    (β γ : Fin P.count → ℕ) : ℂ :=
  if ∀ t, ¬ P.Current j t → γ t = 0 then childTerm P j hj v y0 x (β + γ) else 0

/-- The displaced coefficient is the sum of its current-supported Taylor monomials. -/
private theorem seriesTerm_hasSum (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (α : Space j)
    {room : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin P.count → ℂ) × ComplexSpace n} (hy0 : y0 ∈ room)
    (x : ComplexSpace (n + k)) {ρ M : ℝ} (hρ : 0 < ρ)
    (hpoly : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = y0.2 →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M)
    {β : Fin P.count → ℕ} (hβ : P.Matches j hj.le α β)
    {u : Fin P.count → ℂ} (hu : ∀ t, ‖u t‖ ≤ ρ / 4)
    (hu_def : u = fun t => if P.Current j t then P.argument t x else 0) :
    HasSum (seriesTerm P j hj v y0 x β)
      (smallTaylorCoeff v (y0.1 + u, y0.2) β * ∏ t, P.shifted j t x ^ β t) := by
  classical
  subst hu_def
  have hTaylor := smallTaylorCoeff_displace_hasSum hroom hv hρ hpoly β hu
  refine HasSum.congr_fun (hTaylor.mul_right (∏ t, P.shifted j t x ^ β t)) ?_
  intro γ
  by_cases hγ : ∀ t, ¬ P.Current j t → γ t = 0
  · have htr := transition_monomial_eq P hj x hroom hv hy0
      (P.matches_disjoint_current j hj.le α hβ hγ) hγ
    rw [seriesTerm, if_pos hγ]
    exact htr.symm
  · rw [seriesTerm, if_neg hγ]
    have hex : ∃ t, ¬ P.Current j t ∧ γ t ≠ 0 := by
      by_contra h
      apply hγ
      intro t ht
      by_contra hγt
      exact h ⟨t, ht, hγt⟩
    obtain ⟨t, ht, hγt⟩ := hex
    have hu0 : (fun s => if P.Current j s then P.argument s x else 0) t = 0 := by
      simp [ht]
    rw [polydiscTaylorTerm_of_prod_zero
        (fun X => smallTaylorCoeff v (y0.1 + X, y0.2) β)
        (fun s => if P.Current j s then P.argument s x else 0) γ hu0 hγt, zero_mul]

/-- Adding the zero multi-index does not change the node exponent. -/
private theorem nodeExponent_add_zero (P : FlagPresentation E) (j : ℕ) (hj : j < m)
    (β : Fin P.count → ℕ) :
    P.nodeExponent j hj (β + (0 : Fin P.count → ℕ)) = P.nodeExponent j hj β := by
  unfold FlagPresentation.nodeExponent
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Pi.add_apply, Pi.zero_apply, add_zero]

/-- The terms outside `currentKept` are at most one degree-zero exponential and one
quarter-power series for each current argument. -/
private theorem tail_norm_le (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    {room : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin P.count → ℂ) × ComplexSpace n} (hy0 : y0 ∈ room) {ρ M W : ℝ} (hρ : 0 < ρ)
    (hW : 1 ≤ W)
    (hpoly : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = y0.2 →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M)
    (x : ComplexSpace (n + k))
    (hshift : ∀ t, ‖P.shifted (j + 1) t x‖ ≤ W)
    (harg : ∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρ / 4)
    (cut : ℝ) (β : Fin P.count → ℕ) :
    ‖∑' γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β},
        seriesTerm P j hj v y0 x β γ.1‖ ≤
      (if cut ≤ P.nodeExponent j hj β then
          M * (W / ρ) ^ (∑ t, β t) *
            ‖Complex.exp (-((P.nodeExponent j hj β : ℝ) : ℂ) *
              flagScales E x ⟨j, hj⟩)‖
        else 0) +
        ∑ t, if P.Current j t then
          M * (W / ρ) ^ ((∑ s, β s) + 1) * (4 / 3 : ℝ) ^ P.count *
            ‖Complex.exp (-((P.nodeExponent j hj
                (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℝ) : ℂ) *
              flagScales E x ⟨j, hj⟩)‖
        else 0 := by
  classical
  have hM0 : 0 ≤ M := by
    have hy := hpoly y0 rfl (fun _ => by simpa using hρ.le)
    exact (norm_nonneg _).trans hy.2
  have hratio : 0 ≤ W / ρ := div_nonneg (zero_le_one.trans hW) hρ.le
  let coeff : Fin P.count → ℝ := fun t =>
    M * (W / ρ) ^ ((∑ s, β s) + 1) *
      ‖Complex.exp (-((P.nodeExponent j hj
          (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℝ) : ℂ) *
        flagScales E x ⟨j, hj⟩)‖
  let bound0 : ℝ :=
    M * (W / ρ) ^ (∑ t, β t) *
      ‖Complex.exp (-((P.nodeExponent j hj β : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩)‖
  let piece : Fin P.count → (Fin P.count → ℕ) → ℝ := fun t γ =>
    if P.Current j t ∧ 0 < γ t then
      coeff t * (1 / 4 : ℝ) ^ ((∑ s, γ s) - 1)
    else 0
  let zeroPart : (Fin P.count → ℕ) → ℝ := fun γ =>
    if γ = 0 ∧ cut ≤ P.nodeExponent j hj β then bound0 else 0
  let major : (Fin P.count → ℕ) → ℝ := fun γ => zeroPart γ + ∑ t, piece t γ
  let S : Finset (Fin P.count → ℕ) := currentKept P j hj cut β
  have hcoeff_nonneg : ∀ t, 0 ≤ coeff t := by
    intro t
    dsimp only [coeff]
    exact mul_nonneg (mul_nonneg hM0 (pow_nonneg hratio _)) (norm_nonneg _)
  have hbound0_nonneg : 0 ≤ bound0 := by
    dsimp only [bound0]
    exact mul_nonneg (mul_nonneg hM0 (pow_nonneg hratio _)) (norm_nonneg _)
  have hpiece_nonneg : ∀ t γ, 0 ≤ piece t γ := by
    intro t γ
    dsimp only [piece]
    by_cases hc : P.Current j t ∧ 0 < γ t
    · rw [if_pos hc]
      exact mul_nonneg (hcoeff_nonneg t) (pow_nonneg (by norm_num) _)
    · rw [if_neg hc]
  have hzero_nonneg : ∀ γ, 0 ≤ zeroPart γ := by
    intro γ
    dsimp only [zeroPart]
    by_cases hc : γ = 0 ∧ cut ≤ P.nodeExponent j hj β
    · rw [if_pos hc]
      exact hbound0_nonneg
    · rw [if_neg hc]
  have hcmp : ∀ t γ, piece t γ ≤ coeff t * (4 * (1 / 4 : ℝ) ^ (∑ i, γ i)) := by
    intro t γ
    dsimp only [piece]
    by_cases hc : P.Current j t ∧ 0 < γ t
    · rw [if_pos hc]
      rcases hc with ⟨_, hpos⟩
      have hdeg : 1 ≤ ∑ i, γ i := by
        have h1 : 1 ≤ γ t := Nat.succ_le_of_lt hpos
        have hs : γ t ≤ ∑ i, γ i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
        exact le_trans h1 hs
      have hpoweq : (1 / 4 : ℝ) ^ ((∑ i, γ i) - 1) =
          4 * (1 / 4 : ℝ) ^ (∑ i, γ i) := by
        have hqp := quarter_pred ((∑ i, γ i) - 1)
        have hsucc : ((∑ i, γ i) - 1) + 1 = ∑ i, γ i := Nat.sub_add_cancel hdeg
        rw [hqp]
        exact congrArg (fun n => (4 : ℝ) * (1 / 4 : ℝ) ^ n) hsucc
      exact le_of_eq (congrArg (fun r => coeff t * r) hpoweq)
    · rw [if_neg hc]
      exact mul_nonneg (hcoeff_nonneg t)
        (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
  have hpieceSum : ∀ t, Summable (piece t) := by
    intro t
    have hgeom : Summable (fun γ : Fin P.count → ℕ => (1 / 4 : ℝ) ^ (∑ i, γ i)) :=
      geom_pi_summable (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    have hup : Summable (fun γ : Fin P.count → ℕ =>
        coeff t * (4 * (1 / 4 : ℝ) ^ (∑ i, γ i))) :=
      (hgeom.mul_left (4 : ℝ)).mul_left (coeff t)
    exact hup.of_nonneg_of_le (fun γ => hpiece_nonneg t γ) (fun γ => hcmp t γ)
  have hoff : ∀ γ, γ ≠ (0 : Fin P.count → ℕ) → zeroPart γ = 0 := by
    intro γ hγ
    dsimp only [zeroPart]
    rw [if_neg (fun h => hγ h.1)]
  have hzeroSum : Summable zeroPart :=
    (hasSum_single (0 : Fin P.count → ℕ) hoff).summable
  have hpieceAll : Summable (fun γ => ∑ t, piece t γ) :=
    summable_sum (fun t (_ : t ∈ Finset.univ) => hpieceSum t)
  have hMajorSummable : Summable major := by
    have h := hzeroSum.add hpieceAll
    dsimp only [major]
    exact h
  have hMajorNonneg : ∀ γ, 0 ≤ major γ := by
    intro γ
    dsimp only [major]
    exact add_nonneg (hzero_nonneg γ) (Finset.sum_nonneg fun t _ => hpiece_nonneg t γ)
  have hpoint : ∀ γ : {γ : Fin P.count → ℕ // γ ∉ S},
      ‖seriesTerm P j hj v y0 x β γ.1‖ ≤ major γ.1 := by
    intro γ
    by_cases hsupp : ∀ t, ¬ P.Current j t → γ.1 t = 0
    · rw [seriesTerm, if_pos hsupp]
      by_cases hzero : γ.1 = 0
      · have hcut : cut ≤ P.nodeExponent j hj β := by
          by_contra hlt
          have hnode : P.nodeExponent j hj (β + γ.1) < cut := by
            rw [hzero, nodeExponent_add_zero]
            exact not_le.mp hlt
          exact γ.2 (mem_currentKept P hj hsupp hnode)
        have hnorm :=
          childTerm_norm_le P hj hroom hv hρ hpoly x hshift (β + γ.1)
        rw [hzero] at hnorm
        have hdeg : (∑ t, (β + (0 : Fin P.count → ℕ)) t) = ∑ t, β t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Pi.add_apply, Pi.zero_apply, add_zero]
        rw [hdeg, nodeExponent_add_zero] at hnorm
        have hmajor0 : major (0 : Fin P.count → ℕ) = bound0 := by
          have hpiece0 : ∀ t, piece t (0 : Fin P.count → ℕ) = 0 := by
            intro t
            have hc : ¬ (P.Current j t ∧ 0 < (0 : Fin P.count → ℕ) t) := by
              intro h
              have : (0 : ℕ) < 0 := by simpa using h.2
              exact lt_irrefl _ this
            dsimp only [piece]
            rw [if_neg hc]
          have hsum : (∑ t, piece t (0 : Fin P.count → ℕ)) = 0 :=
            Finset.sum_eq_zero fun t _ => hpiece0 t
          dsimp only [major, zeroPart]
          rw [if_pos ⟨rfl, hcut⟩, hsum, add_zero]
        rw [hzero]
        exact hnorm.trans (le_of_eq hmajor0.symm)
      · have hex : ∃ t, P.Current j t ∧ 0 < γ.1 t := by
          by_contra h
          apply hzero
          funext s
          by_cases hs : P.Current j s
          · have hnot : ¬ 0 < γ.1 s := fun hpos => h ⟨s, hs, hpos⟩
            exact Nat.eq_zero_of_le_zero (not_lt.mp hnot)
          · exact hsupp s hs
        obtain ⟨t, ht, hpos⟩ := hex
        have hpeel := childTerm_peel_norm P hj hroom hv hy0 hρ hW hpoly x hshift harg
          (β := β) (γ := γ.1) hsupp ht hpos
        have hpiece : piece t γ.1 =
            coeff t * (1 / 4 : ℝ) ^ ((∑ s, γ.1 s) - 1) := by
          dsimp only [piece]
          rw [if_pos ⟨ht, hpos⟩]
        have hrearr :
            M * (W / ρ) ^ ((∑ s, β s) + 1) * (1 / 4) ^ ((∑ s, γ.1 s) - 1) *
                ‖Complex.exp (-((P.nodeExponent j hj
                    (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℝ) : ℂ) *
                  flagScales E x ⟨j, hj⟩)‖ =
              coeff t * (1 / 4 : ℝ) ^ ((∑ s, γ.1 s) - 1) := by
          dsimp only [coeff]
          ring
        have hle1 : ‖childTerm P j hj v y0 x (β + γ.1)‖ ≤ piece t γ.1 := by
          refine le_trans hpeel ?_
          rw [hpiece]
          exact le_of_eq hrearr
        have hleSum : piece t γ.1 ≤ ∑ s, piece s γ.1 :=
          Finset.single_le_sum (fun s _ => hpiece_nonneg s γ.1) (Finset.mem_univ t)
        have hleMajor : (∑ s, piece s γ.1) ≤ major γ.1 := by
          dsimp only [major]
          exact le_add_of_nonneg_left (hzero_nonneg γ.1)
        exact le_trans hle1 (le_trans hleSum hleMajor)
    · rw [seriesTerm, if_neg hsupp, norm_zero]
      exact hMajorNonneg γ.1
  have hMajorSub : Summable (fun γ : {γ : Fin P.count → ℕ // γ ∉ S} => major γ.1) :=
    hMajorSummable.subtype (fun γ => γ ∉ S)
  have hNormSub : Summable (fun γ : {γ : Fin P.count → ℕ // γ ∉ S} =>
      ‖seriesTerm P j hj v y0 x β γ.1‖) :=
    hMajorSub.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  have hzero_tsum : ∑' γ, zeroPart γ =
      if cut ≤ P.nodeExponent j hj β then bound0 else 0 := by
    rw [tsum_eq_single (0 : Fin P.count → ℕ) hoff]
    by_cases hcut : cut ≤ P.nodeExponent j hj β
    · rw [if_pos hcut]
      dsimp only [zeroPart]
      rw [if_pos ⟨rfl, hcut⟩]
    · rw [if_neg hcut]
      dsimp only [zeroPart]
      rw [if_neg (fun h : (0 : Fin P.count → ℕ) = 0 ∧ cut ≤ P.nodeExponent j hj β => hcut h.2)]
  have hpiece_tsum : ∀ t, ∑' γ, piece t γ =
      if P.Current j t then coeff t * (4 / 3 : ℝ) ^ P.count else 0 := by
    intro t
    by_cases ht : P.Current j t
    · rw [if_pos ht]
      have hfac : ∀ γ, piece t γ =
          coeff t * (if 0 < γ t then (1 / 4 : ℝ) ^ ((∑ i, γ i) - 1) else 0) := by
        intro γ
        by_cases hpos : 0 < γ t
        · dsimp only [piece]
          rw [if_pos ⟨ht, hpos⟩, if_pos hpos]
        · dsimp only [piece]
          rw [if_neg (fun h : P.Current j t ∧ 0 < γ t => hpos h.2), if_neg hpos, mul_zero]
      rw [tsum_congr hfac, tsum_mul_left, geom_fourth_indicator t]
    · rw [if_neg ht]
      have hfac : ∀ γ, piece t γ = 0 := by
        intro γ
        dsimp only [piece]
        rw [if_neg (fun h : P.Current j t ∧ 0 < γ t => ht h.1)]
      rw [tsum_congr hfac, tsum_zero]
  have hpiece_all_tsum : ∑' γ, ∑ t, piece t γ = ∑ t, ∑' γ, piece t γ :=
    Summable.tsum_finsetSum (fun t (_ : t ∈ Finset.univ) => hpieceSum t)
  have hpiece_sum_tsum : ∑ t, ∑' γ, piece t γ =
      ∑ t, if P.Current j t then coeff t * (4 / 3 : ℝ) ^ P.count else 0 := by
    refine Finset.sum_congr rfl fun t _ => hpiece_tsum t
  have hmajor_eq : ∑' γ, major γ =
      (if cut ≤ P.nodeExponent j hj β then bound0 else 0) +
        ∑ t, if P.Current j t then coeff t * (4 / 3 : ℝ) ^ P.count else 0 := by
    have hsplit : (∑' γ, (zeroPart γ + ∑ t, piece t γ)) =
        (∑' γ, zeroPart γ) + ∑' γ, ∑ t, piece t γ :=
      hzeroSum.tsum_add hpieceAll
    calc
      ∑' γ, major γ = ∑' γ, (zeroPart γ + ∑ t, piece t γ) := by
        dsimp only [major]
      _ = (∑' γ, zeroPart γ) + ∑' γ, ∑ t, piece t γ := hsplit
      _ = (∑' γ, zeroPart γ) + ∑ t, ∑' γ, piece t γ := by rw [hpiece_all_tsum]
      _ = (if cut ≤ P.nodeExponent j hj β then bound0 else 0) +
            ∑ t, if P.Current j t then coeff t * (4 / 3 : ℝ) ^ P.count else 0 := by
          rw [hzero_tsum, hpiece_sum_tsum]
  have hRHS :
      ((if cut ≤ P.nodeExponent j hj β then bound0 else 0) +
          ∑ t, if P.Current j t then coeff t * (4 / 3 : ℝ) ^ P.count else 0) =
        ((if cut ≤ P.nodeExponent j hj β then
            M * (W / ρ) ^ (∑ t, β t) *
              ‖Complex.exp (-((P.nodeExponent j hj β : ℝ) : ℂ) *
                flagScales E x ⟨j, hj⟩)‖
          else 0) +
          ∑ t, if P.Current j t then
            M * (W / ρ) ^ ((∑ s, β s) + 1) * (4 / 3 : ℝ) ^ P.count *
              ‖Complex.exp (-((P.nodeExponent j hj
                  (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℝ) : ℂ) *
                flagScales E x ⟨j, hj⟩)‖
          else 0) := by
    refine congrArg (fun s =>
        (if cut ≤ P.nodeExponent j hj β then bound0 else 0) + s) ?_
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : P.Current j t
    · rw [if_pos ht, if_pos ht]
      dsimp only [coeff]
      ring
    · rw [if_neg ht, if_neg ht]
  calc
    ‖∑' γ : {γ : Fin P.count → ℕ // γ ∉ S}, seriesTerm P j hj v y0 x β γ.1‖
        ≤ ∑' γ : {γ : Fin P.count → ℕ // γ ∉ S}, ‖seriesTerm P j hj v y0 x β γ.1‖ :=
          norm_tsum_le_tsum_norm hNormSub
    _ ≤ ∑' γ : {γ : Fin P.count → ℕ // γ ∉ S}, major γ.1 :=
          hNormSub.tsum_le_tsum hpoint hMajorSub
    _ ≤ ∑' γ, major γ :=
          Summable.tsum_subtype_le major (fun γ => γ ∉ S) hMajorNonneg hMajorSummable
    _ = (if cut ≤ P.nodeExponent j hj β then bound0 else 0) +
          ∑ t, if P.Current j t then coeff t * (4 / 3 : ℝ) ^ P.count else 0 := hmajor_eq
    _ = (if cut ≤ P.nodeExponent j hj β then
            M * (W / ρ) ^ (∑ t, β t) *
              ‖Complex.exp (-((P.nodeExponent j hj β : ℝ) : ℂ) *
                flagScales E x ⟨j, hj⟩)‖
          else 0) +
          ∑ t, if P.Current j t then
            M * (W / ρ) ^ ((∑ s, β s) + 1) * (4 / 3 : ℝ) ^ P.count *
              ‖Complex.exp (-((P.nodeExponent j hj
                  (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℝ) : ℂ) *
                flagScales E x ⟨j, hj⟩)‖
          else 0 := hRHS

/-- Degree zero, when the node meets the cutoff, and every current basis step are dropped pairs. -/
private theorem charge_sum_le_dropped (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (α : Space j) (cut : ℝ) (x : ComplexSpace (n + k)) :
    ∑ β ∈ (P.matches_finite' j hj.le α).toFinset,
        ((if cut ≤ P.nodeExponent j hj β then
            ‖Complex.exp (-(P.nodeExponent j hj β : ℂ) * flagScales E x ⟨j, hj⟩)‖
          else 0) +
          ∑ t, if P.Current j t then
            ‖Complex.exp (-(P.nodeExponent j hj
                (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℂ) *
              flagScales E x ⟨j, hj⟩)‖
          else 0) ≤
      ∑ p ∈ P.droppedPairs j hj α cut 0,
        ‖Complex.exp (-(P.nodeExponent j hj (p.1 + p.2) : ℂ) *
          flagScales E x ⟨j, hj⟩)‖ := by
  classical
  let matchSet := (P.matches_finite' j hj.le α).toFinset
  let filtered := matchSet.filter (fun β => cut ≤ P.nodeExponent j hj β)
  let currentIdx := Finset.univ.filter (fun t : Fin P.count => P.Current j t)
  let g0 : (Fin P.count → ℕ) → (Fin P.count → ℕ) × (Fin P.count → ℕ) :=
    fun β => (β, 0)
  let g1 : (Fin P.count → ℕ) × Fin P.count →
      (Fin P.count → ℕ) × (Fin P.count → ℕ) :=
    fun p => (p.1, Pi.single p.2 (1 : ℕ))
  let zeros := filtered.image g0
  let ones := (matchSet ×ˢ currentIdx).image g1
  let f : (Fin P.count → ℕ) × (Fin P.count → ℕ) → ℝ := fun p =>
    ‖Complex.exp (-(P.nodeExponent j hj (p.1 + p.2) : ℂ) * flagScales E x ⟨j, hj⟩)‖
  let exp0 : (Fin P.count → ℕ) → ℝ := fun β =>
    ‖Complex.exp (-(P.nodeExponent j hj β : ℂ) * flagScales E x ⟨j, hj⟩)‖
  let exp1 : (Fin P.count → ℕ) → Fin P.count → ℝ := fun β t =>
    ‖Complex.exp (-(P.nodeExponent j hj
        (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℂ) *
      flagScales E x ⟨j, hj⟩)‖
  have hf0 : ∀ β, f (g0 β) = exp0 β := by
    intro β
    dsimp only [f, g0, exp0]
    rw [nodeExponent_add_zero]
  have hzeros_inj : Set.InjOn g0 filtered := by
    intro β _ β' _ h
    exact congrArg Prod.fst h
  have hones_inj : Set.InjOn g1 ↑(matchSet ×ˢ currentIdx) := by
    intro p _ q _ h
    have hfst : (g1 p).1 = (g1 q).1 := congrArg Prod.fst h
    have h1 : p.1 = q.1 := by simpa [g1] using hfst
    have hsnd : (g1 p).2 = (g1 q).2 := congrArg Prod.snd h
    have he : (Pi.single p.2 (1 : ℕ) : Fin P.count → ℕ) =
        Pi.single q.2 (1 : ℕ) := by simpa [g1] using hsnd
    have ht : p.2 = q.2 := by
      have happ := congrFun he p.2
      have hl : (Pi.single p.2 (1 : ℕ) : Fin P.count → ℕ) p.2 = 1 := by
        simpa using single_one_apply p.2 p.2
      have hr : (Pi.single q.2 (1 : ℕ) : Fin P.count → ℕ) p.2 =
          if p.2 = q.2 then 1 else 0 := by
        simpa using single_one_apply q.2 p.2
      rw [hl, hr] at happ
      by_cases hne : p.2 = q.2
      · exact hne
      · rw [if_neg hne] at happ
        exact absurd happ Nat.one_ne_zero
    exact Prod.ext h1 ht
  have hzero_sub : zeros ⊆ P.droppedPairs j hj α cut 0 := by
    intro p hp
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hmem, hcut⟩ := Finset.mem_filter.mp hβ
    exact dropped_zero_mem P hj α ((matches_mem_iff P j hj.le α β).mp hmem) hcut
  have hone_sub : ones ⊆ P.droppedPairs j hj α cut 0 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hβ, ht⟩ := Finset.mem_product.mp hq
    have hcur : P.Current j q.2 := (Finset.mem_filter.mp ht).2
    exact dropped_basis_mem P hj α cut ((matches_mem_iff P j hj.le α q.1).mp hβ) hcur
  have hdisj : Disjoint zeros ones := by
    refine Finset.disjoint_left.mpr ?_
    intro p hpz hpo
    obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hpz
    obtain ⟨q, _, hqeq⟩ := Finset.mem_image.mp hpo
    have he : (Pi.single q.2 (1 : ℕ) : Fin P.count → ℕ) = 0 := congrArg Prod.snd hqeq
    have hfun := congrFun he q.2
    have hone : (Pi.single q.2 (1 : ℕ) : Fin P.count → ℕ) q.2 = 1 := by
      simpa using single_one_apply q.2 q.2
    have hcontra : (1 : ℕ) = 0 := by
      rw [hone] at hfun
      simpa using hfun
    exact absurd hcontra Nat.one_ne_zero
  change ∑ β ∈ matchSet,
      ((if cut ≤ P.nodeExponent j hj β then exp0 β else 0) +
        ∑ t, if P.Current j t then exp1 β t else 0) ≤
    ∑ p ∈ P.droppedPairs j hj α cut 0, f p
  calc
    ∑ β ∈ matchSet,
        ((if cut ≤ P.nodeExponent j hj β then exp0 β else 0) +
          ∑ t, if P.Current j t then exp1 β t else 0)
      = (∑ β ∈ matchSet, if cut ≤ P.nodeExponent j hj β then exp0 β else 0) +
          ∑ β ∈ matchSet, ∑ t, if P.Current j t then exp1 β t else 0 :=
        Finset.sum_add_distrib
    _ = (∑ β ∈ filtered, exp0 β) +
          ∑ β ∈ matchSet, ∑ t, if P.Current j t then exp1 β t else 0 := by
        congr 1
        exact (Finset.sum_filter (s := matchSet)
          (p := fun β => cut ≤ P.nodeExponent j hj β) (f := exp0)).symm
    _ = (∑ β ∈ filtered, f (g0 β)) +
          ∑ β ∈ matchSet, ∑ t, if P.Current j t then exp1 β t else 0 := by
        refine congrArg (fun s => s +
          ∑ β ∈ matchSet, ∑ t, if P.Current j t then exp1 β t else 0) ?_
        refine Finset.sum_congr rfl fun β _ => (hf0 β).symm
    _ = (∑ p ∈ zeros, f p) +
          ∑ β ∈ matchSet, ∑ t, if P.Current j t then exp1 β t else 0 := by
        congr 1
        dsimp only [zeros]
        exact (Finset.sum_image (f := f) (g := g0) (s := filtered) hzeros_inj).symm
    _ = (∑ p ∈ zeros, f p) +
          ∑ β ∈ matchSet, ∑ t ∈ currentIdx, exp1 β t := by
        congr 1
        refine Finset.sum_congr rfl fun β _ => ?_
        dsimp only [currentIdx]
        exact (Finset.sum_filter (s := Finset.univ)
          (p := fun t => P.Current j t) (f := exp1 β)).symm
    _ = (∑ p ∈ zeros, f p) +
          ∑ β ∈ matchSet, ∑ t ∈ currentIdx, f (g1 (β, t)) := by
        rfl
    _ = (∑ p ∈ zeros, f p) +
          ∑ q ∈ matchSet ×ˢ currentIdx, f (g1 q) := by
        congr 1
        exact (Finset.sum_product (s := matchSet) (t := currentIdx)
          (f := fun q => f (g1 q))).symm
    _ = (∑ p ∈ zeros, f p) + ∑ p ∈ ones, f p := by
        congr 1
        dsimp only [ones]
        exact (Finset.sum_image (f := f) (g := g1) (s := matchSet ×ˢ currentIdx)
          hones_inj).symm
    _ = ∑ p ∈ zeros ∪ ones, f p := (Finset.sum_union hdisj).symm
    _ ≤ ∑ p ∈ P.droppedPairs j hj α cut 0, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.union_subset hzero_sub hone_sub)
          (fun p _ _ => by dsimp only [f]; exact norm_nonneg _)

/- Proof sketch. Exactly the proof of `FlagPresentation.extract_transition_bound` (OneRateLayers/Pending/FlagTransition.lean,
same sketch): the extraction, `pointAt`, `Matches`, `shifted`, `Current`, `droppedPairs` and `nodeExponent` of
`P.withRoomValue room hroom v hv` are those of `P` (definitional: only `room`, `room_open`, `value`, `analytic` change), and the
constants `N, Nw, Cst` are chosen from the arguments alone (the finite matching set of `α` at band `j`, the positive
node-`j` exponents of the current arguments and the cutoff). The room enters only through the polydisc hypothesis, where the
value is analytic (`hv` on the open `room`) and bounded by `M`. If `extract_transition_bound` is proved first, its proof
applies verbatim with `P.room`, `P.value` replaced by `room`, `v`. -/
/-- The transition of the extraction of a flag presentation from band `j` to band `j + 1`, with constants depending only on
the arguments, for every open room and analytic value. Source: `07-regular.tex:478–509`. -/
theorem FlagPresentation.extract_transition_bound_rooms (P : FlagPresentation E) (j : ℕ) (hj : j < m)
    (α : Space j) (cut : ℝ) :
    ∃ (N Nw : ℕ) (Cst : ℝ), 0 ≤ Cst ∧
      ∀ (room : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hroom : IsOpen room)
        (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hv : AnalyticOnNhd ℂ v room) (terms : Finset ℝ),
        (∀ a ∈ terms, a < cut) →
        (∀ a, a < cut → (∃ β, P.Matches (j + 1) hj (Fin.snoc α a) β) → a ∈ terms) →
        ∀ (x : ComplexSpace (n + k)) (M ρ W : ℝ), 0 < ρ → ρ ≤ 1 → 1 ≤ W →
          (∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = (P.pointAt (j + 1) x).2 →
            (∀ t, ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M) →
          (∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρ / 4) →
          (∀ t, ‖P.shifted (j + 1) t x‖ ≤ W) →
          ‖(P.withRoomValue room hroom v hv).extract j hj.le α x -
              ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
                (P.withRoomValue room hroom v hv).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
            Cst * M * (W / ρ) ^ Nw *
              ∑ p ∈ P.droppedPairs j hj α cut N,
                ‖Complex.exp (-(P.nodeExponent j hj (p.1 + p.2) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
  classical
  let matchSet := (P.matches_finite' j hj.le α).toFinset
  let Nw : ℕ := matchSet.sup (fun β => ∑ t, β t) + 1
  let Cst : ℝ := (4 / 3 : ℝ) ^ P.count
  refine ⟨0, Nw, Cst, pow_nonneg (by norm_num) _, ?_⟩
  intro room hroom v hv terms htermsCut htermsCover x M ρ W hρ hρle hW hpoly harg hshift
  let Q := P.withRoomValue room hroom v hv
  let y0 := P.pointAt (j + 1) x
  let u : Fin P.count → ℂ := fun t => if P.Current j t then P.argument t x else 0
  have hpoly0 : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = y0.2 →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M := by
    intro y hy hdist
    exact hpoly y (by simpa [y0] using hy) (by simpa [y0] using hdist)
  have hy0 : y0 ∈ room := (hpoly0 y0 rfl (fun _ => by simpa using hρ.le)).1
  have hM0 : 0 ≤ M := by
    have hy := hpoly0 y0 rfl (fun _ => by simpa using hρ.le)
    exact (norm_nonneg (v y0)).trans hy.2
  have hratio0 : 0 ≤ W / ρ := div_nonneg (zero_le_one.trans hW) hρ.le
  have hratio : 1 ≤ W / ρ := (one_le_div hρ).mpr (hρle.trans hW)
  have hCst0 : 0 ≤ Cst := by
    dsimp only [Cst]
    exact pow_nonneg (by norm_num) _
  have hCst1 : 1 ≤ Cst := by
    dsimp only [Cst]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4 / 3)
  have hpt : P.pointAt j x = (y0.1 + u, y0.2) := by
    rw [P.pointAt_succ_displace j x]
  have hu : ∀ t, ‖u t‖ ≤ ρ / 4 := by
    intro t
    dsimp only [u]
    by_cases ht : P.Current j t
    · rw [if_pos ht]
      exact harg t ht
    · rw [if_neg ht, norm_zero]
      exact div_nonneg hρ.le (by norm_num : (0 : ℝ) ≤ 4)
  have hfin {l : ℕ} (hl : l ≤ m) (α' : Space l) :
      (Q.matches_finite' l hl α').toFinset = (P.matches_finite' l hl α').toFinset := by
    dsimp only [Q]
    rfl
  have hexj : Q.extract j hj.le α x =
      ∑ β ∈ matchSet,
        smallTaylorCoeff v (y0.1 + u, y0.2) β * ∏ t, P.shifted j t x ^ β t := by
    rw [Q.extract_eq_sum' j hj.le α x, hfin hj.le α]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [FlagPresentation.withRoomValue_value P room hroom v hv,
      FlagPresentation.withRoomValue_pointAt P room hroom v hv,
      FlagPresentation.withRoomValue_shifted P room hroom v hv, hpt]
    rfl
  have hex1 (a : ℝ) : Q.extract (j + 1) hj (Fin.snoc α a) x =
      ∑ β' ∈ (P.matches_finite' (j + 1) hj (Fin.snoc α a)).toFinset,
        smallTaylorCoeff v y0 β' * ∏ t, P.shifted (j + 1) t x ^ β' t := by
    rw [Q.extract_eq_sum' (j + 1) hj (Fin.snoc α a) x, hfin hj (Fin.snoc α a)]
    refine Finset.sum_congr rfl fun β' _ => ?_
    rw [FlagPresentation.withRoomValue_value P room hroom v hv,
      FlagPresentation.withRoomValue_pointAt P room hroom v hv,
      FlagPresentation.withRoomValue_shifted P room hroom v hv]
    rfl
  have hmon (β : Fin P.count → ℕ) (hβ : β ∈ matchSet) :
      smallTaylorCoeff v (y0.1 + u, y0.2) β * ∏ t, P.shifted j t x ^ β t =
        ∑ γ ∈ currentKept P j hj cut β, childTerm P j hj v y0 x (β + γ) +
          ∑' γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β},
            seriesTerm P j hj v y0 x β γ.1 := by
    have hmatch : P.Matches j hj.le α β := (matches_mem_iff P j hj.le α β).mp hβ
    have hHas := seriesTerm_hasSum P hj α hroom hv hy0 x hρ hpoly0 hmatch hu rfl
    have hsplit := hHas.summable.sum_add_tsum_subtype_compl (currentKept P j hj cut β)
    have hkept : ∑ γ ∈ currentKept P j hj cut β, seriesTerm P j hj v y0 x β γ =
        ∑ γ ∈ currentKept P j hj cut β, childTerm P j hj v y0 x (β + γ) := by
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [seriesTerm, if_pos (Finset.mem_filter.mp hγ).2.1]
    calc
      smallTaylorCoeff v (y0.1 + u, y0.2) β * ∏ t, P.shifted j t x ^ β t
          = ∑' γ, seriesTerm P j hj v y0 x β γ := hHas.tsum_eq.symm
      _ = (∑ γ ∈ currentKept P j hj cut β, seriesTerm P j hj v y0 x β γ) +
            ∑' γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β},
              seriesTerm P j hj v y0 x β γ.1 := hsplit.symm
      _ = (∑ γ ∈ currentKept P j hj cut β, childTerm P j hj v y0 x (β + γ)) +
            ∑' γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β},
              seriesTerm P j hj v y0 x β γ.1 := by rw [hkept]
  have hterms :
      ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
          Q.extract (j + 1) hj (Fin.snoc α a) x =
        ∑ β ∈ matchSet, ∑ γ ∈ currentKept P j hj cut β,
          childTerm P j hj v y0 x (β + γ) := by
    rw [kept_child_sum_eq P hj α cut terms htermsCut htermsCover v y0 x]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hex1 a]
  have hdiff : Q.extract j hj.le α x -
        ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
          Q.extract (j + 1) hj (Fin.snoc α a) x =
      ∑ β ∈ matchSet, ∑' γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β},
        seriesTerm P j hj v y0 x β γ.1 := by
    rw [hexj, hterms, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [hmon β hβ]
    exact add_sub_cancel_left _ _
  let charge : (Fin P.count → ℕ) → ℝ := fun β =>
    (if cut ≤ P.nodeExponent j hj β then
      ‖Complex.exp (-(P.nodeExponent j hj β : ℂ) * flagScales E x ⟨j, hj⟩)‖
    else 0) +
    ∑ t, if P.Current j t then
      ‖Complex.exp (-(P.nodeExponent j hj
          (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℂ) *
        flagScales E x ⟨j, hj⟩)‖
    else 0
  let C : ℝ := Cst * M * (W / ρ) ^ Nw
  have hC0 : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (mul_nonneg hCst0 hM0) (pow_nonneg hratio0 _)
  have hβle (β : Fin P.count → ℕ) (hβ : β ∈ matchSet) :
      ‖∑' γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β},
          seriesTerm P j hj v y0 x β γ.1‖ ≤ C * charge β := by
    have htail := tail_norm_le P hj hroom hv hy0 hρ hW hpoly0 x hshift harg cut β
    have hdeg : ∑ t, β t ≤ matchSet.sup (fun γ => ∑ t, γ t) :=
      Finset.le_sup (f := fun γ => ∑ t, γ t) hβ
    have hpow0 : (W / ρ) ^ (∑ t, β t) ≤ (W / ρ) ^ Nw := by
      refine pow_le_pow_right₀ hratio ?_
      dsimp only [Nw]
      exact Nat.le_succ_of_le hdeg
    have hpow1 : (W / ρ) ^ ((∑ s, β s) + 1) ≤ (W / ρ) ^ Nw := by
      refine pow_le_pow_right₀ hratio ?_
      dsimp only [Nw]
      exact Nat.add_le_add_right hdeg 1
    have hbase0 : M * (W / ρ) ^ (∑ t, β t) ≤ C := by
      dsimp only [C]
      calc
        M * (W / ρ) ^ (∑ t, β t) ≤ M * (W / ρ) ^ Nw :=
          mul_le_mul_of_nonneg_left hpow0 hM0
        _ ≤ Cst * (M * (W / ρ) ^ Nw) :=
          le_mul_of_one_le_left (mul_nonneg hM0 (pow_nonneg hratio0 _)) hCst1
        _ = Cst * M * (W / ρ) ^ Nw := by ring
    have hbase1 : M * (W / ρ) ^ ((∑ s, β s) + 1) * Cst ≤ C := by
      dsimp only [C]
      calc
        M * (W / ρ) ^ ((∑ s, β s) + 1) * Cst =
            Cst * (M * (W / ρ) ^ ((∑ s, β s) + 1)) := by ring
        _ ≤ Cst * (M * (W / ρ) ^ Nw) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow1 hM0) hCst0
        _ = Cst * M * (W / ρ) ^ Nw := by ring
    let charge0 : ℝ := if cut ≤ P.nodeExponent j hj β then
      ‖Complex.exp (-(P.nodeExponent j hj β : ℂ) * flagScales E x ⟨j, hj⟩)‖ else 0
    let charge1 : ℝ := ∑ t, if P.Current j t then
      ‖Complex.exp (-(P.nodeExponent j hj
          (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℂ) *
        flagScales E x ⟨j, hj⟩)‖ else 0
    have hif : (if cut ≤ P.nodeExponent j hj β then
          M * (W / ρ) ^ (∑ t, β t) *
            ‖Complex.exp (-((P.nodeExponent j hj β : ℝ) : ℂ) *
              flagScales E x ⟨j, hj⟩)‖
        else 0) ≤ C * charge0 := by
      by_cases hcut : cut ≤ P.nodeExponent j hj β
      · rw [if_pos hcut]
        dsimp only [charge0]
        rw [if_pos hcut]
        exact mul_le_mul_of_nonneg_right hbase0 (norm_nonneg _)
      · rw [if_neg hcut]
        dsimp only [charge0]
        rw [if_neg hcut, mul_zero]
    have hsumle : (∑ t, if P.Current j t then
          M * (W / ρ) ^ ((∑ s, β s) + 1) * (4 / 3 : ℝ) ^ P.count *
            ‖Complex.exp (-((P.nodeExponent j hj
                (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℝ) : ℂ) *
              flagScales E x ⟨j, hj⟩)‖
        else 0) ≤ C * charge1 := by
      have hscaled : (∑ t, if P.Current j t then
            M * (W / ρ) ^ ((∑ s, β s) + 1) * (4 / 3 : ℝ) ^ P.count *
              ‖Complex.exp (-((P.nodeExponent j hj
                  (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℝ) : ℂ) *
                flagScales E x ⟨j, hj⟩)‖
          else 0) =
          ∑ t, if P.Current j t then
            (M * (W / ρ) ^ ((∑ s, β s) + 1) * Cst) *
              ‖Complex.exp (-(P.nodeExponent j hj
                  (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℂ) *
                flagScales E x ⟨j, hj⟩)‖
          else 0 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : P.Current j t
        · rw [if_pos ht]
        · rw [if_neg ht]
      have hfac : (∑ t, if P.Current j t then
            (M * (W / ρ) ^ ((∑ s, β s) + 1) * Cst) *
              ‖Complex.exp (-(P.nodeExponent j hj
                  (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℂ) *
                flagScales E x ⟨j, hj⟩)‖
          else 0) =
          (M * (W / ρ) ^ ((∑ s, β s) + 1) * Cst) * charge1 := by
        dsimp only [charge1]
        have hpull : ∀ t, (if P.Current j t then
              (M * (W / ρ) ^ ((∑ s, β s) + 1) * Cst) *
                ‖Complex.exp (-(P.nodeExponent j hj
                    (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℂ) *
                  flagScales E x ⟨j, hj⟩)‖
            else 0) =
            (M * (W / ρ) ^ ((∑ s, β s) + 1) * Cst) *
              (if P.Current j t then
                ‖Complex.exp (-(P.nodeExponent j hj
                    (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℂ) *
                  flagScales E x ⟨j, hj⟩)‖
              else 0) := by
          intro t
          by_cases ht : P.Current j t
          · rw [if_pos ht, if_pos ht]
          · rw [if_neg ht, if_neg ht]
            exact (mul_zero _).symm
        rw [Finset.sum_congr rfl (fun t _ => hpull t), ← Finset.mul_sum]
      rw [hscaled, hfac]
      have hcharge1 : 0 ≤ charge1 := by
        dsimp only [charge1]
        refine Finset.sum_nonneg fun t _ => ?_
        by_cases ht : P.Current j t
        · rw [if_pos ht]
          exact norm_nonneg _
        · rw [if_neg ht]
      exact mul_le_mul_of_nonneg_right hbase1 hcharge1
    calc
      ‖∑' γ : {γ : Fin P.count → ℕ // γ ∉ currentKept P j hj cut β},
          seriesTerm P j hj v y0 x β γ.1‖ ≤
          (if cut ≤ P.nodeExponent j hj β then
              M * (W / ρ) ^ (∑ t, β t) *
                ‖Complex.exp (-((P.nodeExponent j hj β : ℝ) : ℂ) *
                  flagScales E x ⟨j, hj⟩)‖
            else 0) +
            ∑ t, if P.Current j t then
              M * (W / ρ) ^ ((∑ s, β s) + 1) * (4 / 3 : ℝ) ^ P.count *
                ‖Complex.exp (-((P.nodeExponent j hj
                    (β + (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) : ℝ) : ℂ) *
                  flagScales E x ⟨j, hj⟩)‖
            else 0 := htail
      _ ≤ C * charge0 + C * charge1 := add_le_add hif hsumle
      _ = C * (charge0 + charge1) := by ring
      _ = C * charge β := by
        dsimp only [charge]
  have hcharge : ∑ β ∈ matchSet, charge β ≤
      ∑ p ∈ P.droppedPairs j hj α cut 0,
        ‖Complex.exp (-(P.nodeExponent j hj (p.1 + p.2) : ℂ) *
          flagScales E x ⟨j, hj⟩)‖ := by
    simpa only [charge, matchSet] using charge_sum_le_dropped P hj α cut x
  calc
    ‖Q.extract j hj.le α x -
          ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
            Q.extract (j + 1) hj (Fin.snoc α a) x‖ ≤
        ∑ β ∈ matchSet, ‖∑' γ : {γ : Fin P.count → ℕ //
            γ ∉ currentKept P j hj cut β}, seriesTerm P j hj v y0 x β γ.1‖ := by
      rw [hdiff]
      exact norm_sum_le _ _
    _ ≤ ∑ β ∈ matchSet, C * charge β :=
      Finset.sum_le_sum fun β hβ => hβle β hβ
    _ = C * ∑ β ∈ matchSet, charge β := by rw [← Finset.mul_sum]
    _ ≤ C * ∑ p ∈ P.droppedPairs j hj α cut 0,
          ‖Complex.exp (-(P.nodeExponent j hj (p.1 + p.2) : ℂ) *
            flagScales E x ⟨j, hj⟩)‖ :=
      mul_le_mul_of_nonneg_left hcharge hC0
    _ = Cst * M * (W / ρ) ^ Nw *
          ∑ p ∈ P.droppedPairs j hj α cut 0,
            ‖Complex.exp (-(P.nodeExponent j hj (p.1 + p.2) : ℂ) *
              flagScales E x ⟨j, hj⟩)‖ := by
      dsimp only [C]

end Hilbert16.OneRateLayers
