import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallFalseValueBound
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallMotionInverseUnitMotion
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallMotionLateMotion
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallMotionShiftedMotion
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallRatioMotion
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallRetirementAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallRetirementDefs
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallRetirementHeadBound
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallRetirementSplit
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallRetirementTailCoeff
import Hilbert16.MixedLayers.Weighted.Pending.BinTransitionShared
import Hilbert16.MixedLayers.Weighted.Pending.ExtractTransitionRooms
import Hilbert16.MixedLayers.Weighted.Pending.SmallExtractSmall
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleInverseFirst
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallTaylorOff
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.PrefixValueSmooth
import Hilbert16.Retest.PrefixSupport
/-!
# Fixed-degree transition tails on the bin domains of the small-damping charts

The auxiliary lemmas on flag presentations repeat those of `FastBinTransitionEstimate.lean`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination
open scoped Topology
open Hilbert16.AdditivePrimitives
open scoped ContDiff

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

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

open Classical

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

/-- The power `N + 1` of one current slot is a Taylor-remainder dropped pair of degree `N`. -/
private theorem dropped_pow_basis_mem (P : FlagPresentation E) {j : ℕ} (hj : j < m)
    (α : Space j) (cut : ℝ) (N : ℕ) {β : Fin P.count → ℕ} (hβ : P.Matches j hj.le α β)
    {t : Fin P.count} (ht : P.Current j t) :
    (β, (N + 1) • (Pi.single t (1 : ℕ) : Fin P.count → ℕ)) ∈ P.droppedPairs j hj α cut N := by
  classical
  have hγ : (N + 1) • (Pi.single t (1 : ℕ) : Fin P.count → ℕ) =
      fun s => if s = t then N + 1 else 0 := by
    funext s
    by_cases hs : s = t
    · subst hs
      simp [Pi.smul_apply, Pi.single_eq_same]
    · simp [hs, Pi.smul_apply, Pi.single_eq_of_ne hs]
  rw [hγ]
  unfold FlagPresentation.droppedPairs
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact (Set.Finite.mem_toFinset (P.matches_finite j hj.le α)).mpr hβ
  · refine Fintype.mem_piFinset.mpr fun s => ?_
    by_cases hs : s = t
    · simp [hs, Finset.mem_range]
    · simp [hs, Finset.mem_range]
  · refine ⟨?_, ?_, Or.inl ?_⟩
    · intro s hs
      by_cases hst : s = t
      · subst hst
        exact ht
      · exact absurd (by simp [hst]) hs
    · have hsum : (∑ i, if i = t then N + 1 else 0) = N + 1 := by
        rw [Finset.sum_eq_single t]
        · simp
        · intro s _ hs
          simp [hs]
        · intro htu
          exact absurd (Finset.mem_univ t) htu
      simpa using hsum
    · have hsum : (∑ i, if i = t then N + 1 else 0) = N + 1 := by
        rw [Finset.sum_eq_single t]
        · simp
        · intro s _ hs
          simp [hs]
        · intro htu
          exact absurd (Finset.mem_univ t) htu
      simpa using hsum

/-- Membership in the finite matching set is matching. -/
private theorem matches_mem_iff (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m)
    (α : Space j) (β : Fin P.count → ℕ) :
    β ∈ (P.matches_finite' j hj α).toFinset ↔ P.Matches j hj α β :=
  Set.Finite.mem_toFinset (P.matches_finite' j hj α)


end Hilbert16.OneRateLayers

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Tangential derivatives agree for maps that agree on a coordinate hyperplane. -/
private theorem coordDeriv_eq_on_hyperplane {p : ℕ} {f g : ComplexSpace p → ℂ}
    {U : Set (ComplexSpace p)} (hU : IsOpen U) {i dir : Fin p} {c0 : ℂ} {x : ComplexSpace p}
    (hx : x ∈ U) (hxc : x i = c0) (hdir : dir ≠ i)
    (hfg : ∀ y ∈ U, y i = c0 → f y = g y)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    _root_.Hilbert16.AdditivePrimitives.coordDeriv dir f x =
      _root_.Hilbert16.AdditivePrimitives.coordDeriv dir g x := by
  let v : ComplexSpace p := Pi.single dir (1 : ℂ)
  let line : ℂ → ComplexSpace p := fun t => x + t • v
  have hline0 : line 0 = x := by simp [line]
  have hline_cont : Continuous line :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hstay : ∀ t : ℂ, line t i = c0 := by
    intro t
    simp only [line, v, Pi.add_apply, Pi.smul_apply]
    rw [Pi.single_eq_of_ne hdir.symm]
    simp [hxc, smul_zero, add_zero]
  have hagree : (fun t => f (line t)) =ᶠ[𝓝 (0 : ℂ)] fun t => g (line t) := by
    have hpre : line ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
      hline_cont.continuousAt.preimage_mem_nhds (by simpa [hline0] using hU.mem_nhds hx)
    filter_upwards [hpre] with t ht
    exact hfg (line t) ht (hstay t)
  have hf0 : DifferentiableAt ℂ f (x + (0 : ℂ) • v) := by simpa using hf
  have hg0 : DifferentiableAt ℂ g (x + (0 : ℂ) • v) := by simpa using hg
  have hderivF :=
    polydiscTaylor_deriv_affine_comp (n := p) (G := f) (x := x) (v := v) (z := (0 : ℂ)) hf0
  have hderivG :=
    polydiscTaylor_deriv_affine_comp (n := p) (G := g) (x := x) (v := v) (z := (0 : ℂ)) hg0
  have hEq : deriv (fun t => f (line t)) (0 : ℂ) = deriv (fun t => g (line t)) 0 :=
    hagree.deriv_eq
  rw [_root_.Hilbert16.AdditivePrimitives.coordDeriv,
    _root_.Hilbert16.AdditivePrimitives.coordDeriv]
  have hF0 : deriv (fun ζ : ℂ => f (x + ζ • v)) 0 = fderiv ℂ f x v := by
    simpa [zero_smul, add_zero] using hderivF
  have hG0 : deriv (fun ζ : ℂ => g (x + ζ • v)) 0 = fderiv ℂ g x v := by
    simpa [zero_smul, add_zero] using hderivG
  have hlineF : deriv (fun t : ℂ => f (line t)) 0 = deriv (fun ζ : ℂ => f (x + ζ • v)) 0 := by
    congr 1
  have hlineG : deriv (fun t : ℂ => g (line t)) 0 = deriv (fun ζ : ℂ => g (x + ζ • v)) 0 := by
    congr 1
  calc fderiv ℂ f x v
      = deriv (fun ζ : ℂ => f (x + ζ • v)) 0 := hF0.symm
    _ = deriv (fun t : ℂ => f (line t)) 0 := hlineF.symm
    _ = deriv (fun t : ℂ => g (line t)) 0 := hEq
    _ = deriv (fun ζ : ℂ => g (x + ζ • v)) 0 := hlineG
    _ = fderiv ℂ g x v := hG0

/-- Profile jets that avoid one coordinate agree on the hyperplane where that coordinate is fixed. -/
private theorem complexProfileJet_eq_on_hyperplane {p : ℕ} {f g : ComplexSpace p → ℂ}
    {U : Set (ComplexSpace p)} (hU : IsOpen U) (i : Fin p) {c0 : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hfg : ∀ y ∈ U, y i = c0 → f y = g y) :
    ∀ word : List (Fin p), i ∉ word → ∀ x ∈ U, x i = c0 →
      complexProfileJet word f x = complexProfileJet word g x := by
  intro word
  induction word with
  | nil =>
      intro _ x hx hxc
      exact hfg x hx hxc
  | cons dir rest ih =>
      intro hmem x hx hxc
      have hdir : dir ≠ i := by
        intro h
        exact hmem (by simp [h])
      have hrest : i ∉ rest := by
        intro h
        exact hmem (by simp [h])
      have hF : AnalyticOnNhd ℂ (complexProfileJet rest f) U :=
        _root_.Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf rest
      have hG : AnalyticOnNhd ℂ (complexProfileJet rest g) U :=
        _root_.Hilbert16.AdditivePrimitives.analyticOnNhd_jet hg rest
      have hagree : ∀ y ∈ U, y i = c0 →
          complexProfileJet rest f y = complexProfileJet rest g y :=
        fun y hy hyc => ih hrest y hy hyc
      rw [_root_.Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        _root_.Hilbert16.AdditivePrimitives.complexProfileJet_cons]
      exact coordDeriv_eq_on_hyperplane hU hx hxc hdir hagree
        (hF x hx).differentiableAt (hG x hx).differentiableAt

/-- Replacing one coordinate by a constant is continuous. -/
private theorem fast_coord_update_continuous {p n : ℕ} (i : Fin p) (c0 : ℂ) :
    Continuous (fun z : (Fin p → ℂ) × ComplexSpace n => (Function.update z.1 i c0, z.2)) := by
  refine Continuous.prodMk ?_ continuous_snd
  refine continuous_pi fun t => ?_
  by_cases ht : t = i
  · rw [ht]
    have hfun : (fun z : (Fin p → ℂ) × ComplexSpace n => Function.update z.1 i c0 i) =
        fun _ => c0 := by
      funext z
      exact Function.update_self i c0 z.1
    rw [hfun]
    exact continuous_const
  · have hfun : (fun z : (Fin p → ℂ) × ComplexSpace n => Function.update z.1 i c0 t) =
        fun z => z.1 t := by
      funext z
      exact Function.update_of_ne ht c0 z.1
    rw [hfun]
    exact (continuous_apply t).comp continuous_fst

/-- Replacing one coordinate by a constant is analytic. -/
private theorem fast_coord_update_analytic {p : ℕ} (i : Fin p) (c0 : ℂ) :
    AnalyticOnNhd ℂ (fun X : ComplexSpace p => Function.update X i c0) Set.univ := by
  rw [analyticOnNhd_pi_iff]
  intro t
  by_cases ht : t = i
  · rw [ht]
    have hfun : (fun X : ComplexSpace p => Function.update X i c0 i) = fun _ => c0 := by
      funext X
      exact Function.update_self i c0 X
    rw [hfun]
    exact analyticOnNhd_const
  · have hfun : (fun X : ComplexSpace p => Function.update X i c0 t) = fun X => X t := by
      funext X
      exact Function.update_of_ne ht c0 X
    rw [hfun]
    refine AnalyticOnNhd.congr isOpen_univ
      ((ContinuousLinearMap.proj t : (Fin p → ℂ) →L[ℂ] ℂ).analyticOnNhd Set.univ) ?_
    intro X _
    exact ContinuousLinearMap.proj_apply t X

/-- Freezing a coordinate that a multi-index does not differentiate leaves the Taylor coefficient unchanged. -/
private theorem smallTaylorCoeff_freeze_coord {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (i : Fin p) (c0 : ℂ) {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room)
    (hyc : y.1 i = c0) (β : Fin p → ℕ) (hβ : β i = 0) :
    smallTaylorCoeff (fun z => v (Function.update z.1 i c0, z.2)) y β =
      smallTaylorCoeff v y β := by
  classical
  let G : (Fin p → ℂ) × ComplexSpace n → ℂ := fun z => v (Function.update z.1 i c0, z.2)
  let roomG : Set ((Fin p → ℂ) × ComplexSpace n) :=
    {z | (Function.update z.1 i c0, z.2) ∈ room}
  have hclamp_cont : Continuous (fun z : (Fin p → ℂ) × ComplexSpace n =>
      (Function.update z.1 i c0, z.2)) :=
    fast_coord_update_continuous i c0
  have hroomG : IsOpen roomG := hroom.preimage hclamp_cont
  have hfreeze : AnalyticOnNhd ℂ (fun X : ComplexSpace p => Function.update X i c0) Set.univ :=
    fast_coord_update_analytic i c0
  have hG : AnalyticOnNhd ℂ G roomG := by
    intro z hz
    have hclampAt : AnalyticAt ℂ (fun w : (Fin p → ℂ) × ComplexSpace n =>
        (Function.update w.1 i c0, w.2)) z :=
      AnalyticAt.prod
        (AnalyticAt.comp_of_eq (hfreeze z.1 (Set.mem_univ _)) analyticAt_fst rfl)
        analyticAt_snd
    exact AnalyticAt.comp_of_eq (hv _ hz) hclampAt rfl
  have hyG : y ∈ roomG := by
    have hupd : Function.update y.1 i c0 = y.1 := by
      rw [← hyc]
      exact Function.update_eq_self i y.1
    simpa [roomG, hupd] using hy
  let U : Set (ComplexSpace p) :=
    {X | (X, y.2) ∈ room ∧ (Function.update X i c0, y.2) ∈ room}
  have hU : IsOpen U := by
    have h1 : IsOpen {X : ComplexSpace p | (X, y.2) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have h2 : IsOpen {X : ComplexSpace p | (Function.update X i c0, y.2) ∈ room} :=
      hroom.preimage ((hclamp_cont.comp (Continuous.prodMk continuous_id continuous_const)))
    simpa [U, Set.setOf_and] using h1.inter h2
  have hy1 : y.1 ∈ U := by
    refine ⟨?_, ?_⟩
    · simpa using hy
    · simpa [roomG] using hyG
  have hfS : AnalyticOnNhd ℂ (fun X : ComplexSpace p => v (X, y.2)) U := by
    intro X hX
    exact (hv (X, y.2) hX.1).comp₂ analyticAt_id analyticAt_const
  have hgS : AnalyticOnNhd ℂ (fun X : ComplexSpace p => v (Function.update X i c0, y.2)) U := by
    intro X hX
    exact (hv _ hX.2).comp₂ (hfreeze X (Set.mem_univ _)) analyticAt_const
  have hword : i ∉ multiIndexList β := by
    rw [← List.count_eq_zero, multiIndexList_count]
    exact hβ
  have hjet := complexProfileJet_eq_on_hyperplane hU i hfS hgS
    (fun X hX hXc => by
      have hupd : Function.update X i c0 = X := by
        rw [← hXc]
        exact Function.update_eq_self i X
      simp [hupd])
    (multiIndexList β) hword y.1 hy1 hyc
  rw [smallTaylorCoeff_eq_slice_jet hroom hv hy β,
    smallTaylorCoeff_eq_slice_jet hroomG hG hyG β, hjet]

/-- Freezing one late coordinate does not change the extraction. -/
private theorem fast_extract_freeze {E : FlagChartExtension D} (P : FlagPresentation E)
    {wide : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hwide : IsOpen wide)
    {v : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v wide)
    (i : Fin P.count) (c0 : ℂ)
    {roomG : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hroomG : IsOpen roomG)
    (hG : AnalyticOnNhd ℂ (fun z => v (Function.update z.1 i c0, z.2)) roomG)
    {roomV : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hroomV : IsOpen roomV)
    (hv' : AnalyticOnNhd ℂ v roomV)
    (l : ℕ) (hl : l ≤ m) (α' : Space l) (x : ComplexSpace (n + k))
    (hnot : ¬ P.Early l i) (hc : (P.pointAt l x).1 i = c0)
    (hpt : P.pointAt l x ∈ wide) :
    (P.withRoomValue roomV hroomV v hv').extract l hl α' x =
      (P.withRoomValue roomG hroomG (fun z => v (Function.update z.1 i c0, z.2)) hG).extract
        l hl α' x := by
  classical
  let Qv := P.withRoomValue roomV hroomV v hv'
  let Qg := P.withRoomValue roomG hroomG (fun z => v (Function.update z.1 i c0, z.2)) hG
  have hfinV : (Qv.matches_finite' l hl α').toFinset =
      (P.matches_finite' l hl α').toFinset := by
    dsimp [Qv]
    rfl
  have hfinG : (Qg.matches_finite' l hl α').toFinset =
      (P.matches_finite' l hl α').toFinset := by
    dsimp [Qg]
    rfl
  rw [Qv.extract_eq_sum' l hl α' x, Qg.extract_eq_sum' l hl α' x, hfinV, hfinG]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hM : P.Matches l hl α' β := (matches_mem_iff P l hl α' β).mp hβ
  have hβ0 : β i = 0 := hM.1 i hnot
  rw [FlagPresentation.withRoomValue_value P roomV hroomV v hv',
    FlagPresentation.withRoomValue_pointAt P roomV hroomV v hv',
    FlagPresentation.withRoomValue_shifted P roomV hroomV v hv',
    FlagPresentation.withRoomValue_value P roomG hroomG _ hG,
    FlagPresentation.withRoomValue_pointAt P roomG hroomG _ hG,
    FlagPresentation.withRoomValue_shifted P roomG hroomG _ hG]
  congr 1
  exact (smallTaylorCoeff_freeze_coord hwide hv i c0 hpt hc β hβ0).symm

/-- The least current node exponent is at most each current coordinate. -/
private theorem fast_currentExponentMin_le {E : FlagChartExtension D} (P : FlagPresentation E)
    {j : ℕ} (hj : j < m) {t : Fin P.count} (ht : P.Current j t) :
    P.currentExponentMin j hj ≤ P.exponent t ⟨j, hj⟩ := by
  classical
  have hmem : t ∈ Finset.univ.filter (P.Current j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
  have hne : (Finset.univ.filter (P.Current j)).Nonempty := ⟨t, hmem⟩
  unfold FlagPresentation.currentExponentMin
  rw [dite_eq_left hne]
  exact (Finset.inf'_le_iff hne).mpr ⟨t, hmem, le_rfl⟩

/-- The least current node exponent is positive. -/
private theorem fast_currentExponentMin_pos {E : FlagChartExtension D} (P : FlagPresentation E)
    {j : ℕ} (hj : j < m) : 0 < P.currentExponentMin j hj := by
  classical
  unfold FlagPresentation.currentExponentMin
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter (P.Current j)) with hempty | hne
  · rw [dite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr hempty)]
    norm_num
  · rw [dite_eq_left hne]
    obtain ⟨t, ht, heq⟩ :=
      Finset.exists_mem_eq_inf' hne (fun t => P.exponent t ⟨j, hj⟩)
    rw [heq]
    exact P.current_exponent_pos hj (Finset.mem_filter.mp ht).2

/-- Each matched node exponent is absorbed by the summed bound. -/
private theorem fast_matchExponentBound_ge {E : FlagChartExtension D} (P : FlagPresentation E)
    {j : ℕ} (hj : j < m) (α : Space j) {β : Fin P.count → ℕ}
    (hβ : P.Matches j hj.le α β) :
    |P.nodeExponent j hj β| ≤ P.matchExponentBound j hj α := by
  classical
  let s := (P.matches_finite j hj.le α).toFinset
  have hmem : β ∈ s := (Set.Finite.mem_toFinset (P.matches_finite j hj.le α)).mpr hβ
  unfold FlagPresentation.matchExponentBound
  have hrest : 0 ≤ ∑ γ ∈ s.erase β, |P.nodeExponent j hj γ| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc |P.nodeExponent j hj β|
      ≤ |P.nodeExponent j hj β| + ∑ γ ∈ s.erase β, |P.nodeExponent j hj γ| := by
        linarith
    _ = ∑ γ ∈ s, |P.nodeExponent j hj γ| :=
        Finset.add_sum_erase _ (fun γ => |P.nodeExponent j hj γ|) hmem

/-- A retained child at band `j + 1` uses each current slot at most `transitionDegree` times. -/
private theorem fast_retained_slot_degree_le {E : FlagChartExtension D} (P : FlagPresentation E)
    {j : ℕ} (hj : j < m) (α : Space j) (cut : ℝ) {a : ℝ} {β' : Fin P.count → ℕ}
    {t : Fin P.count} (hM : P.Matches (j + 1) hj (Fin.snoc α a) β') (ha : a < cut)
    (ht : P.Current j t) : β' t ≤ P.transitionDegree j hj α cut := by
  classical
  obtain ⟨β, γ, hβ, hγ, rfl, hnode⟩ := (P.matches_succ_iff hj α a β').mp hM
  have hβt : β t = 0 := hβ.1 t (P.not_early_of_current j t ht)
  have hdeg : γ t = (β + γ) t := by simp [Pi.add_apply, hβt]
  have hγnode : P.nodeExponent j hj γ = a - P.nodeExponent j hj β := by
    rw [eq_sub_iff_add_eq, add_comm, ← P.nodeExponent_add j hj β γ]
    exact hnode
  have hE := fast_matchExponentBound_ge P hj α hβ
  have hstrict : P.nodeExponent j hj γ < cut + P.matchExponentBound j hj α := by
    rw [hγnode]
    have hstep1 : a - P.nodeExponent j hj β < cut - P.nodeExponent j hj β :=
      sub_lt_sub_right ha _
    have hstep2 : cut - P.nodeExponent j hj β ≤ cut + |P.nodeExponent j hj β| := by
      rw [sub_eq_add_neg]
      exact add_le_add_right (neg_le_abs _) cut
    have hstep3 : cut + |P.nodeExponent j hj β| ≤ cut + P.matchExponentBound j hj α :=
      add_le_add_right hE cut
    exact lt_of_lt_of_le (lt_of_lt_of_le hstep1 hstep2) hstep3
  by_cases hzero : γ t = 0
  · rw [← hdeg, hzero]
    exact Nat.zero_le _
  · have hνmin : 0 < P.currentExponentMin j hj := fast_currentExponentMin_pos P hj
    have hνle : P.currentExponentMin j hj ≤ P.exponent t ⟨j, hj⟩ :=
      fast_currentExponentMin_le P hj ht
    have hsingle : (γ t : ℝ) * P.exponent t ⟨j, hj⟩ ≤ P.nodeExponent j hj γ := by
      unfold FlagPresentation.nodeExponent
      have hnn : ∀ s, 0 ≤ (γ s : ℝ) * P.exponent s ⟨j, hj⟩ := by
        intro s
        by_cases hs : P.Current j s
        · exact mul_nonneg (Nat.cast_nonneg _) (P.current_exponent_pos hj hs).le
        · rw [hγ s hs, Nat.cast_zero, zero_mul]
      have hrest : 0 ≤ ∑ s ∈ Finset.univ.erase t, (γ s : ℝ) * P.exponent s ⟨j, hj⟩ :=
        Finset.sum_nonneg fun s _ => hnn s
      calc (γ t : ℝ) * P.exponent t ⟨j, hj⟩
          ≤ (γ t : ℝ) * P.exponent t ⟨j, hj⟩ +
              ∑ s ∈ Finset.univ.erase t, (γ s : ℝ) * P.exponent s ⟨j, hj⟩ := by
            linarith
        _ = ∑ s, (γ s : ℝ) * P.exponent s ⟨j, hj⟩ :=
            Finset.add_sum_erase Finset.univ
              (fun s => (γ s : ℝ) * P.exponent s ⟨j, hj⟩) (Finset.mem_univ t)
    have hprod : (γ t : ℝ) * P.currentExponentMin j hj <
        cut + P.matchExponentBound j hj α := by
      calc (γ t : ℝ) * P.currentExponentMin j hj
          ≤ (γ t : ℝ) * P.exponent t ⟨j, hj⟩ :=
            mul_le_mul_of_nonneg_left hνle (Nat.cast_nonneg _)
        _ ≤ P.nodeExponent j hj γ := hsingle
        _ < cut + P.matchExponentBound j hj α := hstrict
    have hdiv : (γ t : ℝ) <
        (cut + P.matchExponentBound j hj α) / P.currentExponentMin j hj :=
      (lt_div_iff₀ hνmin).mpr hprod
    have hlt : γ t < P.transitionDegree j hj α cut := Nat.lt_ceil.mpr hdiv
    rw [← hdeg]
    exact Nat.le_of_lt hlt

/-- A derivative of order below the vanishing order of `t ^ k` is zero at the origin. -/
private theorem iteratedDeriv_pow_mul_zero {k m : ℕ} (hm : m < k) {ψ : ℂ → ℂ}
    (hψ : ContDiffAt ℂ m ψ 0) :
    iteratedDeriv m (fun t => t ^ k * ψ t) 0 = 0 := by
  have hpow : ContDiffAt ℂ m (fun t : ℂ => t ^ k) 0 :=
    ((contDiff_id (n := m)).pow k).contDiffAt
  rw [iteratedDeriv_fun_mul (f := fun t : ℂ => t ^ k) (g := ψ) hpow hψ]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i < k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt hm
  have hpow0 : iteratedDeriv i (fun t : ℂ => t ^ k) 0 = 0 := by
    rw [iteratedDeriv_fun_pow_zero]
    simp [ne_of_lt hi']
  simp [hpow0]

/-- Deleting one index and restoring its copies does not change the multiset of a word. -/
private theorem list_perm_ne_append_replicate {α : Type*} [DecidableEq α] (i : α) (w : List α) :
    List.Perm w (w.filter (fun a => decide (a ≠ i)) ++ List.replicate (w.count i) i) := by
  induction w with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a = i
    · rw [ha]
      have hneg : ¬ decide (i ≠ i) := by simp
      rw [List.filter_cons_of_neg (p := fun b => decide (b ≠ i)) hneg,
        List.count_cons_self, List.replicate_succ]
      exact List.perm_cons_append_cons i ih
    · have hpos : decide (a ≠ i) = true := decide_eq_true ha
      rw [List.filter_cons_of_pos (p := fun b => decide (b ≠ i)) hpos,
        List.count_cons_of_ne (b := a) (a := i) ha]
      simpa [List.cons_append] using List.Perm.cons a ih

/-- Jets that avoid a coordinate vanish on the hyperplane where a function vanishes. -/
private theorem complexProfileJet_zero_of_coord {p : ℕ} {U : Set (ComplexSpace p)} (hU : IsOpen U)
    {f : ComplexSpace p → ℂ} (hf : AnalyticOnNhd ℂ f U) (i : Fin p)
    (hf0 : ∀ y ∈ U, y i = 0 → f y = 0) (word : List (Fin p)) (hword : i ∉ word)
    {x : ComplexSpace p} (hx : x ∈ U) (hxi : x i = 0) :
    complexProfileJet word f x = 0 := by
  induction word generalizing x with
  | nil =>
      simpa [complexProfileJet] using hf0 x hx hxi
  | cons dir rest ih =>
      have hdir : dir ≠ i := by
        intro h
        exact hword (by simpa [h] using List.mem_cons_self dir rest)
      have hrest : i ∉ rest := fun h => hword (List.mem_cons_of_mem _ h)
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        Hilbert16.AdditivePrimitives.coordDeriv]
      let line : ℂ → ComplexSpace p := fun t => x + t • Pi.single dir (1 : ℂ)
      have hstay : ∀ t, line t i = 0 := by
        intro t
        simp only [line, Pi.add_apply, Pi.smul_apply]
        rw [Pi.single_eq_of_ne hdir.symm]
        simp [hxi]
      have hpre : line ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
          (by simpa [line, zero_smul, add_zero] using hU.mem_nhds hx)
      have hvanish : (fun t => complexProfileJet rest f (line t)) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
        filter_upwards [hpre] with t ht
        exact ih hrest ht (hstay t)
      have hderiv0 : deriv (fun t => complexProfileJet rest f (line t)) 0 = 0 := by
        rw [hvanish.deriv_eq]
        simp
      have hdiff : DifferentiableAt ℂ (complexProfileJet rest f) x :=
        (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf rest x hx).differentiableAt
      have hline := polydiscTaylor_deriv_affine_comp
        (G := complexProfileJet rest f) (x := x) (v := Pi.single dir (1 : ℂ)) (z := (0 : ℂ))
        (by simpa [zero_smul, add_zero] using hdiff)
      have hderiv_eq : fderiv ℂ (complexProfileJet rest f) x (Pi.single dir (1 : ℂ)) =
          deriv (fun t => complexProfileJet rest f (line t)) 0 := by
        simpa [line, zero_smul, add_zero] using hline.symm
      exact hderiv_eq.trans hderiv0

/-- Repeated derivatives in one coordinate of a positive power of that coordinate vanish at zero. -/
private theorem complexProfileJet_replicate_pow_zero {p : ℕ} {U : Set (ComplexSpace p)}
    (hU : IsOpen U) {g : ComplexSpace p → ℂ} (hg : AnalyticOnNhd ℂ g U) (i : Fin p)
    (k m : ℕ) (hm : m < k) {x : ComplexSpace p} (hx : x ∈ U) (hxi : x i = 0) :
    complexProfileJet (List.replicate m i) (fun y => y i ^ k * g y) x = 0 := by
  have hcoord : AnalyticOnNhd ℂ (fun y : ComplexSpace p => y i) U := by
    refine AnalyticOnNhd.congr hU
      (((ContinuousLinearMap.proj i).analyticOnNhd Set.univ).mono (subset_univ _)) ?_
    intro y _
    exact ContinuousLinearMap.proj_apply i y
  have hpow : AnalyticOnNhd ℂ (fun y => (y i) ^ k) U := by
    refine AnalyticOnNhd.congr hU (hcoord.pow k) ?_
    intro y _
    simp [Pi.pow_apply]
  have hf : AnalyticOnNhd ℂ (fun y => y i ^ k * g y) U := hpow.mul hg
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let e : ComplexSpace p := Pi.single i (1 : ℂ)
  have hline : ∀ z ∈ Metric.ball (0 : ℂ) r, x + z • e ∈ U := by
    intro z hz
    apply hsub
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖e‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      by_cases hj : j = i
      · simp [e, hj]
      · simp [e, Pi.single_eq_of_ne hj]
    have hsubx : (x + z • e) - x = z • e := by
      simp
    calc ‖(x + z • e) - x‖
        = ‖z • e‖ := by rw [hsubx]
      _ ≤ ‖z‖ * ‖e‖ := norm_smul_le _ _
      _ ≤ ‖z‖ := by
          simpa using mul_le_mul_of_nonneg_left hnorm (norm_nonneg z)
      _ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hrep := polydiscTaylor_replicate_line_deriv hf i x hline m 0 (Metric.mem_ball_self hr)
  simp only [zero_smul, add_zero] at hrep
  rw [← hrep]
  have hfun : (fun ζ : ℂ =>
        (x + ζ • (Pi.single i (1 : ℂ) : ComplexSpace p)) i ^ k *
          g (x + ζ • (Pi.single i (1 : ℂ) : ComplexSpace p))) =
      fun ζ : ℂ => ζ ^ k * g (x + ζ • (Pi.single i (1 : ℂ) : ComplexSpace p)) := by
    funext ζ
    have hcoord' : (x + ζ • (Pi.single i (1 : ℂ) : ComplexSpace p)) i = ζ := by
      simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, hxi]
    rw [hcoord']
  rw [hfun]
  have hψ : ContDiffAt ℂ m (fun ζ : ℂ => g (x + ζ • e)) 0 := by
    have haff : AnalyticAt ℂ (fun ζ : ℂ => x + ζ • e) 0 :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have hg0 : AnalyticAt ℂ g x := hg x hx
    have hy : (fun ζ : ℂ => x + ζ • e) 0 = x := by simp [e, zero_smul, add_zero]
    have hcomp := AnalyticAt.comp_of_eq (g := g) (f := fun ζ : ℂ => x + ζ • e)
      (y := x) (x := (0 : ℂ)) hg0 haff hy
    refine hcomp.contDiffAt (n := m) |>.congr_of_eventuallyEq ?_
    refine Filter.Eventually.of_forall ?_
    intro ζ
    simp [Function.comp_apply]
  exact iteratedDeriv_pow_mul_zero hm hψ

/-- A Taylor coefficient of order below a coordinate power vanishes where that coordinate is zero. -/
private theorem smallTaylorCoeff_mul_pow_coord_zero {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {G : (Fin p → ℂ) × ComplexSpace n → ℂ} (hG : AnalyticOnNhd ℂ G room)
    (i : Fin p) {k : ℕ} {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room)
    (hyi : y.1 i = 0) {β : Fin p → ℕ} (hβ : β i < k) :
    smallTaylorCoeff (fun z => z.1 i ^ k * G z) y β = 0 := by
  classical
  let f : ComplexSpace p → ℂ := fun X => X i ^ k * G (X, y.2)
  let U : Set (ComplexSpace p) := {X | (X, y.2) ∈ room}
  have hU : IsOpen U := hroom.preimage (Continuous.prodMk continuous_id continuous_const)
  have hyU : y.1 ∈ U := by simpa [U] using hy
  have hg : AnalyticOnNhd ℂ (fun X => G (X, y.2)) U := by
    intro X hX
    exact (hG (X, y.2) hX).comp₂ analyticAt_id analyticAt_const
  have hcoord : AnalyticOnNhd ℂ (fun X : ComplexSpace p => X i) U := by
    refine AnalyticOnNhd.congr hU
      (((ContinuousLinearMap.proj i).analyticOnNhd Set.univ).mono (subset_univ _)) ?_
    intro X _
    exact ContinuousLinearMap.proj_apply i X
  have hpow : AnalyticOnNhd ℂ (fun X => (X i) ^ k) U := by
    refine AnalyticOnNhd.congr hU (hcoord.pow k) ?_
    intro X _
    simp [Pi.pow_apply]
  have hf : AnalyticOnNhd ℂ f U := hpow.mul hg
  have hv : AnalyticOnNhd ℂ (fun z => z.1 i ^ k * G z) room := by
    intro z hz
    have hproj : AnalyticAt ℂ (fun X : Fin p → ℂ => X i) z.1 :=
      ((ContinuousLinearMap.proj i : (Fin p → ℂ) →L[ℂ] ℂ).analyticAt z.1)
    have hslot0 := hproj.comp (analyticAt_fst (p := z))
    have hslot : AnalyticAt ℂ (fun w : (Fin p → ℂ) × ComplexSpace n => w.1 i) z := by
      refine hslot0.congr ?_
      refine Filter.Eventually.of_forall ?_
      intro w
      simp [Function.comp_apply, ContinuousLinearMap.proj_apply]
    have hpowz0 : AnalyticAt ℂ ((fun w : (Fin p → ℂ) × ComplexSpace n => w.1 i) ^ k) z :=
      hslot.pow k
    have hpowz : AnalyticAt ℂ (fun w : (Fin p → ℂ) × ComplexSpace n => w.1 i ^ k) z := by
      refine hpowz0.congr ?_
      refine Filter.Eventually.of_forall ?_
      intro w
      simp [Pi.pow_apply]
    exact hpowz.mul (hG z hz)
  rw [smallTaylorCoeff_eq_slice_jet hroom hv hy β]
  let w := multiIndexList β
  have hcount : w.count i = β i := multiIndexList_count β i
  have hperm : List.Perm w
      (w.filter (fun a => decide (a ≠ i)) ++ List.replicate (β i) i) := by
    simpa [w, hcount] using list_perm_ne_append_replicate i w
  have hjet : complexProfileJet w f y.1 =
      complexProfileJet (w.filter (fun a => decide (a ≠ i)) ++ List.replicate (β i) i) f y.1 :=
    complexProfileJet_of_perm hU hf hperm hyU
  have happ : complexProfileJet
      (w.filter (fun a => decide (a ≠ i)) ++ List.replicate (β i) i) f y.1 =
      complexProfileJet (w.filter (fun a => decide (a ≠ i)))
        (complexProfileJet (List.replicate (β i) i) f) y.1 := by
    rw [← complexProfileJet_append]
  have havoid : i ∉ w.filter (fun a => decide (a ≠ i)) := by
    intro hmem
    exact (of_decide_eq_true (List.mem_filter.mp hmem).2) rfl
  have hF0 : ∀ X ∈ U, X i = 0 →
      complexProfileJet (List.replicate (β i) i) f X = 0 :=
    fun X hX hXi => complexProfileJet_replicate_pow_zero hU hg i k (β i) hβ hX hXi
  have houter := complexProfileJet_zero_of_coord hU
    (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf (List.replicate (β i) i)) i hF0
    (w.filter (fun a => decide (a ≠ i))) havoid hyU hyi
  have hnum : complexProfileJet w f y.1 = 0 := by
    rw [hjet, happ]
    exact houter
  have hslice : (fun X => (fun z => z.1 i ^ k * G z) (X, y.2)) = f := by
    funext X
    simp [f]
  rw [hslice]
  exact div_eq_zero_iff.mpr (Or.inl hnum)

/-- The Taylor coefficient of the zero function is zero. -/
private theorem smallTaylorCoeff_const_zero {p n : ℕ}
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun _ => (0 : ℂ)) y β = 0 := by
  unfold smallTaylorCoeff
  by_cases hzero : (multiIndexList β).length = 0
  · simp [hzero, iteratedFDeriv_zero_apply]
  · rw [iteratedFDeriv_const_of_ne hzero (0 : ℂ)]
    simp

/-- A function equal to zero has zero Taylor coefficients. -/
private theorem smallTaylorCoeff_eq_zero_of_fun {p n : ℕ}
    {f : (Fin p → ℂ) × ComplexSpace n → ℂ} (hf : f = fun _ => (0 : ℂ))
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ) :
    smallTaylorCoeff f y β = 0 := by
  rw [hf]
  exact smallTaylorCoeff_const_zero y β

/-- A coordinate power factors out of a Taylor coefficient that does not differentiate that coordinate. -/
private theorem smallTaylorCoeff_mul_pow_coord {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {G : (Fin p → ℂ) × ComplexSpace n → ℂ} (hG : AnalyticOnNhd ℂ G room)
    (i : Fin p) (k : ℕ) {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room)
    {β : Fin p → ℕ} (hβ : β i = 0) :
    smallTaylorCoeff (fun z => z.1 i ^ k * G z) y β =
      y.1 i ^ k * smallTaylorCoeff G y β := by
  classical
  let c0 : ℂ := y.1 i
  let H : (Fin p → ℂ) × ComplexSpace n → ℂ := fun z => z.1 i ^ k * G z
  have hH : AnalyticOnNhd ℂ H room := by
    intro z hz
    have hproj : AnalyticAt ℂ (fun X : Fin p → ℂ => X i) z.1 :=
      ((ContinuousLinearMap.proj i : (Fin p → ℂ) →L[ℂ] ℂ).analyticAt z.1)
    have hslot0 := hproj.comp (analyticAt_fst (p := z))
    have hslot : AnalyticAt ℂ (fun w : (Fin p → ℂ) × ComplexSpace n => w.1 i) z := by
      refine hslot0.congr ?_
      refine Filter.Eventually.of_forall ?_
      intro w
      simp [Function.comp_apply, ContinuousLinearMap.proj_apply]
    have hpowz0 : AnalyticAt ℂ ((fun w : (Fin p → ℂ) × ComplexSpace n => w.1 i) ^ k) z :=
      hslot.pow k
    have hpowz : AnalyticAt ℂ (fun w : (Fin p → ℂ) × ComplexSpace n => w.1 i ^ k) z := by
      refine hpowz0.congr ?_
      refine Filter.Eventually.of_forall ?_
      intro w
      simp [Pi.pow_apply]
    exact hpowz.mul (hG z hz)
  let sliceG : ComplexSpace p → ℂ := fun X => G (X, y.2)
  let U : Set (ComplexSpace p) := {X | (X, y.2) ∈ room}
  have hU : IsOpen U := hroom.preimage (Continuous.prodMk continuous_id continuous_const)
  have hyU : y.1 ∈ U := by simpa [U] using hy
  have hg : AnalyticOnNhd ℂ sliceG U := by
    intro X hX
    exact (hG (X, y.2) hX).comp₂ analyticAt_id analyticAt_const
  have hcoord : AnalyticOnNhd ℂ (fun X : ComplexSpace p => X i) U := by
    refine AnalyticOnNhd.congr hU
      (((ContinuousLinearMap.proj i).analyticOnNhd Set.univ).mono (subset_univ _)) ?_
    intro X _
    exact ContinuousLinearMap.proj_apply i X
  have hpow : AnalyticOnNhd ℂ (fun X => (X i) ^ k) U := by
    refine AnalyticOnNhd.congr hU (hcoord.pow k) ?_
    intro X _
    simp [Pi.pow_apply]
  have hf : AnalyticOnNhd ℂ (fun X => X i ^ k * sliceG X) U := hpow.mul hg
  have hconst : AnalyticOnNhd ℂ (fun _ : ComplexSpace p => c0 ^ k) U := analyticOnNhd_const
  have hscaled : AnalyticOnNhd ℂ (fun X => c0 ^ k * sliceG X) U := by
    refine (hconst.mul hg).congr hU ?_
    intro X _
    rfl
  have hagree : ∀ X ∈ U, X i = c0 →
      (fun X => X i ^ k * sliceG X) X = (fun X => c0 ^ k * sliceG X) X := by
    intro X _ hXi
    simp [hXi]
  have hword : i ∉ multiIndexList β := by
    rw [← List.count_eq_zero, multiIndexList_count]
    exact hβ
  have hjet := complexProfileJet_eq_on_hyperplane hU i hf hscaled hagree
    (multiIndexList β) hword y.1 hyU (show y.1 i = c0 from rfl)
  have hmul :=
    _root_.Hilbert16.AdditivePrimitives.complexProfileJet_const_mul hU hg (c0 ^ k)
      (multiIndexList β) y.1 hyU
  have hsliceH : (fun X => H (X, y.2)) = fun X => X i ^ k * sliceG X := by
    funext X
    rfl
  have hsliceG : (fun X => G (X, y.2)) = sliceG := rfl
  rw [smallTaylorCoeff_eq_slice_jet hroom hH hy β, hsliceH, hjet, hmul, mul_div_assoc,
    smallTaylorCoeff_eq_slice_jet hroom hG hy β, hsliceG]

/-- A power of an early coordinate, below every matching degree, does not contribute to the extraction. -/
private theorem extract_mul_pow_early_zero {E : FlagChartExtension D} (P : FlagPresentation E)
    {room : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {G : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hG : AnalyticOnNhd ℂ G room)
    (i : Fin P.count) (r : ℕ)
    (hprod : AnalyticOnNhd ℂ (fun z => z.1 i ^ r * G z) room)
    {l : ℕ} (hl : l ≤ m) (α : Space l) (x : ComplexSpace (n + k))
    (hearly : P.Early l i) (hdeg : ∀ β, P.Matches l hl α β → β i < r)
    (hpt : P.pointAt l x ∈ room) :
    (P.withRoomValue room hroom (fun z => z.1 i ^ r * G z) hprod).extract l hl α x = 0 := by
  classical
  let v : (Fin P.count → ℂ) × ComplexSpace n → ℂ := fun z => z.1 i ^ r * G z
  let Q := P.withRoomValue room hroom v hprod
  change Q.extract l hl α x = 0
  rw [FlagPresentation.extract_eq_sum']
  refine Finset.sum_eq_zero fun β hβ => ?_
  rw [FlagPresentation.withRoomValue_value P room hroom v hprod,
    FlagPresentation.withRoomValue_pointAt P room hroom v hprod]
  have hmatch : P.Matches l hl α β :=
    (FlagPresentation.withRoomValue_matches P room hroom v hprod l hl α β).mp
      ((matches_mem_iff Q l hl α β).mp hβ)
  have hyi : (P.pointAt l x).1 i = 0 := by
    simp only [FlagPresentation.pointAt, FlagPresentation.Early]
    exact if_pos hearly
  exact mul_eq_zero.mpr
    (Or.inl (smallTaylorCoeff_mul_pow_coord_zero hroom hG i hpt hyi (hdeg β hmatch)))

/-- A coordinate power that no matching multi-index differentiates factors out of the extraction. -/
private theorem extract_mul_pow_factor {E : FlagChartExtension D} (P : FlagPresentation E)
    {room : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {G : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hG : AnalyticOnNhd ℂ G room)
    (i : Fin P.count) (r : ℕ)
    (hprod : AnalyticOnNhd ℂ (fun z => z.1 i ^ r * G z) room)
    {l : ℕ} (hl : l ≤ m) (α : Space l) (x : ComplexSpace (n + k))
    (hdeg : ∀ β, P.Matches l hl α β → β i = 0)
    (hpt : P.pointAt l x ∈ room) :
    (P.withRoomValue room hroom (fun z => z.1 i ^ r * G z) hprod).extract l hl α x =
      (P.pointAt l x).1 i ^ r *
        (P.withRoomValue room hroom G hG).extract l hl α x := by
  classical
  let v : (Fin P.count → ℂ) × ComplexSpace n → ℂ := fun z => z.1 i ^ r * G z
  let Qv := P.withRoomValue room hroom v hprod
  let Qg := P.withRoomValue room hroom G hG
  have hfinV : (Qv.matches_finite' l hl α).toFinset =
      (P.matches_finite' l hl α).toFinset := by
    dsimp only [Qv]
    rfl
  have hfinG : (Qg.matches_finite' l hl α).toFinset =
      (P.matches_finite' l hl α).toFinset := by
    dsimp only [Qg]
    rfl
  have hexV : Qv.extract l hl α x =
      ∑ β ∈ (P.matches_finite' l hl α).toFinset,
        smallTaylorCoeff v (P.pointAt l x) β * ∏ t, P.shifted l t x ^ β t := by
    rw [Qv.extract_eq_sum' l hl α x, hfinV]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [FlagPresentation.withRoomValue_value P room hroom v hprod,
      FlagPresentation.withRoomValue_pointAt P room hroom v hprod,
      FlagPresentation.withRoomValue_shifted P room hroom v hprod]
    rfl
  have hexG : Qg.extract l hl α x =
      ∑ β ∈ (P.matches_finite' l hl α).toFinset,
        smallTaylorCoeff G (P.pointAt l x) β * ∏ t, P.shifted l t x ^ β t := by
    rw [Qg.extract_eq_sum' l hl α x, hfinG]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [FlagPresentation.withRoomValue_value P room hroom G hG,
      FlagPresentation.withRoomValue_pointAt P room hroom G hG,
      FlagPresentation.withRoomValue_shifted P room hroom G hG]
    rfl
  rw [hexV, hexG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hmatch : P.Matches l hl α β := (matches_mem_iff P l hl α β).mp hβ
  rw [smallTaylorCoeff_mul_pow_coord hroom hG i r hpt (hdeg β hmatch)]
  ring

/-- Taylor coefficients agree when two functions agree on an open room. -/
private theorem smallTaylorCoeff_congr_on {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {f g : (Fin p → ℂ) × ComplexSpace n → ℂ}
    (heq : ∀ y ∈ room, f y = g y)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff f y β = smallTaylorCoeff g y β := by
  have hnear : f =ᶠ[nhds y] g := by
    filter_upwards [hroom.mem_nhds hy] with z hz
    exact heq z hz
  unfold smallTaylorCoeff
  have hderiv :=
    mem_of_mem_nhds (hnear.iteratedFDeriv ℂ (multiIndexList β).length)
  rw [hderiv]

/-- Extractions agree when the values agree on the open room. -/
private theorem extract_congr_of_eqOn {E : FlagChartExtension D} (P : FlagPresentation E)
    {room : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f room) (hg : AnalyticOnNhd ℂ g room)
    (heq : ∀ z ∈ room, f z = g z)
    {l : ℕ} (hl : l ≤ m) (α : Space l) (x : ComplexSpace (n + k))
    (hpt : P.pointAt l x ∈ room) :
    (P.withRoomValue room hroom f hf).extract l hl α x =
      (P.withRoomValue room hroom g hg).extract l hl α x := by
  classical
  let Qf := P.withRoomValue room hroom f hf
  let Qg := P.withRoomValue room hroom g hg
  have hfinF : (Qf.matches_finite' l hl α).toFinset =
      (P.matches_finite' l hl α).toFinset := by
    dsimp only [Qf]
    rfl
  have hfinG : (Qg.matches_finite' l hl α).toFinset =
      (P.matches_finite' l hl α).toFinset := by
    dsimp only [Qg]
    rfl
  have hexF : Qf.extract l hl α x =
      ∑ β ∈ (P.matches_finite' l hl α).toFinset,
        smallTaylorCoeff f (P.pointAt l x) β * ∏ t, P.shifted l t x ^ β t := by
    rw [Qf.extract_eq_sum' l hl α x, hfinF]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [FlagPresentation.withRoomValue_value P room hroom f hf,
      FlagPresentation.withRoomValue_pointAt P room hroom f hf,
      FlagPresentation.withRoomValue_shifted P room hroom f hf]
    rfl
  have hexG : Qg.extract l hl α x =
      ∑ β ∈ (P.matches_finite' l hl α).toFinset,
        smallTaylorCoeff g (P.pointAt l x) β * ∏ t, P.shifted l t x ^ β t := by
    rw [Qg.extract_eq_sum' l hl α x, hfinG]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [FlagPresentation.withRoomValue_value P room hroom g hg,
      FlagPresentation.withRoomValue_pointAt P room hroom g hg,
      FlagPresentation.withRoomValue_shifted P room hroom g hg]
    rfl
  rw [hexF, hexG]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [smallTaylorCoeff_congr_on hroom heq hpt β]

/-- Taylor coefficients are additive for functions holomorphic on a common room. -/
private theorem smallTaylorCoeff_add {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)}
    {f g : (Fin p → ℂ) × ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f room) (hg : AnalyticOnNhd ℂ g room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun z => f z + g z) y β =
      smallTaylorCoeff f y β + smallTaylorCoeff g y β := by
  have hfAt : ContDiffAt ℂ (multiIndexList β).length f y := (hf y hy).contDiffAt
  have hgAt : ContDiffAt ℂ (multiIndexList β).length g y := (hg y hy).contDiffAt
  have hfun : (fun z => f z + g z) = f + g := rfl
  unfold smallTaylorCoeff
  rw [hfun, iteratedFDeriv_add_apply hfAt hgAt, add_apply, add_div]

/-- Extraction is additive for functions holomorphic on a common room. -/
private theorem extract_add {E : FlagChartExtension D} (P : FlagPresentation E)
    {room : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f room) (hg : AnalyticOnNhd ℂ g room)
    (hsum : AnalyticOnNhd ℂ (fun z => f z + g z) room)
    {l : ℕ} (hl : l ≤ m) (α : Space l) (x : ComplexSpace (n + k))
    (hpt : P.pointAt l x ∈ room) :
    (P.withRoomValue room hroom (fun z => f z + g z) hsum).extract l hl α x =
      (P.withRoomValue room hroom f hf).extract l hl α x +
        (P.withRoomValue room hroom g hg).extract l hl α x := by
  classical
  let Qs := P.withRoomValue room hroom (fun z => f z + g z) hsum
  let Qf := P.withRoomValue room hroom f hf
  let Qg := P.withRoomValue room hroom g hg
  have hfinS : (Qs.matches_finite' l hl α).toFinset =
      (P.matches_finite' l hl α).toFinset := by
    dsimp only [Qs]
    rfl
  have hfinF : (Qf.matches_finite' l hl α).toFinset =
      (P.matches_finite' l hl α).toFinset := by
    dsimp only [Qf]
    rfl
  have hfinG : (Qg.matches_finite' l hl α).toFinset =
      (P.matches_finite' l hl α).toFinset := by
    dsimp only [Qg]
    rfl
  have hexS : Qs.extract l hl α x =
      ∑ β ∈ (P.matches_finite' l hl α).toFinset,
        smallTaylorCoeff (fun z => f z + g z) (P.pointAt l x) β *
          ∏ t, P.shifted l t x ^ β t := by
    rw [Qs.extract_eq_sum' l hl α x, hfinS]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [FlagPresentation.withRoomValue_value P room hroom (fun z => f z + g z) hsum,
      FlagPresentation.withRoomValue_pointAt P room hroom (fun z => f z + g z) hsum,
      FlagPresentation.withRoomValue_shifted P room hroom (fun z => f z + g z) hsum]
    rfl
  have hexF : Qf.extract l hl α x =
      ∑ β ∈ (P.matches_finite' l hl α).toFinset,
        smallTaylorCoeff f (P.pointAt l x) β * ∏ t, P.shifted l t x ^ β t := by
    rw [Qf.extract_eq_sum' l hl α x, hfinF]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [FlagPresentation.withRoomValue_value P room hroom f hf,
      FlagPresentation.withRoomValue_pointAt P room hroom f hf,
      FlagPresentation.withRoomValue_shifted P room hroom f hf]
    rfl
  have hexG : Qg.extract l hl α x =
      ∑ β ∈ (P.matches_finite' l hl α).toFinset,
        smallTaylorCoeff g (P.pointAt l x) β * ∏ t, P.shifted l t x ^ β t := by
    rw [Qg.extract_eq_sum' l hl α x, hfinG]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [FlagPresentation.withRoomValue_value P room hroom g hg,
      FlagPresentation.withRoomValue_pointAt P room hroom g hg,
      FlagPresentation.withRoomValue_shifted P room hroom g hg]
    rfl
  rw [hexS, hexF, hexG, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [smallTaylorCoeff_add hf hg hpt β, add_mul]

/-- A coordinate power times a holomorphic function stays holomorphic. -/
private theorem slotPow_mul_analytic {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)}
    {G : (Fin p → ℂ) × ComplexSpace n → ℂ}
    (hG : AnalyticOnNhd ℂ G room) (i : Fin p) (r : ℕ) :
    AnalyticOnNhd ℂ (fun z => z.1 i ^ r * G z) room := by
  intro z hz
  have hproj : AnalyticAt ℂ (fun X : Fin p → ℂ => X i) z.1 :=
    ((ContinuousLinearMap.proj i : (Fin p → ℂ) →L[ℂ] ℂ).analyticAt z.1)
  have hslot0 := hproj.comp (analyticAt_fst (p := z))
  have hslot : AnalyticAt ℂ (fun w : (Fin p → ℂ) × ComplexSpace n => w.1 i) z := by
    refine hslot0.congr ?_
    refine Filter.Eventually.of_forall ?_
    intro w
    simp [Function.comp_apply, ContinuousLinearMap.proj_apply]
  have hpow0 : AnalyticAt ℂ ((fun w : (Fin p → ℂ) × ComplexSpace n => w.1 i) ^ r) z :=
    hslot.pow r
  have hpow : AnalyticAt ℂ (fun w : (Fin p → ℂ) × ComplexSpace n => w.1 i ^ r) z := by
    refine hpow0.congr ?_
    refine Filter.Eventually.of_forall ?_
    intro w
    simp [Pi.pow_apply]
  exact hpow.mul (hG z hz)

/-- Replacing the open room does not change an extraction of the same holomorphic function. -/
private theorem extract_room_agree {E : FlagChartExtension D} (P : FlagPresentation E)
    {roomA roomB : Set ((Fin P.count → ℂ) × ComplexSpace n)}
    (hA : IsOpen roomA) (hB : IsOpen roomB)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hfA : AnalyticOnNhd ℂ f roomA) (hfB : AnalyticOnNhd ℂ f roomB)
    {l : ℕ} (hl : l ≤ m) (α : Space l) (x : ComplexSpace (n + k)) :
    (P.withRoomValue roomA hA f hfA).extract l hl α x =
      (P.withRoomValue roomB hB f hfB).extract l hl α x := by
  classical
  let QA := P.withRoomValue roomA hA f hfA
  let QB := P.withRoomValue roomB hB f hfB
  have hfinA : (QA.matches_finite' l hl α).toFinset =
      (P.matches_finite' l hl α).toFinset := by
    dsimp only [QA]
    rfl
  have hfinB : (QB.matches_finite' l hl α).toFinset =
      (P.matches_finite' l hl α).toFinset := by
    dsimp only [QB]
    rfl
  have hexA : QA.extract l hl α x =
      ∑ β ∈ (P.matches_finite' l hl α).toFinset,
        smallTaylorCoeff f (P.pointAt l x) β * ∏ t, P.shifted l t x ^ β t := by
    rw [QA.extract_eq_sum' l hl α x, hfinA]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [FlagPresentation.withRoomValue_value P roomA hA f hfA,
      FlagPresentation.withRoomValue_pointAt P roomA hA f hfA,
      FlagPresentation.withRoomValue_shifted P roomA hA f hfA]
    rfl
  have hexB : QB.extract l hl α x =
      ∑ β ∈ (P.matches_finite' l hl α).toFinset,
        smallTaylorCoeff f (P.pointAt l x) β * ∏ t, P.shifted l t x ^ β t := by
    rw [QB.extract_eq_sum' l hl α x, hfinB]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [FlagPresentation.withRoomValue_value P roomB hB f hfB,
      FlagPresentation.withRoomValue_pointAt P roomB hB f hfB,
      FlagPresentation.withRoomValue_shifted P roomB hB f hfB]
    rfl
  rw [hexA, hexB]

/-- The order-zero Taylor coefficient is the value. -/
private theorem fastBin_smallTaylorCoeff_order_zero {p : ℕ} (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) : smallTaylorCoeff f y 0 = f y := by
  have hlen : (multiIndexList (0 : Fin p → ℕ)).length = 0 := by
    simp [multiIndexList]
  have key : ∀ (k : ℕ), k = 0 → ∀ v : Fin k → (Fin p → ℂ) × ComplexSpace n,
      iteratedFDeriv ℂ k f y v = f y := by
    intro k hk v
    subst hk
    exact iteratedFDeriv_zero_apply v
  unfold smallTaylorCoeff
  rw [key _ hlen]
  simp

/-- The cutoff of a bin fits under a ratio of modulus at least `200` and at least a fixed multiple of the bin's scale,
after a move by `1 / 16`. -/
private theorem fastBin_cutoff_margin {ε cn cz : ℝ} {p : ℤ} (hε : 0 < ε)
    (h1 : 3 / 5 * (4096 * ε) * (2 : ℝ) ^ (p - 2) ≤ cn) (h2 : 200 ≤ cn) (hz : cn - 1 / 16 ≤ cz) :
    96 * ((fastCutoff ε p : ℝ) + 1) ≤ cz := by
  have hp2 : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ p / 4 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hpp : 0 < (2 : ℝ) ^ p := zpow_pos (by norm_num) _
  simp only [fastCutoff, Nat.cast_add, Nat.cast_one]
  rcases lt_or_ge (ε * (2 : ℝ) ^ p) 1 with hlt | hge
  · rw [Nat.floor_eq_zero.mpr hlt]; push_cast; linarith
  · have hfl : (⌊ε * (2 : ℝ) ^ p⌋₊ : ℝ) ≤ ε * (2 : ℝ) ^ p := Nat.floor_le (by positivity)
    rw [hp2] at h1
    nlinarith

/-- A fraction of a constant over `A + 1`, times `A`, is at most the constant. -/
private theorem fastBin_frac_mul_le (c A : ℝ) (hc : 0 ≤ c) (hA : 0 ≤ A) : c / (A + 1) * A ≤ c := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- The constants of the point estimate at `2 W` and `δ / 2` are within those of the ball estimate. -/
private theorem fastBin_ball_arith {L Cst₁ M₁ W δ ρ₁ ρ Ssum : ℝ} {Np₁ Nw₁ : ℕ} (hL : 0 ≤ L)
    (hCst : 0 ≤ Cst₁) (hS : 0 ≤ Ssum) (hW : 1 ≤ W) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hρ₁ : 0 < ρ₁) (hρ : 0 < ρ)
    (hρρ : ρ ≤ ρ₁)
    (hle : L ≤ Cst₁ * M₁ * (δ / 2)⁻¹ ^ Np₁ * (2 * W / (ρ₁ * (δ / 2) ^ Np₁)) ^ Nw₁ * Ssum) :
    L ≤ Cst₁ * 2 ^ Np₁ * 2 ^ ((Np₁ + 1) * Nw₁) * M₁ * δ⁻¹ ^ (Np₁ + 1) *
      (W / (ρ * δ ^ (Np₁ + 1))) ^ Nw₁ * Ssum := by
  have hW0 : 0 < W := lt_of_lt_of_le one_pos hW
  set X : ℝ := (δ / 2)⁻¹ ^ Np₁ * (2 * W / (ρ₁ * (δ / 2) ^ Np₁)) ^ Nw₁ with hX
  set X' : ℝ := 2 ^ Np₁ * 2 ^ ((Np₁ + 1) * Nw₁) * δ⁻¹ ^ (Np₁ + 1) * (W / (ρ * δ ^ (Np₁ + 1))) ^ Nw₁ with hX'
  have hXpos : 0 < X := by positivity
  have hXX : X ≤ X' := by
    have h1 : (δ / 2)⁻¹ ^ Np₁ ≤ 2 ^ Np₁ * δ⁻¹ ^ (Np₁ + 1) := by
      rw [inv_div, div_pow]
      have hd : δ⁻¹ ^ Np₁ ≤ δ⁻¹ ^ (Np₁ + 1) :=
        pow_le_pow_right₀ (one_le_inv₀ hδ |>.mpr hδ1) (Nat.le_succ _)
      calc 2 ^ Np₁ / δ ^ Np₁ = 2 ^ Np₁ * δ⁻¹ ^ Np₁ := by rw [div_eq_mul_inv, inv_pow]
        _ ≤ 2 ^ Np₁ * δ⁻¹ ^ (Np₁ + 1) := by gcongr
    have h2 : 2 * W / (ρ₁ * (δ / 2) ^ Np₁) ≤ 2 ^ (Np₁ + 1) * (W / (ρ * δ ^ (Np₁ + 1))) := by
      have hq : 0 < ρ * δ ^ (Np₁ + 1) := by positivity
      have hq' : 0 < ρ₁ * δ ^ Np₁ := by positivity
      have heq : 2 * W / (ρ₁ * (δ / 2) ^ Np₁) = 2 ^ (Np₁ + 1) * (W / (ρ₁ * δ ^ Np₁)) := by
        rw [div_pow]
        field_simp
        ring
      rw [heq]
      have hle : ρ * δ ^ (Np₁ + 1) ≤ ρ₁ * δ ^ Np₁ := by
        calc ρ * δ ^ (Np₁ + 1) = ρ * δ ^ Np₁ * δ := by rw [pow_succ]; ring
          _ ≤ ρ₁ * δ ^ Np₁ * 1 := by
              apply mul_le_mul _ hδ1 hδ.le (by positivity)
              exact mul_le_mul_of_nonneg_right hρρ (by positivity)
          _ = ρ₁ * δ ^ Np₁ := mul_one _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left hW0.le hq hle
    have h3 : (2 * W / (ρ₁ * (δ / 2) ^ Np₁)) ^ Nw₁ ≤ 2 ^ ((Np₁ + 1) * Nw₁) * (W / (ρ * δ ^ (Np₁ + 1))) ^ Nw₁ := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h2 _
    calc X = (δ / 2)⁻¹ ^ Np₁ * (2 * W / (ρ₁ * (δ / 2) ^ Np₁)) ^ Nw₁ := rfl
      _ ≤ (2 ^ Np₁ * δ⁻¹ ^ (Np₁ + 1)) * (2 ^ ((Np₁ + 1) * Nw₁) * (W / (ρ * δ ^ (Np₁ + 1))) ^ Nw₁) := by
          gcongr
      _ = X' := by rw [hX']; ring
  have hle' : L ≤ (Cst₁ * M₁ * Ssum) * X := by
    calc L ≤ Cst₁ * M₁ * (δ / 2)⁻¹ ^ Np₁ * (2 * W / (ρ₁ * (δ / 2) ^ Np₁)) ^ Nw₁ * Ssum := hle
      _ = (Cst₁ * M₁ * Ssum) * X := by rw [hX]; ring
  have hA : 0 ≤ Cst₁ * M₁ * Ssum := by
    by_contra hneg
    rw [not_le] at hneg
    have : (Cst₁ * M₁ * Ssum) * X < 0 := mul_neg_of_neg_of_pos hneg hXpos
    linarith
  calc L ≤ (Cst₁ * M₁ * Ssum) * X := hle'
    _ ≤ (Cst₁ * M₁ * Ssum) * X' := mul_le_mul_of_nonneg_left hXX hA
    _ = Cst₁ * 2 ^ Np₁ * 2 ^ ((Np₁ + 1) * Nw₁) * M₁ * δ⁻¹ ^ (Np₁ + 1) *
          (W / (ρ * δ ^ (Np₁ + 1))) ^ Nw₁ * Ssum := by rw [hX']; ring

open Classical

/-- A complex number within `1/4` of one is nonzero. -/
private theorem ratioMotion_close_ne_zero {N : ℂ} (h : ‖N - 1‖ ≤ 1 / 4) : N ≠ 0 := by
  intro h0
  rw [h0, zero_sub, norm_neg, norm_one] at h
  norm_num at h

/-- A complex number within `1/4` of one has norm at most `5/4`. -/
private theorem ratioMotion_close_upper {N : ℂ} (h : ‖N - 1‖ ≤ 1 / 4) : ‖N‖ ≤ 5 / 4 := by
  have h' := norm_sub_norm_le N 1
  rw [norm_one] at h'
  linarith

/-- A complex number within `1/4` of one has norm at least `3/4`. -/
private theorem ratioMotion_close_lower {N : ℂ} (h : ‖N - 1‖ ≤ 1 / 4) : 3 / 4 ≤ ‖N‖ := by
  have h' := norm_sub_norm_le (1 : ℂ) N
  rw [norm_one, norm_sub_rev] at h'
  linarith

/-- Relative perturbation of a ratio whose numerator and denominator lie within `1/4` of one.
The difference `c' - c` equals `c * ((N'-N)*D + N*(D-D')) / (N*D')`, and the denominator norm
is at least `9/16`, so the bound is `(40/9) * r * ‖c‖`, which is at most `8 * ‖c‖ * r`. -/
private theorem ratioMotion_perturb (c c' N N' D D' : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hN : ‖N - 1‖ ≤ 1 / 4) (hD : ‖D - 1‖ ≤ 1 / 4) (hD' : ‖D' - 1‖ ≤ 1 / 4)
    (hmoveN : ‖N' - N‖ ≤ r) (hmoveD : ‖D' - D‖ ≤ r)
    (hc' : c' = c * (N' / N) * (D / D')) :
    ‖c' - c‖ ≤ 8 * ‖c‖ * r := by
  have hN0 : N ≠ 0 := ratioMotion_close_ne_zero hN
  have hD'0 : D' ≠ 0 := ratioMotion_close_ne_zero hD'
  have hNu : ‖N‖ ≤ 5 / 4 := ratioMotion_close_upper hN
  have hDu : ‖D‖ ≤ 5 / 4 := ratioMotion_close_upper hD
  have hNl : 3 / 4 ≤ ‖N‖ := ratioMotion_close_lower hN
  have hD'l : 3 / 4 ≤ ‖D'‖ := ratioMotion_close_lower hD'
  have hid : c' - c = c * ((N' - N) * D + N * (D - D')) / (N * D') := by
    rw [hc']
    field_simp
    ring
  have hX : ‖(N' - N) * D + N * (D - D')‖ ≤ 5 / 2 * r := by
    calc ‖(N' - N) * D + N * (D - D')‖ ≤ ‖(N' - N) * D‖ + ‖N * (D - D')‖ := norm_add_le _ _
      _ = ‖N' - N‖ * ‖D‖ + ‖N‖ * ‖D' - D‖ := by
          rw [norm_mul, norm_mul, norm_sub_rev D D']
      _ ≤ r * (5 / 4) + (5 / 4) * r := by
          have h1 : ‖N' - N‖ * ‖D‖ ≤ r * (5 / 4) := mul_le_mul hmoveN hDu (norm_nonneg _) hr
          have h2 : ‖N‖ * ‖D' - D‖ ≤ (5 / 4) * r :=
            mul_le_mul hNu hmoveD (norm_nonneg _) (by norm_num)
          linarith
      _ = 5 / 2 * r := by ring
  have hP : 9 / 16 ≤ ‖N‖ * ‖D'‖ := by
    have h := mul_le_mul hNl hD'l (by norm_num) (norm_nonneg _)
    linarith
  have hPpos : 0 < ‖N‖ * ‖D'‖ := by linarith
  have hnorm : ‖c' - c‖ = ‖c‖ * ‖(N' - N) * D + N * (D - D')‖ / (‖N‖ * ‖D'‖) := by
    rw [hid, norm_div, norm_mul, norm_mul]
  rw [hnorm, div_le_iff₀ hPpos]
  have h1 : ‖c‖ * ‖(N' - N) * D + N * (D - D')‖ ≤ ‖c‖ * (5 / 2 * r) :=
    mul_le_mul_of_nonneg_left hX (norm_nonneg _)
  have h2 : 0 ≤ ‖c‖ * r := mul_nonneg (norm_nonneg _) hr
  nlinarith [mul_le_mul_of_nonneg_left hP h2]

/-- A weighted sum difference is bounded by the total coefficient size times the sup-norm of the
difference of the variables. -/
private theorem ratioMotion_weighted_diff {ι : Type} [Fintype ι] (c y z : ι → ℂ) (M : ℝ)
    (hM : ∑ t, ‖c t‖ ≤ M) :
    ‖∑ t, c t * z t - ∑ t, c t * y t‖ ≤ M * ‖z - y‖ := by
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ t, (c t * z t - c t * y t)‖ ≤ ∑ t, ‖c t * z t - c t * y t‖ := norm_sum_le _ _
    _ ≤ ∑ t, ‖c t‖ * ‖z - y‖ := by
        apply Finset.sum_le_sum
        intro t _
        rw [← mul_sub, norm_mul]
        have h : ‖z t - y t‖ ≤ ‖z - y‖ := by simpa using norm_le_pi_norm (z - y) t
        exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = (∑ t, ‖c t‖) * ‖z - y‖ := by rw [Finset.sum_mul]
    _ ≤ M * ‖z - y‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)

/-- Abstract form of the ratio motion: for a retained ratio `Q` whose correction sums on two
points are within `1/4`, the coefficient sizes are at most `1/(8 s)`, and the inverse-slot
coordinates agree, the ratio stays regular at the second point and moves by at most
`‖Q value at first point‖ * ‖z - y‖ / s`. -/
private theorem ratioMotion_abstract {d q : ℕ} (Q : RationalPoleRatio d q) (s : ℝ) (hs : 0 < s)
    (y z : Fin d → ℂ) (w : ComplexSpace q)
    (hNy : ‖∑ t, Q.numerator t w * y t‖ ≤ 1 / 4) (hDy : ‖∑ t, Q.denominator t w * y t‖ ≤ 1 / 4)
    (hNz : ‖∑ t, Q.numerator t w * z t‖ ≤ 1 / 4) (hDz : ‖∑ t, Q.denominator t w * z t‖ ≤ 1 / 4)
    (hsumN : ∑ t, ‖Q.numerator t w‖ ≤ 1 / (8 * s))
    (hsumD : ∑ t, ‖Q.denominator t w‖ ≤ 1 / (8 * s))
    (hinv : z Q.inverseSlot = y Q.inverseSlot) (hreg : Q.Regular (y, w)) :
    Q.Regular (z, w) ∧ ‖Q.value (z, w) - Q.value (y, w)‖ ≤ ‖Q.value (y, w)‖ * ‖z - y‖ / s := by
  have hreg' : y Q.inverseSlot ≠ 0 ∧ 1 + ∑ t, Q.denominator t w * y t ≠ 0 := hreg
  have hsy : y Q.inverseSlot ≠ 0 := hreg'.1
  have hDy0 : 1 + ∑ t, Q.denominator t w * y t ≠ 0 := hreg'.2
  have hsz : z Q.inverseSlot ≠ 0 := by rw [hinv]; exact hsy
  have hNy1 : ‖(1 + ∑ t, Q.numerator t w * y t) - 1‖ ≤ 1 / 4 := by
    rw [add_sub_cancel_left]; exact hNy
  have hDy1 : ‖(1 + ∑ t, Q.denominator t w * y t) - 1‖ ≤ 1 / 4 := by
    rw [add_sub_cancel_left]; exact hDy
  have hNz1 : ‖(1 + ∑ t, Q.numerator t w * z t) - 1‖ ≤ 1 / 4 := by
    rw [add_sub_cancel_left]; exact hNz
  have hDz1 : ‖(1 + ∑ t, Q.denominator t w * z t) - 1‖ ≤ 1 / 4 := by
    rw [add_sub_cancel_left]; exact hDz
  have hNy0 : 1 + ∑ t, Q.numerator t w * y t ≠ 0 := ratioMotion_close_ne_zero hNy1
  have hDz0 : 1 + ∑ t, Q.denominator t w * z t ≠ 0 := ratioMotion_close_ne_zero hDz1
  have hRegZ : Q.Regular (z, w) := by
    show z Q.inverseSlot ≠ 0 ∧ 1 + ∑ t, Q.denominator t w * z t ≠ 0
    exact ⟨hsz, hDz0⟩
  have hvalY : Q.value (y, w) = Q.unit w * (1 + ∑ t, Q.numerator t w * y t) /
      (y Q.inverseSlot * (1 + ∑ t, Q.denominator t w * y t)) := rfl
  have hvalZ : Q.value (z, w) = Q.unit w * (1 + ∑ t, Q.numerator t w * z t) /
      (y Q.inverseSlot * (1 + ∑ t, Q.denominator t w * z t)) := by
    rw [← hinv]
    rfl
  have hrel : Q.value (z, w) = Q.value (y, w) *
      ((1 + ∑ t, Q.numerator t w * z t) / (1 + ∑ t, Q.numerator t w * y t)) *
      ((1 + ∑ t, Q.denominator t w * y t) / (1 + ∑ t, Q.denominator t w * z t)) := by
    rw [hvalZ, hvalY]
    field_simp
  have hmoveN : ‖(1 + ∑ t, Q.numerator t w * z t) - (1 + ∑ t, Q.numerator t w * y t)‖ ≤
      ‖z - y‖ / (8 * s) := by
    rw [add_sub_add_left_eq_sub]
    calc _ ≤ 1 / (8 * s) * ‖z - y‖ :=
          ratioMotion_weighted_diff (fun t => Q.numerator t w) y z (1 / (8 * s)) hsumN
      _ = ‖z - y‖ / (8 * s) := by ring
  have hmoveD : ‖(1 + ∑ t, Q.denominator t w * z t) - (1 + ∑ t, Q.denominator t w * y t)‖ ≤
      ‖z - y‖ / (8 * s) := by
    rw [add_sub_add_left_eq_sub]
    calc _ ≤ 1 / (8 * s) * ‖z - y‖ :=
          ratioMotion_weighted_diff (fun t => Q.denominator t w) y z (1 / (8 * s)) hsumD
      _ = ‖z - y‖ / (8 * s) := by ring
  have hr : 0 ≤ ‖z - y‖ / (8 * s) := div_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) hs.le)
  have hc := ratioMotion_perturb (Q.value (y, w)) (Q.value (z, w))
    (1 + ∑ t, Q.numerator t w * y t) (1 + ∑ t, Q.numerator t w * z t)
    (1 + ∑ t, Q.denominator t w * y t) (1 + ∑ t, Q.denominator t w * z t)
    (‖z - y‖ / (8 * s)) hr hNy1 hDy1 hDz1 hmoveN hmoveD hrel
  refine ⟨hRegZ, ?_⟩
  have hs0 : s ≠ 0 := hs.ne'
  calc ‖Q.value (z, w) - Q.value (y, w)‖ ≤ 8 * ‖Q.value (y, w)‖ * (‖z - y‖ / (8 * s)) := hc
    _ = ‖Q.value (y, w)‖ * ‖z - y‖ / s := by
        field_simp

/-! ## Small-damping facts -/

/-- The inverse-ratio slot is first extracted at the retirement node. -/
private theorem small_inverse_slot_firstIndex {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) :
    flagFirstIndex ((smallBasePres g (fastChartData A) ν hν).exponent
      (fastPoleRatio g (fastExtension D)).inverseSlot) = g.retirementNode.val := by
  have h := smallPreChart_pole_inverse_first g ν hν
  omega

/-- In a modulus bin the inverse-slot argument is at most `2^(2-p)`. -/
private theorem small_inverse_argument_bin_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (x : ComplexSpace (n + k))
    (hbin : binModulus (fastExtension D) g.ratioNode x ∈ binRange p) :
    ‖(smallBasePres g (fastChartData A) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot x‖ ≤ (2 : ℝ) ^ (2 - p) := by
  let B := smallBasePres g (fastChartData A) ν hν
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  have hZ := smallPreChart_inverse_mul_scale g ν hν x
  have hbin1 : (2 : ℝ) ^ (p - 2) ≤ ‖flagScales (fastExtension D) x g.ratioNode‖ := hbin.1
  have h1 : ‖B.argument i0 x‖ * ‖flagScales (fastExtension D) x g.ratioNode‖ = 1 := by
    rw [← norm_mul, hZ, norm_one]
  have h2 : (2 : ℝ) ^ (p - 2) * (2 : ℝ) ^ (2 - p) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  calc ‖B.argument i0 x‖
      = ‖B.argument i0 x‖ * ((2 : ℝ) ^ (p - 2) * (2 : ℝ) ^ (2 - p)) := by rw [h2, mul_one]
    _ ≤ ‖B.argument i0 x‖ * (‖flagScales (fastExtension D) x g.ratioNode‖ * (2 : ℝ) ^ (2 - p)) := by
        gcongr
    _ = (2 : ℝ) ^ (2 - p) := by rw [← mul_assoc, h1, one_mul]

/-- The two clock corrections stay within `1/4` of one on twice the slot polydisc. -/
private theorem small_corrections_small {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (E : FlagChartExtension D) (y : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hy : ∀ t, ‖y t‖ ≤ 2 * κ.slot) (w : ComplexSpace n) :
    ‖∑ t, (fastPoleRatio g E).numerator t w * y t‖ ≤ 1 / 4 ∧
      ‖∑ t, (fastPoleRatio g E).denominator t w * y t‖ ≤ 1 / 4 := by
  have hslot : κ.slot * (∑ s : FastSlotIndex g,
      (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) ≤ 1 / 8 := by
    calc
      κ.slot * (∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) ≤
          κ.slot * (1 + ∑ s : FastSlotIndex g,
            (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt κ.slot_pos)
        exact le_add_of_nonneg_left (by norm_num)
      _ ≤ 1 / 8 := κ.slot_small
  have hbound (c : Fin 2) :
      ‖∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * y t‖ ≤ 1 / 4 := by
    let e := fastSlotEquiv g
    have hreindex :
        (∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g c (e.symm t).1 * y t) =
        ∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (e s) := by
      simpa [e] using (e.symm.sum_comp fun s : FastSlotIndex g =>
        fastThetaCoeff g c s.1 * y (e s))
    have hterm (s : FastSlotIndex g) :
        ‖fastThetaCoeff g c s.1 * y (e s)‖ ≤
          (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) * (2 * κ.slot) := by
      have hcoeff : ‖fastThetaCoeff g c s.1‖ ≤
          ‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖ := by
        fin_cases c
        · exact le_add_of_nonneg_right (norm_nonneg _)
        · exact le_add_of_nonneg_left (norm_nonneg _)
      rw [norm_mul]
      calc
        ‖fastThetaCoeff g c s.1‖ * ‖y (e s)‖ ≤
            ‖fastThetaCoeff g c s.1‖ * (2 * κ.slot) :=
          mul_le_mul_of_nonneg_left (hy (e s)) (norm_nonneg _)
        _ ≤ (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) * (2 * κ.slot) :=
          mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (by norm_num) (le_of_lt κ.slot_pos))
    rw [hreindex]
    calc
      ‖∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (e s)‖ ≤
          ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1 * y (e s)‖ := norm_sum_le _ _
      _ ≤ ∑ s : FastSlotIndex g,
            ((‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) * (2 * κ.slot)) :=
          Finset.sum_le_sum fun s _ => hterm s
      _ = (2 * κ.slot) * ∑ s : FastSlotIndex g,
            (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
          rw [← Finset.sum_mul]
          ring
      _ ≤ 1 / 4 := by
          calc
            (2 * κ.slot) * ∑ s : FastSlotIndex g,
                (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) =
              2 * (κ.slot * ∑ s : FastSlotIndex g,
                (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) := by ring
            _ ≤ 2 * (1 / 8) := mul_le_mul_of_nonneg_left hslot (by norm_num)
            _ = 1 / 4 := by norm_num
  constructor
  · simpa [fastPoleRatio] using hbound 0
  · simpa [fastPoleRatio, otherMixedClock] using hbound 1

/-- The correction coefficients of either clock sum to at most `1 / (8 κ.slot)`. -/
private theorem small_theta_sum_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (c : Fin 2) :
    ∑ t : Fin (Fintype.card (FastSlotIndex g)), ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ ≤
      1 / (8 * κ.slot) := by
  have hreindex : ∑ t : Fin (Fintype.card (FastSlotIndex g)),
      ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ =
      ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ :=
    (fastSlotEquiv g).symm.sum_comp (fun s : FastSlotIndex g => ‖fastThetaCoeff g c s.1‖)
  have hle : ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ ≤
      ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
    apply Finset.sum_le_sum
    intro s _
    fin_cases c
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  have hT : κ.slot * ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)
      ≤ 1 / 8 :=
    calc κ.slot * ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)
        ≤ κ.slot * (1 + ∑ s : FastSlotIndex g,
            (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) κ.slot_pos.le
      _ ≤ 1 / 8 := κ.slot_small
  rw [hreindex]
  refine le_trans hle ?_
  rw [le_div_iff₀ (mul_pos (by norm_num) κ.slot_pos)]
  nlinarith [hT]

/-- With the inverse slot fixed, the retained ratio moves relatively by at most the slot motion over the slot radius. -/
private theorem small_ratio_motion {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (y z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n)
    (hy : ∀ t, ‖y t‖ ≤ 2 * κ.slot) (hz : ∀ t, ‖z t‖ ≤ 2 * κ.slot)
    (hinv : z (fastPoleRatio g (fastExtension D)).inverseSlot =
      y (fastPoleRatio g (fastExtension D)).inverseSlot)
    (hreg : (fastPoleRatio g (fastExtension D)).Regular (y, w)) :
    (fastPoleRatio g (fastExtension D)).Regular (z, w) ∧
      ‖(fastPoleRatio g (fastExtension D)).value (z, w) -
        (fastPoleRatio g (fastExtension D)).value (y, w)‖ ≤
      ‖(fastPoleRatio g (fastExtension D)).value (y, w)‖ * ‖z - y‖ / κ.slot := by
  have hN := small_corrections_small g κ (fastExtension D) y hy w
  have hZ := small_corrections_small g κ (fastExtension D) z hz w
  have hsumN : ∑ t, ‖(fastPoleRatio g (fastExtension D)).numerator t w‖ ≤ 1 / (8 * κ.slot) := by
    simpa [fastPoleRatio] using small_theta_sum_le g κ 0
  have hsumD : ∑ t, ‖(fastPoleRatio g (fastExtension D)).denominator t w‖ ≤ 1 / (8 * κ.slot) := by
    simpa [fastPoleRatio, otherMixedClock] using small_theta_sum_le g κ 1
  exact ratioMotion_abstract (fastPoleRatio g (fastExtension D)) κ.slot κ.slot_pos y z w
    hN.1 hN.2 hZ.1 hZ.2 hsumN hsumD hinv hreg

/-- On the doubled chart ball the ratio unit is at least `A₀/A₁ e^{-3B}`. -/
private theorem small_ratioUnit_lower_ball {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (w : ComplexSpace n) (hw : w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)) :
    g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * κ.backgroundBound) ≤
      ‖g.ratioUnit (fastExtension D) w‖ := by
  have h0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have h1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hB0 := κ.ball_background w hw (g.leadingNode 0)
  have hB1 := κ.ball_background w hw (g.leadingNode 1)
  have hBk := κ.ball_background w hw g.ratioNode
  have hreal : -3 * κ.backgroundBound ≤
      ((fastExtension D).background w (g.leadingNode 0) -
        (fastExtension D).background w (g.leadingNode 1) -
        (fastExtension D).background w g.ratioNode).re := by
    have h0' := (Complex.abs_re_le_norm _).trans hB0
    have h1' := (Complex.abs_re_le_norm _).trans hB1
    have hk' := (Complex.abs_re_le_norm _).trans hBk
    have h0lo : -κ.backgroundBound ≤ ((fastExtension D).background w (g.leadingNode 0)).re :=
      (abs_le.mp h0').1
    have h1hi : ((fastExtension D).background w (g.leadingNode 1)).re ≤ κ.backgroundBound :=
      (abs_le.mp h1').2
    have hkhi : ((fastExtension D).background w g.ratioNode).re ≤ κ.backgroundBound :=
      (abs_le.mp hk').2
    simp only [Complex.sub_re]
    linarith [h0lo, h1hi, hkhi]
  dsimp [MixedUnbalancedGeometry.ratioUnit, otherMixedClock]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos h0 h1), Complex.norm_exp]
  gcongr

/-- The coefficient room of the presentations lies in the coefficient room of the analytic records. -/
private theorem small_coefficientRoom_sub {G : MixedTreeCoefficients S} :
    smallCoefficientRoom G ⊆ mixedSmallCoefficientRoom G
      (64 * mixedContourBase (mixedRoomData S)) := by
  intro pt hpt
  let β := mixedContourBase (mixedRoomData S)
  have hβ : 1 ≤ β := one_le_mixedContourBase (mixedRoomData S)
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  change pt ∈ mixedCoefficientBox S (2 * G.amplitude / (128 * β))
    (2 * G.inputRadius / (128 * β)) (2 * G.parameterRadius / (128 * β)) at hpt
  change pt ∈ mixedCoefficientBox S (2 * G.amplitude / (64 * β))
    (2 * G.inputRadius / (64 * β)) (2 * G.parameterRadius / (64 * β))
  rcases hpt with ⟨ha, hi, hs, hp⟩
  have hden₁ : 0 < 128 * β := by positivity
  have hden₂ : 0 < 64 * β := by positivity
  have hrA : 2 * G.amplitude / (128 * β) ≤ 2 * G.amplitude / (64 * β) := by
    rw [div_le_div_iff₀ hden₁ hden₂]
    nlinarith [G.amplitude_positive, hβ]
  have hrI : 2 * G.inputRadius / (128 * β) ≤ 2 * G.inputRadius / (64 * β) := by
    rw [div_le_div_iff₀ hden₁ hden₂]
    nlinarith [G.input_positive, hβ]
  have hrP : 2 * G.parameterRadius / (128 * β) ≤
      2 * G.parameterRadius / (64 * β) := by
    rw [div_le_div_iff₀ hden₁ hden₂]
    nlinarith [G.parameter_positive, hβ]
  exact ⟨ha.trans_le hrA, hi.trans_le hrA, hs.trans_le hrI, hp.trans_le hrP⟩

/-- With the inverse slot at most `2^(2-p)`, the bin's truncation degree keeps the inverse ratio inside the frozen
Gevrey budget, on the doubled chart ball. -/
private theorem small_frozen_gevrey {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (p : ℤ)
    (w : ComplexSpace n) (hw : w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)) (c0 : ℂ)
    (hc0 : ‖c0‖ ≤ (2 : ℝ) ^ (2 - p)) :
    (fastGevreyDegree κ.gevrey p : ℝ) * ‖c0‖ * (5 / 3) ≤
      ‖g.ratioUnit (fastExtension D) w‖ * geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio := by
  have hunit := small_ratioUnit_lower_ball g κ w hw
  have hsmall := κ.gevrey_small
  have hgev := κ.gevrey_pos
  have hpp : 0 < (2 : ℝ) ^ p := zpow_pos (by norm_num) _
  have hdeg : (fastGevreyDegree κ.gevrey p : ℝ) ≤ κ.gevrey * (2 : ℝ) ^ p :=
    Nat.floor_le (by positivity)
  have h22 : (2 : ℝ) ^ p * (2 : ℝ) ^ (2 - p) = 4 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hprod : (fastGevreyDegree κ.gevrey p : ℝ) * ‖c0‖ ≤ 4 * κ.gevrey := by
    calc (fastGevreyDegree κ.gevrey p : ℝ) * ‖c0‖ ≤ κ.gevrey * (2 : ℝ) ^ p * (2 : ℝ) ^ (2 - p) :=
          mul_le_mul hdeg hc0 (norm_nonneg _) (by positivity)
      _ = 4 * κ.gevrey := by rw [mul_assoc, h22]; ring
  have hR : 0 < g.leadingCoeff 0 / g.leadingCoeff 1 := div_pos (g.leading_pos 0) (g.leading_pos 1)
  have he : 0 < Real.exp (3 * κ.backgroundBound) := Real.exp_pos _
  have hee : Real.exp (-3 * κ.backgroundBound) * Real.exp (3 * κ.backgroundBound) = 1 := by
    rw [← Real.exp_add]; simp
  set Cut := geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio with hCut
  have hCut0 : 0 ≤ Cut := by
    have : 0 < g.leadingCoeff 0 / g.leadingCoeff 1 * Cut := by
      have : 0 < 64 * κ.gevrey * Real.exp (3 * κ.backgroundBound) := by positivity
      linarith
    exact (pos_of_mul_pos_right this hR.le).le
  -- gevrey ≤ (A₀/A₁) e^{-3B} Cut / 64
  have hg : 64 * κ.gevrey ≤ g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * κ.backgroundBound) * Cut := by
    have h1 : 64 * κ.gevrey * Real.exp (3 * κ.backgroundBound) * Real.exp (-3 * κ.backgroundBound) ≤
        g.leadingCoeff 0 / g.leadingCoeff 1 * Cut * Real.exp (-3 * κ.backgroundBound) :=
      mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
    have h2 : 64 * κ.gevrey * Real.exp (3 * κ.backgroundBound) * Real.exp (-3 * κ.backgroundBound) =
        64 * κ.gevrey := by
      rw [mul_assoc, mul_comm (Real.exp _) (Real.exp _), hee, mul_one]
    nlinarith
  have hu : g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * κ.backgroundBound) * Cut ≤
      ‖g.ratioUnit (fastExtension D) w‖ * Cut := mul_le_mul_of_nonneg_right hunit hCut0
  nlinarith

/-- The stage-true room of slot radius `κ.slot` lies in the stage-true wide room of slot radius `7/8 κ.slot`. -/
private theorem small_narrow_sub_wide74 {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G) (ν : ℝ) (p : ℤ) :
    smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p ⊆
      smallPresWideRoom G g (fastChartData A) κ.cutoff (7 / 8 * κ.slot) ν true p := by
  intro y hy
  obtain ⟨hOrd, hCoef, hSlots, hnum, hden, -, hFloor⟩ := hy
  refine ⟨hOrd, small_coefficientRoom_sub hCoef, ?_, hnum, hden, ?_, hFloor⟩
  · intro t
    exact (hSlots t).trans (by linarith [κ.slot_pos])
  · intro h
    cases h

/-- On twice the slot polydisc, with the unit floor, the numerator factor and the denominator correction are nonzero. -/
private theorem small_factors_ne {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (hz : ∀ t, ‖z.1 t‖ ≤ 2 * κ.slot)
    (hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) z.2‖) :
    g.ratioUnit (fastExtension D) z.2 *
        (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t z.2 * z.1 t) ≠ 0 ∧
      1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t z.2 * z.1 t ≠ 0 := by
  have hcorr := small_corrections_small g κ (fastExtension D) z.1 hz z.2
  have hne : ∀ s : ℂ, ‖s‖ ≤ 1 / 4 → (1 : ℂ) + s ≠ 0 := by
    intro s hs h0
    have : s = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at hs
    norm_num at hs
  have hunit : g.ratioUnit (fastExtension D) z.2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfloor
    linarith [κ.cutoff_pos]
  exact ⟨mul_ne_zero hunit (hne _ hcorr.1), hne _ hcorr.2⟩

/-- At a band point whose slots lie in twice the slot polydisc, before the retirement node, the retained ratio is at
least `3/5` of the ratio unit times the ratio node's scale. -/
private theorem small_ratio_norm_lower {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ)
    (hj : j ≤ g.retirementNode.val) (x : ComplexSpace (n + k))
    (hslot : ∀ t, ‖((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 t‖ ≤ 2 * κ.slot) :
    3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
        ‖flagScales (fastExtension D) x g.ratioNode‖ ≤
      ‖(fastPoleRatio g (fastExtension D)).value
        ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖ := by
  classical
  set B := smallBasePres g (fastChartData A) ν hν with hB
  set Q := fastPoleRatio g (fastExtension D) with hQ
  set y := B.pointAt j x with hy
  obtain ⟨hN, hDn⟩ := small_corrections_small g κ (fastExtension D) y.1 hslot y.2
  have hlate : ¬ B.Early j Q.inverseSlot := by
    have h : flagFirstIndex (B.exponent Q.inverseSlot) = g.retirementNode.val :=
      small_inverse_slot_firstIndex g ν hν
    unfold FlagPresentation.Early
    omega
  have hyinv : y.1 Q.inverseSlot = B.argument Q.inverseSlot x := by
    simp [hy, FlagPresentation.pointAt, hlate]
  have hZ := smallPreChart_inverse_mul_scale g ν hν x
  set Z := flagScales (fastExtension D) x g.ratioNode with hZdef
  have hyZ : y.1 Q.inverseSlot * Z = 1 := by rw [hyinv]; exact hZ
  have hN1 : 3 / 4 ≤ ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑ t, Q.numerator t y.2 * y.1 t))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hD2 : ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ ≤ 5 / 4 := by
    have := norm_add_le (1 : ℂ) (∑ t, Q.denominator t y.2 * y.1 t)
    rw [norm_one] at this
    linarith
  have hD1 : 3 / 4 ≤ ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑ t, Q.denominator t y.2 * y.1 t))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hval : ‖Q.value y‖ = ‖Q.unit y.2‖ * ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ * ‖Z‖ /
      ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := by
    have hinv : y.1 Q.inverseSlot = Z⁻¹ := eq_inv_of_mul_eq_one_left hyZ
    show ‖Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t))‖ = _
    rw [hinv, norm_div, norm_mul, norm_mul, norm_inv]
    field_simp
  have hDpos : 0 < ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := by linarith
  have hy2 : y.2 = complexOrdinaryPart x := by simp [hy, FlagPresentation.pointAt]
  have hunitEq : Q.unit y.2 = g.ratioUnit (fastExtension D) (complexOrdinaryPart x) := by
    rw [hy2]; rfl
  show 3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ * ‖Z‖ ≤ ‖Q.value y‖
  rw [hval, le_div_iff₀ hDpos, hunitEq]
  have hU0 : 0 ≤ ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ := norm_nonneg _
  have hZn : 0 ≤ ‖Z‖ := norm_nonneg _
  have h1 : 3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ * ‖Z‖ *
      ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ ≤
      3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ * ‖Z‖ * (5 / 4) := by gcongr
  have h2 : ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ * (3 / 4) * ‖Z‖ ≤
      ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
        ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ * ‖Z‖ := by gcongr
  nlinarith

/-- The inverse ratio is the reciprocal of the retained ratio. -/
private theorem small_inverseRatio_eq_inv {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    smallInverseRatio g (fastExtension D) y = ((fastPoleRatio g (fastExtension D)).value y)⁻¹ := by
  simp only [smallInverseRatio, RationalPoleRatio.value, fastPoleRatio, inv_div]

set_option maxHeartbeats 8000000 in
/-- After the ratio node and before retirement, the transition is a Cauchy estimate on a fixed polydisc about the
band-`j + 1` point with the inverse slot frozen at its value (late at both bands), where the frozen value is bounded
independently of the bin (`smallValue_true_uniform_bound`). Source: `08-mixed.tex:646–675,1166–1183`. -/
private theorem smallBin_true_at {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a))
    (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m) (hbefore : j < g.retirementNode.val) (α : Space j) (cut : ℝ) :
    ∃ (Nw : ℕ) (Cst ρ M : ℝ), 0 ≤ Cst ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (p : ℤ) (terms : Finset ℝ), (∀ a ∈ terms, a < cut) →
        (∀ a, a < cut → (∃ β, (smallBasePres g (fastChartData A) ν hν).Matches (j + 1) hj (Fin.snoc α a) β) →
          a ∈ terms) →
        ∀ (x : ComplexSpace (n + k)) (W : ℝ), 1 ≤ W →
          (smallBasePres g (fastChartData A) ν hν).pointAt j x ∈
            smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p →
          complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
          binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
          (∀ t, (smallBasePres g (fastChartData A) ν hν).Current j t →
            ‖(smallBasePres g (fastChartData A) ν hν).argument t x‖ ≤ ρ / 4) →
          (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).shifted (j + 1) t x‖ ≤ W) →
          ‖((smallBasePres g (fastChartData A) ν hν).withRoomValue
                (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
                (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
                (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)
                (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν true p)
                  (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true p))).extract j hj.le α x -
              ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                  (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
                  (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
                  (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)
                  (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν true p)
                    (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true p))).extract (j + 1) hj
                  (Fin.snoc α a) x‖ ≤
            Cst * M * (W / ρ) ^ Nw *
              ∑ q ∈ (smallBasePres g (fastChartData A) ν hν).droppedPairs j hj α cut
                  ((smallBasePres g (fastChartData A) ν hν).transitionDegree j hj α cut),
                ‖Complex.exp (-((smallBasePres g (fastChartData A) ν hν).nodeExponent j hj (q.1 + q.2) : ℂ) *
                  flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
  classical
  let P := smallBasePres g (fastChartData A) ν hν
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  obtain ⟨M₀, hM₀, hval⟩ := smallValue_true_uniform_bound g G I κ word ν hν
  obtain ⟨Nw, Cst, hCst, hrooms⟩ := (FlagPresentation.extract_transition_bound_deg_rooms P j hj α cut).2
  let ρ : ℝ := min 1 ((3 / 4) * κ.slot)
  have hρpos : 0 < ρ := lt_min (by norm_num) (mul_pos (by norm_num) κ.slot_pos)
  have hρle : ρ ≤ 1 := min_le_left _ _
  have hρslot : ρ ≤ (3 / 4) * κ.slot := min_le_right _ _
  refine ⟨Nw, Cst, ρ, M₀, hCst, hρpos, hρle, ?_⟩
  intro p terms htermsCut htermsCover x W hW hptj_mem hball hbin harg hshift
  have hfirst : flagFirstIndex (P.exponent i0) = g.retirementNode.val := small_inverse_slot_firstIndex g ν hν
  have hnotEj : ¬ P.Early j i0 := by
    unfold FlagPresentation.Early
    rw [hfirst]
    omega
  have hnotE1 : ¬ P.Early (j + 1) i0 := by
    unfold FlagPresentation.Early
    rw [hfirst]
    omega
  let narrow := smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p
  let wide := smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p
  let v := smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p
  have hvWide : AnalyticOnNhd ℂ v wide := smallValue_analytic_wide G g I κ word ν true p
  have hwide : IsOpen wide := smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p
  have hnarrow : IsOpen narrow := smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p
  have hvNarrow : AnalyticOnNhd ℂ v narrow :=
    AnalyticOnNhd.mono hvWide (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true p)
  have hptj := hptj_mem
  obtain ⟨hOrd, hCoef, hSlots, -, -, -, hFloor⟩ := hptj
  have hy2j : (P.pointAt j x).2 = complexOrdinaryPart x := by simp [FlagPresentation.pointAt]
  have hy21 : (P.pointAt (j + 1) x).2 = complexOrdinaryPart x := by simp [FlagPresentation.pointAt]
  have hc0_ptj : (P.pointAt j x).1 i0 = P.argument i0 x := by simp [FlagPresentation.pointAt, hnotEj]
  have hc0_pt1 : (P.pointAt (j + 1) x).1 i0 = P.argument i0 x := by simp [FlagPresentation.pointAt, hnotE1]
  let c0 : ℂ := P.argument i0 x
  have hc0_le : ‖c0‖ ≤ (2 : ℝ) ^ (2 - p) := small_inverse_argument_bin_le g ν hν p x hbin
  have hball2 : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.closedBall_subset_closedBall (by nlinarith [κ.radius_pos]) hball
  have hcenter_slot : ∀ t, ‖(P.pointAt (j + 1) x).1 t‖ < κ.slot := by
    intro t
    by_cases hE : P.Early (j + 1) t
    · have h0 : (P.pointAt (j + 1) x).1 t = 0 := by simp [FlagPresentation.pointAt, hE]
      simpa [h0] using κ.slot_pos
    · have hnotj : ¬ P.Early j t := fun h => hE ((P.early_succ_iff j t).mpr (Or.inl h))
      have hsame : (P.pointAt (j + 1) x).1 t = (P.pointAt j x).1 t := by
        simp [FlagPresentation.pointAt, hE, hnotj]
      simpa [hsame] using hSlots t
  let room : Set ((Fin P.count → ℂ) × ComplexSpace n) := {z | (Function.update z.1 i0 c0, z.2) ∈ wide}
  let Gf : (Fin P.count → ℂ) × ComplexSpace n → ℂ := fun z => v (Function.update z.1 i0 c0, z.2)
  have hclamp_cont : Continuous (fun z : (Fin P.count → ℂ) × ComplexSpace n =>
      (Function.update z.1 i0 c0, z.2)) := fast_coord_update_continuous i0 c0
  have hroom : IsOpen room := hwide.preimage hclamp_cont
  have hfreeze : AnalyticOnNhd ℂ (fun X : Fin P.count → ℂ => Function.update X i0 c0) Set.univ :=
    fast_coord_update_analytic i0 c0
  have hG : AnalyticOnNhd ℂ Gf room := by
    intro z hz
    have hclampAt : AnalyticAt ℂ (fun w : (Fin P.count → ℂ) × ComplexSpace n =>
        (Function.update w.1 i0 c0, w.2)) z :=
      AnalyticAt.prod (AnalyticAt.comp_of_eq (hfreeze z.1 (Set.mem_univ _)) analyticAt_fst rfl) analyticAt_snd
    have hzW : (Function.update z.1 i0 c0, z.2) ∈ wide := by simpa [room] using hz
    exact AnalyticAt.comp_of_eq (hvWide _ hzW) hclampAt rfl
  have hpoly : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = (P.pointAt (j + 1) x).2 →
      (∀ t, ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ ≤ ρ) → y ∈ room ∧ ‖Gf y‖ ≤ M₀ := by
    intro y hy2 hdist
    let z : (Fin P.count → ℂ) × ComplexSpace n := (Function.update y.1 i0 c0, y.2)
    have hz2 : z.2 = complexOrdinaryPart x := by simpa [z, hy2] using hy21
    have hz_inv : z.1 i0 = c0 := Function.update_self i0 c0 y.1
    have hslot74 : ∀ t, ‖z.1 t‖ ≤ (7 / 4) * κ.slot := by
      intro t
      by_cases ht : t = i0
      · rw [ht, hz_inv]
        have := hc0_ptj ▸ hSlots i0
        exact this.le.trans (by nlinarith [κ.slot_pos])
      · have hz1 : z.1 t = y.1 t := Function.update_of_ne ht c0 y.1
        rw [hz1]
        have hle : ‖y.1 t‖ ≤ ‖(P.pointAt (j + 1) x).1 t‖ + ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ := by
          have := norm_add_le ((P.pointAt (j + 1) x).1 t) (y.1 t - (P.pointAt (j + 1) x).1 t)
          rwa [add_sub_cancel] at this
        have := hcenter_slot t
        have := hdist t
        linarith
    have hslot2 : ∀ t, ‖z.1 t‖ ≤ 2 * κ.slot := fun t => (hslot74 t).trans (by nlinarith [κ.slot_pos])
    have hOrdZ : z.2 ∈ (fastChartData A).ordinaryDomain := by rw [hz2, ← hy2j]; exact hOrd
    have hCoefZ : fastCoefficientPoint (fastChartData A) z.2 ∈ smallCoefficientRoom G := by
      rw [hz2, ← hy2j]; exact hCoef
    have hFloorZ : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) z.2‖ := by rw [hz2, ← hy2j]; exact hFloor
    have hgev := small_frozen_gevrey g κ p z.2 (by rw [hz2]; exact hball2) c0 hc0_le
    have hgev' : (fastGevreyDegree κ.gevrey p : ℝ) * ‖z.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ *
        (5 / 3) ≤ ‖g.ratioUnit (fastExtension D) z.2‖ *
          geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio := by
      have : z.1 (fastPoleRatio g (fastExtension D)).inverseSlot = c0 := hz_inv
      rw [this]; exact hgev
    have hvalz : ‖v z‖ ≤ M₀ := hval p z hOrdZ hCoefZ hslot74 hFloorZ hgev'
    have hfac := small_factors_ne g κ z hslot2 hFloorZ
    have hzwide : z ∈ wide := by
      refine ⟨hOrdZ, small_coefficientRoom_sub hCoefZ, ?_, hfac.1, hfac.2, ?_, hFloorZ⟩
      · intro t
        exact lt_of_le_of_lt (hslot74 t) (by nlinarith [κ.slot_pos])
      · intro hs
        cases hs
    exact ⟨hzwide, hvalz⟩
  have hargρ : ∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρ / 4 := harg
  have hbound := hrooms room hroom Gf hG terms htermsCut htermsCover x M₀ ρ W hρpos hρle hW hpoly hargρ hshift
  have hptj_wide : P.pointAt j x ∈ wide :=
    smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true p hptj_mem
  have hsame1 : Function.update (P.pointAt (j + 1) x).1 i0 c0 = (P.pointAt (j + 1) x).1 :=
    Function.update_eq_self_iff.mpr hc0_pt1.symm
  have hpt1_wide : P.pointAt (j + 1) x ∈ wide := by
    have hmem := (hpoly (P.pointAt (j + 1) x) rfl (fun t => by rw [sub_self, norm_zero]; exact hρpos.le)).1
    have h2 : (Function.update (P.pointAt (j + 1) x).1 i0 c0, (P.pointAt (j + 1) x).2) ∈ wide := hmem
    rwa [hsame1] at h2
  have hexj := fast_extract_freeze P hwide hvWide i0 c0 hroom hG hnarrow hvNarrow j hj.le α x hnotEj hc0_ptj
    hptj_wide
  have hex1 (a : ℝ) := fast_extract_freeze P hwide hvWide i0 c0 hroom hG hnarrow hvNarrow (j + 1) hj
    (Fin.snoc α a) x hnotE1 hc0_pt1 hpt1_wide
  have hsum : ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
        (P.withRoomValue narrow hnarrow v hvNarrow).extract (j + 1) hj (Fin.snoc α a) x =
      ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
        (P.withRoomValue room hroom (fun z => v (Function.update z.1 i0 c0, z.2)) hG).extract (j + 1) hj
          (Fin.snoc α a) x :=
    Finset.sum_congr rfl (fun a _ => congrArg
      (fun s => Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) * s) (hex1 a))
  show ‖(P.withRoomValue narrow hnarrow v hvNarrow).extract j hj.le α x -
      ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
        (P.withRoomValue narrow hnarrow v hvNarrow).extract (j + 1) hj (Fin.snoc α a) x‖ ≤ _
  rw [hexj, hsum]
  exact hbound

/-- The constants of the stage-`false` transition absorb the Cauchy loss of the polydisc of radius `ρ (δ / W)^Np`. -/
private theorem fastBin_false_arith {Cst₀ M₀ W δ ρ Ssum : ℝ} {N₀ Nw₀ Np : ℕ} (hCst : 0 ≤ Cst₀) (hM : 0 ≤ M₀)
    (hS : 0 ≤ Ssum) (hW : 1 ≤ W) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hNp : N₀ ≤ Np) :
    Cst₀ * (M₀ * (2 * W) ^ N₀ * (δ / 2)⁻¹ ^ N₀) * (W / (ρ * (δ / W) ^ Np)) ^ Nw₀ * Ssum ≤
      Cst₀ * 4 ^ N₀ * M₀ * δ⁻¹ ^ Np * (W / (ρ * δ ^ Np)) ^ (N₀ + Nw₀ * (Np + 1)) * Ssum := by
  have hW0 : 0 < W := lt_of_lt_of_le one_pos hW
  have hq0 : 0 < ρ * δ ^ Np := mul_pos hρ (pow_pos hδ _)
  have hq1 : ρ * δ ^ Np ≤ 1 := mul_le_one₀ hρ1 (pow_nonneg hδ.le _) (pow_le_one₀ hδ.le hδ1)
  set X : ℝ := W / (ρ * δ ^ Np) with hX
  have hXW : W ≤ X := by
    rw [hX, le_div_iff₀ hq0]
    exact mul_le_of_le_one_right hW0.le hq1
  have hX1 : 1 ≤ X := hW.trans hXW
  have hX0 : 0 ≤ X := le_trans zero_le_one hX1
  have hdinv : 1 ≤ δ⁻¹ := one_le_inv₀ hδ |>.mpr hδ1
  -- the Cauchy ratio of the polydisc
  have hratio : W / (ρ * (δ / W) ^ Np) ≤ X ^ (Np + 1) := by
    have heq : W / (ρ * (δ / W) ^ Np) = W ^ (Np + 1) / (ρ * δ ^ Np) := by
      rw [div_pow]
      field_simp
      ring
    rw [heq, hX, div_pow]
    apply div_le_div_of_nonneg_left (pow_nonneg hW0.le _) (pow_pos hq0 _)
    calc (ρ * δ ^ Np) ^ (Np + 1) ≤ (ρ * δ ^ Np) ^ 1 :=
          pow_le_pow_of_le_one hq0.le hq1 (by omega)
      _ = ρ * δ ^ Np := pow_one _
  have hratio0 : 0 ≤ W / (ρ * (δ / W) ^ Np) := by positivity
  have hfront : (2 * W) ^ N₀ * (δ / 2)⁻¹ ^ N₀ ≤ 4 ^ N₀ * X ^ N₀ * δ⁻¹ ^ Np := by
    have h1 : (2 * W) ^ N₀ * (δ / 2)⁻¹ ^ N₀ = 4 ^ N₀ * W ^ N₀ * δ⁻¹ ^ N₀ := by
      rw [inv_div, ← mul_pow, ← mul_pow, ← mul_pow]
      congr 1
      field_simp
      ring
    rw [h1]
    have h2 : W ^ N₀ ≤ X ^ N₀ := pow_le_pow_left₀ hW0.le hXW _
    have h3 : δ⁻¹ ^ N₀ ≤ δ⁻¹ ^ Np := pow_le_pow_right₀ hdinv hNp
    have h4 : (0 : ℝ) ≤ 4 ^ N₀ := by positivity
    have h5 : 0 ≤ δ⁻¹ ^ N₀ := by positivity
    have h6 : 0 ≤ X ^ N₀ := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 h4) h3 h5 (mul_nonneg h4 h6)
  have hback : (W / (ρ * (δ / W) ^ Np)) ^ Nw₀ ≤ X ^ (Nw₀ * (Np + 1)) := by
    rw [pow_mul']
    exact pow_le_pow_left₀ hratio0 hratio _
  have hstep : Cst₀ * M₀ * ((2 * W) ^ N₀ * (δ / 2)⁻¹ ^ N₀) * (W / (ρ * (δ / W) ^ Np)) ^ Nw₀ * Ssum ≤
      Cst₀ * M₀ * (4 ^ N₀ * X ^ N₀ * δ⁻¹ ^ Np) * X ^ (Nw₀ * (Np + 1)) * Ssum := by
    have hCM : 0 ≤ Cst₀ * M₀ := mul_nonneg hCst hM
    have hA : 0 ≤ (2 * W) ^ N₀ * (δ / 2)⁻¹ ^ N₀ := by positivity
    have hB : 0 ≤ (W / (ρ * (δ / W) ^ Np)) ^ Nw₀ := by positivity
    have hC : 0 ≤ Cst₀ * M₀ * (4 ^ N₀ * X ^ N₀ * δ⁻¹ ^ Np) := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hfront hCM) hback hB hC) hS
  have hfin : Cst₀ * M₀ * (4 ^ N₀ * X ^ N₀ * δ⁻¹ ^ Np) * X ^ (Nw₀ * (Np + 1)) * Ssum =
      Cst₀ * 4 ^ N₀ * M₀ * δ⁻¹ ^ Np * X ^ (N₀ + Nw₀ * (Np + 1)) * Ssum := by
    rw [pow_add]
    ring
  have hfirst : Cst₀ * (M₀ * (2 * W) ^ N₀ * (δ / 2)⁻¹ ^ N₀) * (W / (ρ * (δ / W) ^ Np)) ^ Nw₀ * Ssum =
      Cst₀ * M₀ * ((2 * W) ^ N₀ * (δ / 2)⁻¹ ^ N₀) * (W / (ρ * (δ / W) ^ Np)) ^ Nw₀ * Ssum := by ring
  rw [hfirst, ← hfin]
  exact hstep

/-- The retained radius is positive and at most `1/4`. -/
private theorem small_retainedRadius_bounds (S : MixedSpec) :
    0 < mixedRetainedRadius S ∧ mixedRetainedRadius S ≤ 1 / 4 := by
  have hneg : 0 ≤ mixedNegativeSlopeConstant S := by
    unfold mixedNegativeSlopeConstant
    positivity
  unfold mixedRetainedRadius
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

/-- The inverse-ratio radius of the retained sector is positive, at most `1/32`, and `8 (1 + σ)` times it is the
retained radius. -/
private theorem small_poleInverseRadius_bounds (S : MixedSpec) (ν : ℝ) :
    0 < smallPoleInverseRadius S ν ∧ smallPoleInverseRadius S ν ≤ 1 / 32 ∧
      8 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * smallPoleInverseRadius S ν = mixedRetainedRadius S := by
  obtain ⟨hR0, hR1⟩ := small_retainedRadius_bounds S
  have hσ : (0 : ℝ) ≤ mixedSmallSlopeShift S ν := Nat.cast_nonneg _
  unfold smallPoleInverseRadius
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · field_simp

/-- The sector of the retained ratio is the same for a complex number and its reciprocal. -/
private theorem small_sector_inv {c : ℂ} {θ : ℝ} (hc : c ≠ 0) (h : -(θ * ‖c‖) ≤ c.re) :
    -(θ * ‖c⁻¹‖) ≤ (c⁻¹).re := by
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [Complex.inv_re, norm_inv, Complex.normSq_eq_norm_sq]
  rw [div_eq_mul_inv, show -(θ * ‖c‖⁻¹) = -(θ * ‖c‖) * (‖c‖ ^ 2)⁻¹ by field_simp]
  exact mul_le_mul_of_nonneg_right h (by positivity)

set_option maxHeartbeats 8000000 in
/-- Before the ratio node the transition is a Cauchy estimate on the polydisc of radius `ρ (δ / W)^Np` about the
band-`j + 1` point, with the inverse slot frozen at its value (late at both bands): on that polydisc the retained ratio
moves by at most `δ / (16 M)` (`M` the lattice bound), so the frozen points lie in the stage-false wide room with the
lattice margin `δ / 2`, and the value there is bounded by `smallValue_false_frozen_bound`.
Source: `08-mixed.tex:589–597,646–675,1299–1303`. -/
private theorem smallBin_false_at {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a))
    (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m) (hjk : j ≤ g.ratioNode.val) (α : Space j) (cut : ℝ) :
    ∃ (Nw Np : ℕ) (Cst ρ M : ℝ), 0 ≤ Cst ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (p : ℤ) (terms : Finset ℝ), (∀ a ∈ terms, a < cut) →
        (∀ a, a < cut → (∃ β, (smallBasePres g (fastChartData A) ν hν).Matches (j + 1) hj (Fin.snoc α a) β) →
          a ∈ terms) →
        ∀ (x : ComplexSpace (n + k)) (W delta : ℝ), 1 ≤ W → 0 < delta → delta ≤ 1 →
          (smallBasePres g (fastChartData A) ν hν).pointAt j x ∈
            smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p →
          complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
          binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
          2 ≤ 3 * smallPoleInverseRadius S ν * ‖(fastPoleRatio g (fastExtension D)).value
            ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖ →
          -(9 / 32 * ‖(fastPoleRatio g (fastExtension D)).value
            ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖) ≤
            ((fastPoleRatio g (fastExtension D)).value
              ((smallBasePres g (fastChartData A) ν hν).pointAt j x)).re →
          (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value
            ((smallBasePres g (fastChartData A) ν hν).pointAt j x)) delta →
          ‖(fastPoleRatio g (fastExtension D)).value
            ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖ ≤ W →
          (∀ t, (smallBasePres g (fastChartData A) ν hν).Current j t →
            ‖(smallBasePres g (fastChartData A) ν hν).argument t x‖ ≤ ρ * (delta / W) ^ Np / 4) →
          (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).shifted (j + 1) t x‖ ≤ W) →
          ‖((smallBasePres g (fastChartData A) ν hν).withRoomValue
                (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
                (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
                (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p)
                (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν false p)
                  (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p))).extract j hj.le α x -
              ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                  (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
                  (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
                  (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p)
                  (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν false p)
                    (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p))).extract (j + 1) hj
                  (Fin.snoc α a) x‖ ≤
            Cst * M * delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw *
              ∑ q ∈ (smallBasePres g (fastChartData A) ν hν).droppedPairs j hj α cut
                  ((smallBasePres g (fastChartData A) ν hν).transitionDegree j hj α cut),
                ‖Complex.exp (-((smallBasePres g (fastChartData A) ν hν).nodeExponent j hj (q.1 + q.2) : ℂ) *
                  flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
  classical
  let P := smallBasePres g (fastChartData A) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let Mf : ℝ := (mixedRetainedLatticeBound S ν : ℝ) + 1
  have hMf1 : (1 : ℝ) ≤ Mf := by have : (0 : ℝ) ≤ mixedRetainedLatticeBound S ν := Nat.cast_nonneg _; linarith
  have hMfpos : (0 : ℝ) < Mf := lt_of_lt_of_le one_pos hMf1
  obtain ⟨M₀, N₀, hM₀, hcoef⟩ := smallValue_false_frozen_bound g G I κ word ν hν
  obtain ⟨Nw₀, Cst₀, hCst₀, hrooms⟩ := (FlagPresentation.extract_transition_bound_deg_rooms P j hj α cut).2
  let Np : ℕ := N₀ + 1
  let ρ : ℝ := min (κ.slot / 4) (κ.slot / (32 * Mf))
  have hslot := κ.slot_pos
  have hρpos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ4 : ρ ≤ κ.slot / 4 := min_le_left _ _
  have hρM : ρ ≤ κ.slot / (32 * Mf) := min_le_right _ _
  have hρ1 : ρ ≤ 1 := hρ4.trans (by linarith [κ.slot_le])
  refine ⟨N₀ + Nw₀ * (Np + 1), Np, Cst₀ * 4 ^ N₀, ρ, M₀, by positivity, hρpos, hρ1, ?_⟩
  intro p terms htermsCut htermsCover x W δ hW hδ hδ1 hx hball hbin hC2 hCsec hsep hCW harg hshift
  have hW0 : 0 < W := lt_of_lt_of_le one_pos hW
  obtain ⟨hsPIR0, hsPIR1, hsPIReq⟩ := small_poleInverseRadius_bounds S ν
  obtain ⟨hR0, hR1⟩ := small_retainedRadius_bounds S
  have hσ0 : (0 : ℝ) ≤ mixedSmallSlopeShift S ν := Nat.cast_nonneg _
  have hD1 : (1 : ℝ) ≤ mixedRateDenominator S := by exact_mod_cast I.costs.denominator_positive
  have hroomx := hx
  obtain ⟨hOrd, hCoef, hSlots, _hnum, _hden, hstage, hFloor⟩ := hroomx
  obtain ⟨hinv0, -, -, -, -⟩ := hstage rfl
  let i0 := Q.inverseSlot
  have hfirst : flagFirstIndex (P.exponent i0) = g.retirementNode.val := small_inverse_slot_firstIndex g ν hν
  have hrk := g.ratio_lt_retirement
  have hnotEj : ¬ P.Early j i0 := by unfold FlagPresentation.Early; rw [hfirst]; omega
  have hnotE1 : ¬ P.Early (j + 1) i0 := by unfold FlagPresentation.Early; rw [hfirst]; omega
  let c0 : ℂ := P.argument i0 x
  have hc0j : (P.pointAt j x).1 i0 = c0 := by simp [FlagPresentation.pointAt, hnotEj, c0]
  have hc01 : (P.pointAt (j + 1) x).1 i0 = c0 := by simp [FlagPresentation.pointAt, hnotE1, c0]
  let c : ℂ := Q.value (P.pointAt j x)
  have hcbig : 2 / (3 * smallPoleInverseRadius S ν) ≤ ‖c‖ := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hc64 : 64 / 3 ≤ ‖c‖ := by
    refine le_trans ?_ hcbig
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hslotj2 : ∀ t, ‖(P.pointAt j x).1 t‖ ≤ 2 * κ.slot := fun t => (hSlots t).le.trans (by linarith)
  have hball2 : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.closedBall_subset_closedBall (by nlinarith [κ.radius_pos]) hball
  have hcLower : 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) ≤ ‖c‖ := by
    have hlow := small_ratio_norm_lower g κ ν hν j (hjk.trans hrk.le) x hslotj2
    have hunit := small_ratioUnit_lower_ball g κ (complexOrdinaryPart x) hball2
    have hu : 4096 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ :=
      κ.cutoff_small.trans hunit
    have hZ : (2 : ℝ) ^ (p - 2) ≤ ‖flagScales (fastExtension D) x g.ratioNode‖ := hbin.1
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (p - 2) := (zpow_pos (by norm_num) _).le
    calc 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2)
        ≤ 3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
            ‖flagScales (fastExtension D) x g.ratioNode‖ := by gcongr
      _ ≤ ‖c‖ := hlow
  -- the polydisc radius
  let r : ℝ := ρ * (δ / W) ^ Np
  have hδW0 : 0 < δ / W := div_pos hδ hW0
  have hδW1 : δ / W ≤ 1 := (div_le_one hW0).mpr (hδ1.trans hW)
  have hpowle : (δ / W) ^ Np ≤ δ / W := pow_le_of_le_one hδW0.le hδW1 (by omega)
  have hrpos : 0 < r := mul_pos hρpos (pow_pos hδW0 _)
  have hr_le_ρ : r ≤ ρ := mul_le_of_le_one_right hρpos.le (pow_le_one₀ hδW0.le hδW1)
  have hr1 : r ≤ 1 := hr_le_ρ.trans hρ1
  have hWr : W * r ≤ ρ * δ := by
    calc W * r = ρ * (W * (δ / W) ^ Np) := by ring
      _ ≤ ρ * (W * (δ / W)) := by gcongr
      _ = ρ * δ := by field_simp
  -- frozen room and value
  let wide := smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p
  let narrow := smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p
  let v := smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p
  have hvWide : AnalyticOnNhd ℂ v wide := smallValue_analytic_wide G g I κ word ν false p
  have hwide : IsOpen wide := smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p
  have hnarrow : IsOpen narrow := smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p
  have hvNarrow : AnalyticOnNhd ℂ v narrow :=
    AnalyticOnNhd.mono hvWide (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p)
  let room : Set ((Fin P.count → ℂ) × ComplexSpace n) := {z | (Function.update z.1 i0 c0, z.2) ∈ wide}
  let Gf : (Fin P.count → ℂ) × ComplexSpace n → ℂ := fun z => v (Function.update z.1 i0 c0, z.2)
  have hclamp_cont : Continuous (fun z : (Fin P.count → ℂ) × ComplexSpace n =>
      (Function.update z.1 i0 c0, z.2)) := fast_coord_update_continuous i0 c0
  have hroom : IsOpen room := hwide.preimage hclamp_cont
  have hfreeze : AnalyticOnNhd ℂ (fun X : Fin P.count → ℂ => Function.update X i0 c0) Set.univ :=
    fast_coord_update_analytic i0 c0
  have hG : AnalyticOnNhd ℂ Gf room := by
    intro z hz
    have hclampAt : AnalyticAt ℂ (fun w : (Fin P.count → ℂ) × ComplexSpace n =>
        (Function.update w.1 i0 c0, w.2)) z :=
      AnalyticAt.prod (AnalyticAt.comp_of_eq (hfreeze z.1 (Set.mem_univ _)) analyticAt_fst rfl) analyticAt_snd
    have hzW : (Function.update z.1 i0 c0, z.2) ∈ wide := by simpa [room] using hz
    exact AnalyticAt.comp_of_eq (hvWide _ hzW) hclampAt rfl
  let Mval : ℝ := M₀ * (2 * W) ^ N₀ * (δ / 2)⁻¹ ^ N₀
  have hpoly : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = (P.pointAt (j + 1) x).2 →
      (∀ t, ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ ≤ r) → y ∈ room ∧ ‖Gf y‖ ≤ Mval := by
    rintro ⟨y1, y2⟩ hy2 hdist
    simp only at hy2 hdist
    subst hy2
    let zz : (Fin P.count → ℂ) × ComplexSpace n := (Function.update y1 i0 c0, (P.pointAt (j + 1) x).2)
    have hzz2 : zz.2 = (P.pointAt j x).2 := by simp [zz, FlagPresentation.pointAt]
    have hzzx : zz.2 = complexOrdinaryPart x := by simp [zz, FlagPresentation.pointAt]
    have hΔ : ∀ t, ‖zz.1 t - (P.pointAt j x).1 t‖ ≤ 2 * r := by
      intro t
      by_cases ht : t = i0
      · have h0 : zz.1 t - (P.pointAt j x).1 t = 0 := by
          rw [ht]
          calc zz.1 i0 - (P.pointAt j x).1 i0 = c0 - c0 :=
                congrArg₂ (· - ·) (Function.update_self i0 c0 y1) hc0j
            _ = 0 := sub_self _
        rw [h0, norm_zero]
        positivity
      · have hz1 : zz.1 t = y1 t := Function.update_of_ne ht c0 y1
        rw [hz1]
        have hu : ‖(P.pointAt (j + 1) x).1 t - (P.pointAt j x).1 t‖ ≤ r / 4 := by
          by_cases hE : P.Early j t
          · have hE1 : P.Early (j + 1) t := (P.early_succ_iff j t).mpr (Or.inl hE)
            have h0 : (P.pointAt (j + 1) x).1 t - (P.pointAt j x).1 t = 0 := by
              simp [FlagPresentation.pointAt, hE, hE1]
            rw [h0, norm_zero]
            positivity
          · by_cases hC : P.Current j t
            · have hE1 : P.Early (j + 1) t := (P.early_succ_iff j t).mpr (Or.inr hC)
              have h0 : (P.pointAt (j + 1) x).1 t - (P.pointAt j x).1 t = -P.argument t x := by
                simp [FlagPresentation.pointAt, hE, hE1]
              rw [h0, norm_neg]
              exact harg t hC
            · have hE1 : ¬ P.Early (j + 1) t := fun h => ((P.early_succ_iff j t).mp h).elim hE hC
              have h0 : (P.pointAt (j + 1) x).1 t - (P.pointAt j x).1 t = 0 := by
                simp [FlagPresentation.pointAt, hE, hE1]
              rw [h0, norm_zero]
              positivity
        have hsplit : y1 t - (P.pointAt j x).1 t =
            (y1 t - (P.pointAt (j + 1) x).1 t) + ((P.pointAt (j + 1) x).1 t - (P.pointAt j x).1 t) := by ring
        rw [hsplit]
        calc ‖(y1 t - (P.pointAt (j + 1) x).1 t) + ((P.pointAt (j + 1) x).1 t - (P.pointAt j x).1 t)‖
            ≤ ‖y1 t - (P.pointAt (j + 1) x).1 t‖ + ‖(P.pointAt (j + 1) x).1 t - (P.pointAt j x).1 t‖ :=
              norm_add_le _ _
          _ ≤ r + r / 4 := add_le_add (hdist t) hu
          _ ≤ 2 * r := by linarith
    have hΔn : ‖zz.1 - (P.pointAt j x).1‖ ≤ 2 * r := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hΔ
    have hslotz : ∀ t, ‖zz.1 t‖ ≤ 3 / 2 * κ.slot := by
      intro t
      have h1 : ‖zz.1 t‖ ≤ ‖(P.pointAt j x).1 t‖ + ‖zz.1 t - (P.pointAt j x).1 t‖ := by
        have := norm_add_le ((P.pointAt j x).1 t) (zz.1 t - (P.pointAt j x).1 t)
        rwa [add_sub_cancel] at this
      linarith [hSlots t, hΔ t]
    have hslotz2 : ∀ t, ‖zz.1 t‖ ≤ 2 * κ.slot := fun t => (hslotz t).trans (by linarith)
    have hinvEq : zz.1 Q.inverseSlot = (P.pointAt j x).1 Q.inverseSlot :=
      (Function.update_self i0 c0 y1).trans hc0j.symm
    have hRegx : Q.Regular ((P.pointAt j x).1, (P.pointAt j x).2) := ⟨hinv0, _hden⟩
    obtain ⟨hRegZ, hmove⟩ := small_ratio_motion g κ (P.pointAt j x).1 zz.1 (P.pointAt j x).2 hslotj2 hslotz2
      hinvEq hRegx
    let cz : ℂ := Q.value zz
    have hmove' : ‖cz - c‖ ≤ ‖c‖ * ‖zz.1 - (P.pointAt j x).1‖ / κ.slot := hmove
    have hdC : ‖cz - c‖ ≤ δ / (16 * Mf) := by
      calc ‖cz - c‖ ≤ ‖c‖ * ‖zz.1 - (P.pointAt j x).1‖ / κ.slot := hmove'
        _ ≤ W * (2 * r) / κ.slot := by gcongr
        _ = 2 * (W * r) / κ.slot := by ring
        _ ≤ 2 * (κ.slot * δ / (32 * Mf)) / κ.slot := by
            gcongr
            calc W * r ≤ ρ * δ := hWr
              _ ≤ κ.slot / (32 * Mf) * δ := mul_le_mul_of_nonneg_right hρM hδ.le
              _ = κ.slot * δ / (32 * Mf) := by ring
        _ = δ / (16 * Mf) := by field_simp; ring
    have hδM : δ / (16 * Mf) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hdC1 : ‖cz - c‖ ≤ 1 / 16 := hdC.trans hδM
    have hcz_lo : ‖c‖ - 1 / 16 ≤ ‖cz‖ := by
      have := norm_sub_norm_le c cz
      rw [norm_sub_rev] at this
      linarith
    have hcz_hi : ‖cz‖ ≤ 2 * W := by
      have := norm_sub_norm_le cz c
      linarith
    have hcz0 : cz ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hcz_lo
      linarith
    have hczpos : 0 < ‖cz‖ := norm_pos_iff.mpr hcz0
    have hre : c.re - ‖cz - c‖ ≤ cz.re := by
      have h1 := Complex.abs_re_le_norm (cz - c)
      rw [Complex.sub_re] at h1
      have := neg_abs_le (cz.re - c.re)
      linarith
    have hcz_sec3 : -(1 / 3 * ‖cz‖) ≤ cz.re := by nlinarith
    -- the inverse ratio at the frozen point
    let hz : ℂ := smallInverseRatio g (fastExtension D) zz
    have hhz : hz = cz⁻¹ := small_inverseRatio_eq_inv g zz
    have hhzn : ‖hz‖ = ‖cz‖⁻¹ := by rw [hhz, norm_inv]
    have hhzpos : 0 < ‖hz‖ := by rw [hhzn]; positivity
    have hhz_le : ‖hz‖ ≤ 2 * smallPoleInverseRadius S ν := by
      rw [hhzn]
      have hge : 1 / (2 * smallPoleInverseRadius S ν) ≤ ‖cz‖ := by
        have h2 : 1 / (2 * smallPoleInverseRadius S ν) ≤ 2 / (3 * smallPoleInverseRadius S ν) - 1 / 16 := by
          rw [div_sub' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      calc ‖cz‖⁻¹ ≤ (1 / (2 * smallPoleInverseRadius S ν))⁻¹ := inv_anti₀ (by positivity) hge
        _ = 2 * smallPoleInverseRadius S ν := by rw [one_div, inv_inv]
    have hhz_sec : -‖hz‖ / 3 ≤ hz.re := by
      have := small_sector_inv hcz0 hcz_sec3
      rw [hhz]
      linarith
    have hhz_bin : 8 * (fastCutoff κ.cutoff p : ℝ) * ‖hz‖ ≤ 1 / 4 + 8 * ‖hz‖ := by
      have hpp : 0 < (2 : ℝ) ^ p := zpow_pos (by norm_num) _
      have hp2 : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ p / 4 := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have hcut : (fastCutoff κ.cutoff p : ℝ) ≤ κ.cutoff * (2 : ℝ) ^ p + 1 := by
        simp only [fastCutoff, Nat.cast_add, Nat.cast_one]
        have := Nat.floor_le (show 0 ≤ κ.cutoff * (2 : ℝ) ^ p by positivity [κ.cutoff_pos])
        linarith
      have hczl : 3 / 5 * (4096 * κ.cutoff) * ((2 : ℝ) ^ p / 4) / 2 ≤ ‖cz‖ := by
        rw [← hp2]
        have : 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) / 2 ≤ ‖c‖ / 2 := by linarith
        linarith
      have hmain : 8 * (κ.cutoff * (2 : ℝ) ^ p) * ‖hz‖ ≤ 1 / 4 := by
        rw [hhzn, ← div_eq_mul_inv, div_le_iff₀ hczpos]
        have hcp := κ.cutoff_pos
        nlinarith
      have h8 : 0 ≤ 8 * ‖hz‖ := by positivity
      nlinarith
    have hbudget8 : 8 * ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) * ‖hz‖ ≤
        (mixedRateDenominator S : ℝ) := by
      have h1 : 8 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * ‖hz‖ ≤ 1 / 2 := by
        calc 8 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * ‖hz‖
            ≤ 8 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * (2 * smallPoleInverseRadius S ν) := by gcongr
          _ = 2 * mixedRetainedRadius S := by rw [← hsPIReq]; ring
          _ ≤ 1 / 2 := by linarith
      nlinarith
    have hsepZ : (smallPoleLattices S ν).Separated cz (δ / 2) := by
      intro i q
      have h0 := hsep i q
      have hmul : ((smallPoleLattices S ν).multiple i) ≤ Mf := by
        show (i.val : ℝ) + 1 ≤ (mixedRetainedLatticeBound S ν : ℝ) + 1
        have : i.val < mixedRetainedLatticeBound S ν := i.isLt
        have : (i.val : ℝ) ≤ mixedRetainedLatticeBound S ν := by exact_mod_cast this.le
        linarith
      have hmul0 : 0 ≤ (smallPoleLattices S ν).multiple i := ((smallPoleLattices S ν).multiple_positive i).le
      set Lq : ℂ := (((smallPoleLattices S ν).offset i + (smallPoleLattices S ν).period i * q : ℝ) : ℂ)
      set mu : ℂ := ((smallPoleLattices S ν).multiple i : ℂ)
      have hdecomp : mu * c - Lq = (mu * cz - Lq) - mu * (cz - c) := by ring
      have htri := norm_sub_le (mu * cz - Lq) (mu * (cz - c))
      rw [← hdecomp] at htri
      have hmn : ‖mu * (cz - c)‖ ≤ δ / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmul0]
        calc (smallPoleLattices S ν).multiple i * ‖cz - c‖ ≤ Mf * (δ / (16 * Mf)) :=
              mul_le_mul hmul hdC (norm_nonneg _) hMfpos.le
          _ = δ / 16 := by field_simp
          _ ≤ δ / 2 := by linarith
      linarith
    have hballZ : zz.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) := by rw [hzzx]; exact hball
    have hinvZ : zz.1 Q.inverseSlot ≠ 0 := by rw [hinvEq]; exact hinv0
    have hval := hcoef p (2 * W) (δ / 2) (by linarith) (by positivity) (by linarith) zz hballZ hslotz hinvZ
      hhz_le hhz_sec hbudget8 hcz_hi hsepZ
    -- membership of the frozen point in the stage-false wide room
    have hOrdZ : zz.2 ∈ (fastChartData A).ordinaryDomain := by rw [hzz2]; exact hOrd
    have hCoefZ : fastCoefficientPoint (fastChartData A) zz.2 ∈ smallCoefficientRoom G := by
      rw [hzz2]; exact hCoef
    have hFloorZ : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) zz.2‖ := by rw [hzz2]; exact hFloor
    have hfac := small_factors_ne g κ zz hslotz2 hFloorZ
    have hzzwide : zz ∈ wide := by
      refine ⟨hOrdZ, small_coefficientRoom_sub hCoefZ, ?_, hfac.1, hfac.2, ?_, hFloorZ⟩
      · intro t
        exact lt_of_le_of_lt (hslotz t) (by linarith)
      · intro _
        refine ⟨hinvZ, ?_, ?_, ?_, ⟨δ / 2, by positivity, hsepZ⟩⟩
        · have : 2 * smallPoleInverseRadius S ν < mixedRetainedRadius S := by
            rw [← hsPIReq]; nlinarith
          linarith
        · linarith
        · have hX : 0 ≤ ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) * ‖hz‖ := by positivity
          have hDpos : (0 : ℝ) < mixedRateDenominator S := by linarith
          nlinarith
    exact ⟨hzzwide, hval⟩
  have hbound := hrooms room hroom Gf hG terms htermsCut htermsCover x Mval r W hrpos hr1 hW hpoly harg hshift
  have hptj_wide : P.pointAt j x ∈ wide :=
    smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p hx
  have hsame1 : Function.update (P.pointAt (j + 1) x).1 i0 c0 = (P.pointAt (j + 1) x).1 :=
    Function.update_eq_self_iff.mpr hc01.symm
  have hpt1_wide : P.pointAt (j + 1) x ∈ wide := by
    have hmem := (hpoly (P.pointAt (j + 1) x) rfl
      (fun t => by rw [sub_self, norm_zero]; exact hrpos.le)).1
    have h2 : (Function.update (P.pointAt (j + 1) x).1 i0 c0, (P.pointAt (j + 1) x).2) ∈ wide := hmem
    rwa [hsame1] at h2
  have hexj := fast_extract_freeze P hwide hvWide i0 c0 hroom hG hnarrow hvNarrow j hj.le α x hnotEj hc0j
    hptj_wide
  have hex1 (a : ℝ) := fast_extract_freeze P hwide hvWide i0 c0 hroom hG hnarrow hvNarrow (j + 1) hj
    (Fin.snoc α a) x hnotE1 hc01 hpt1_wide
  have hS0 : 0 ≤ ∑ q ∈ P.droppedPairs j hj α cut (P.transitionDegree j hj α cut),
      ‖Complex.exp (-(P.nodeExponent j hj (q.1 + q.2) : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩)‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hgoal : ‖(P.withRoomValue narrow hnarrow v hvNarrow).extract j hj.le α x -
      ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
        (P.withRoomValue narrow hnarrow v hvNarrow).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
      Cst₀ * Mval * (W / r) ^ Nw₀ *
        ∑ q ∈ P.droppedPairs j hj α cut (P.transitionDegree j hj α cut),
          ‖Complex.exp (-(P.nodeExponent j hj (q.1 + q.2) : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
    have hsum : ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
          (P.withRoomValue narrow hnarrow v hvNarrow).extract (j + 1) hj (Fin.snoc α a) x =
        ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
          (P.withRoomValue room hroom (fun z => v (Function.update z.1 i0 c0, z.2)) hG).extract (j + 1) hj
            (Fin.snoc α a) x :=
      Finset.sum_congr rfl (fun a _ => congrArg
        (fun s => Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) * s) (hex1 a))
    rw [hexj, hsum]
    exact hbound
  exact hgoal.trans (fastBin_false_arith hCst₀ hM₀ hS0 hW hδ hδ1 hρpos hρ1 (by omega))

set_option maxHeartbeats 8000000 in
/-- The retirement head, read as a function of the chart point, has the transition bound of a fixed polydisc: its
truncation degree is fixed, so the radius does not shrink with the bin. Source: `08-mixed.tex:646–675,1166–1183`. -/
private theorem smallRetirementHead_extract_transition {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m)
    (α : Space j) (cut : ℝ) (N : ℕ) :
    ∃ (Nw : ℕ) (Cst ρ M : ℝ), 0 ≤ Cst ∧ 0 ≤ M ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (p : ℤ) (terms : Finset ℝ), (∀ a ∈ terms, a < cut) →
        (∀ a, a < cut → (∃ β, (smallBasePres g (fastChartData A) ν hν).Matches (j + 1) hj (Fin.snoc α a) β) →
          a ∈ terms) →
        ∀ (x : ComplexSpace (n + k)) (W : ℝ), 1 ≤ W →
          (smallBasePres g (fastChartData A) ν hν).pointAt j x ∈
            smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p →
          (∀ t, (smallBasePres g (fastChartData A) ν hν).Current j t →
            ‖(smallBasePres g (fastChartData A) ν hν).argument t x‖ ≤ ρ / 4) →
          (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).shifted (j + 1) t x‖ ≤ W) →
          ‖((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresWideRoom G g (fastChartData A) κ.cutoff (7 / 8 * κ.slot) ν true p)
              (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff (7 / 8 * κ.slot) ν true p)
              (smallRetirementHead g (fastChartData A) word κ.gevrey ν p N)
              (smallRetirement_analytic g G I κ word ν p N).1).extract j hj.le α x -
            ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
              ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                (smallPresWideRoom G g (fastChartData A) κ.cutoff (7 / 8 * κ.slot) ν true p)
                (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff (7 / 8 * κ.slot) ν true p)
                (smallRetirementHead g (fastChartData A) word κ.gevrey ν p N)
                (smallRetirement_analytic g G I κ word ν p N).1).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
            Cst * M * (W / ρ) ^ Nw *
              ∑ q ∈ (smallBasePres g (fastChartData A) ν hν).droppedPairs j hj α cut
                  ((smallBasePres g (fastChartData A) ν hν).transitionDegree j hj α cut),
                ‖Complex.exp (-((smallBasePres g (fastChartData A) ν hν).nodeExponent
                    j hj (q.1 + q.2) : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
  let P := smallBasePres g (fastChartData A) ν hν
  obtain ⟨M₀, hM₀, hval⟩ := smallRetirementHead_bound g G I κ word ν hν N
  obtain ⟨Nw, Cst, hCst, hrooms⟩ := (FlagPresentation.extract_transition_bound_deg_rooms P j hj α cut).2
  let ρ : ℝ := min 1 ((3 / 4) * κ.slot)
  have hρpos : 0 < ρ := lt_min (by norm_num) (mul_pos (by norm_num) κ.slot_pos)
  have hρle : ρ ≤ 1 := min_le_left _ _
  have hρslot : ρ ≤ (3 / 4) * κ.slot := min_le_right _ _
  refine ⟨Nw, Cst, ρ, M₀, hCst, hM₀, hρpos, hρle, ?_⟩
  intro p terms htermsCut htermsCover x W hW hxRoom harg hshift
  let W74 := smallPresWideRoom G g (fastChartData A) κ.cutoff (7 / 8 * κ.slot) ν true p
  let head := smallRetirementHead g (fastChartData A) word κ.gevrey ν p N
  have hpt := hxRoom
  obtain ⟨hOrd, hCoef, hSlots, -, -, -, hFloor⟩ := hpt
  have hy21 : (P.pointAt (j + 1) x).2 = (P.pointAt j x).2 := by simp [FlagPresentation.pointAt]
  have hcenter : ∀ t, ‖(P.pointAt (j + 1) x).1 t‖ < κ.slot := by
    intro t
    by_cases hE : P.Early (j + 1) t
    · have h0 : (P.pointAt (j + 1) x).1 t = 0 := by simp [FlagPresentation.pointAt, hE]
      simpa [h0] using κ.slot_pos
    · have hnotj : ¬ P.Early j t := fun h => hE ((P.early_succ_iff j t).mpr (Or.inl h))
      have hsame : (P.pointAt (j + 1) x).1 t = (P.pointAt j x).1 t := by
        simp [FlagPresentation.pointAt, hE, hnotj]
      simpa [hsame] using hSlots t
  have hpoly : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = (P.pointAt (j + 1) x).2 →
      (∀ t, ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ ≤ ρ) → y ∈ W74 ∧ ‖head y‖ ≤ M₀ := by
    intro y hy2 hdist
    have hsame : y.2 = (P.pointAt j x).2 := by rw [hy2, hy21]
    have hOrdY : y.2 ∈ (fastChartData A).ordinaryDomain := by rw [hsame]; exact hOrd
    have hCoefY : fastCoefficientPoint (fastChartData A) y.2 ∈ smallCoefficientRoom G := by
      rw [hsame]; exact hCoef
    have hFloorY : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ := by rw [hsame]; exact hFloor
    have hslotLt : ∀ t, ‖y.1 t‖ < 7 / 4 * κ.slot := by
      intro t
      have hle : ‖y.1 t‖ ≤ ‖(P.pointAt (j + 1) x).1 t‖ + ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ := by
        have := norm_add_le ((P.pointAt (j + 1) x).1 t) (y.1 t - (P.pointAt (j + 1) x).1 t)
        rwa [add_sub_cancel] at this
      have := hcenter t
      have := hdist t
      linarith
    have hslot2 : ∀ t, ‖y.1 t‖ ≤ 2 * κ.slot := fun t => (hslotLt t).le.trans (by nlinarith [κ.slot_pos])
    have hfac := small_factors_ne g κ y hslot2 hFloorY
    have hyW : y ∈ W74 := by
      refine ⟨hOrdY, small_coefficientRoom_sub hCoefY, ?_, hfac.1, hfac.2, ?_, hFloorY⟩
      · intro t
        have heq : 2 * (7 / 8 * κ.slot) = 7 / 4 * κ.slot := by ring
        rw [heq]
        exact hslotLt t
      · intro hs
        cases hs
    exact ⟨hyW, hval p y hOrdY hCoefY (fun t => (hslotLt t).le) hFloorY⟩
  exact hrooms W74
    (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff (7 / 8 * κ.slot) ν true p)
    head (smallRetirement_analytic g G I κ word ν p N).1
    terms htermsCut htermsCover x M₀ ρ W hρpos hρle hW hpoly harg hshift

set_option maxHeartbeats 8000000 in
/-- At retirement, the inverse-slot power of the tail extraction is at most a constant times the dropped exponentials
of degree `N`: the power `N + 1` of the current inverse slot is a Taylor-remainder dropped pair.
Source: `08-mixed.tex:646–675,1166–1183`. -/
private theorem smallRetirementTail_extract_charge {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m)
    (hjRet : j = g.retirementNode.val) (α : Space j) (cut : ℝ) (N : ℕ) :
    ∃ (Nw : ℕ) (Cst ρ : ℝ), 0 ≤ Cst ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (p : ℤ) (x : ComplexSpace (n + k)) (W : ℝ), 1 ≤ W →
        (smallBasePres g (fastChartData A) ν hν).pointAt j x ∈
          smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p →
        complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
        binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
        (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).shifted (j + 1) t x‖ ≤ W) →
        ‖((smallBasePres g (fastChartData A) ν hν).withRoomValue
            (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
            (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
            (fun y => y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^ (N + 1) *
              smallRetirementTail g (fastChartData A) word κ.gevrey ν p N y)
            (slotPow_mul_analytic (((smallRetirement_analytic g G I κ word ν p N).2).mono
              (small_narrow_sub_wide74 g G κ ν p)) (fastPoleRatio g (fastExtension D)).inverseSlot (N + 1))).extract
              j hj.le α x‖ ≤
          Cst * (W / ρ) ^ Nw *
            ∑ q ∈ (smallBasePres g (fastChartData A) ν hν).droppedPairs j hj α cut N,
              ‖Complex.exp (-(((smallBasePres g (fastChartData A) ν hν).nodeExponent j hj (q.1 + q.2) : ℝ) : ℂ) *
                flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
  classical
  let P := smallBasePres g (fastChartData A) ν hν
  obtain ⟨Mjet, ρ, hMjet, hρpos, hρle, hcoeff⟩ := smallRetirementTail_coeff_le g G I κ word ν hν N
  let matchSet := (P.matches_finite' j hj.le α).toFinset
  let Nw : ℕ := matchSet.sup (fun β => ∑ t, β t) + (N + 1)
  let Cst : ℝ := Mjet
  have hCst : 0 ≤ Cst := hMjet
  refine ⟨Nw, Cst, ρ, hCst, hρpos, hρle, ?_⟩
  intro p x W hW hpt hball hbin hshift
  let narrow := smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p
  have hnarrow : IsOpen narrow := smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  let tail := smallRetirementTail g (fastChartData A) word κ.gevrey ν p N
  have htail : AnalyticOnNhd ℂ tail narrow :=
    ((smallRetirement_analytic g G I κ word ν p N).2).mono (small_narrow_sub_wide74 g G κ ν p)
  let powTail : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
    fun y => y.1 i0 ^ (N + 1) * tail y
  have hpow : AnalyticOnNhd ℂ powTail narrow := slotPow_mul_analytic htail i0 (N + 1)
  show ‖(P.withRoomValue narrow hnarrow powTail hpow).extract j hj.le α x‖ ≤ _
  let c0 : ℂ := (P.pointAt j x).1 i0
  have hcur : P.Current j i0 := by
    have hfirst := small_inverse_slot_firstIndex g ν hν
    unfold FlagPresentation.Current
    rw [hfirst, hjRet]
  have hnotE : ¬ P.Early j i0 := P.not_early_of_current j i0 hcur
  have hc0arg : c0 = P.argument i0 x := by simp [c0, FlagPresentation.pointAt, hnotE]
  have hc0bin : ‖c0‖ ≤ (2 : ℝ) ^ (2 - p) := by
    rw [hc0arg]; exact small_inverse_argument_bin_le g ν hν p x hbin
  have hc0shift : c0 = P.shifted j i0 x := by
    rw [hc0arg]
    exact P.argument_eq_shifted' j i0 hnotE x
  have hdegM : ∀ β, P.Matches j hj.le α β → β i0 = 0 := fun β hβ => hβ.1 i0 hnotE
  have hfac : (P.withRoomValue narrow hnarrow powTail hpow).extract j hj.le α x =
      c0 ^ (N + 1) * (P.withRoomValue narrow hnarrow tail htail).extract j hj.le α x :=
    extract_mul_pow_factor P hnarrow htail i0 (N + 1) hpow hj.le α x hdegM hpt
  let Qt := P.withRoomValue narrow hnarrow tail htail
  have hfin : (Qt.matches_finite' j hj.le α).toFinset = matchSet := by
    dsimp only [Qt, matchSet]
    rfl
  have hexT : Qt.extract j hj.le α x =
      ∑ β ∈ matchSet, smallTaylorCoeff tail (P.pointAt j x) β * ∏ t, P.shifted j t x ^ β t := by
    rw [Qt.extract_eq_sum' j hj.le α x, hfin]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [FlagPresentation.withRoomValue_value P narrow hnarrow tail htail,
      FlagPresentation.withRoomValue_pointAt P narrow hnarrow tail htail,
      FlagPresentation.withRoomValue_shifted P narrow hnarrow tail htail]
    rfl
  let i1 : Fin P.count := i0
  let basis0 : Fin P.count → ℕ := (N + 1) • (Pi.single i1 (1 : ℕ) : Fin P.count → ℕ)
  have hbasis_apply : ∀ t : Fin P.count, basis0 t = if t = i1 then N + 1 else 0 := by
    intro t
    show ((N + 1) • (Pi.single i1 (1 : ℕ) : Fin P.count → ℕ)) t = _
    rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have hnodeB : P.nodeExponent j hj basis0 = ((N + 1 : ℕ) : ℝ) * P.exponent i1 ⟨j, hj⟩ := by
    unfold FlagPresentation.nodeExponent
    rw [Fintype.sum_eq_single i1 (fun t ht => by rw [hbasis_apply t, if_neg ht]; simp)]
    rw [hbasis_apply i1, if_pos rfl]
  let gβ : (Fin P.count → ℕ) → (Fin P.count → ℕ) × (Fin P.count → ℕ) := fun β => (β, basis0)
  have hinj : Set.InjOn gβ (↑matchSet) := by
    intro β1 _ β2 _ h
    exact congrArg Prod.fst h
  have hsub : matchSet.image gβ ⊆ P.droppedPairs j hj α cut N := by
    intro q hq
    obtain ⟨β, hβm, rfl⟩ := Finset.mem_image.mp hq
    exact dropped_pow_basis_mem P hj α cut N ((matches_mem_iff P j hj.le α β).mp hβm) hcur
  let Ssum : ℝ := ∑ q ∈ P.droppedPairs j hj α cut N,
    ‖Complex.exp (-((P.nodeExponent j hj (q.1 + q.2) : ℝ) : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩)‖
  have hsumImg : ∑ β ∈ matchSet,
      ‖Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
        flagScales (fastExtension D) x ⟨j, hj⟩)‖ ≤ Ssum := by
    have himage := Finset.sum_image
      (f := fun q : (Fin P.count → ℕ) × (Fin P.count → ℕ) =>
        ‖Complex.exp (-((P.nodeExponent j hj (q.1 + q.2) : ℝ) : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩)‖)
      (g := gβ) (s := matchSet) hinj
    rw [← himage]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
  have hbase : 1 ≤ W / ρ := (one_le_div hρpos).mpr (hρle.trans hW)
  have hW0 : 0 ≤ W := le_trans (by norm_num : (0 : ℝ) ≤ 1) hW
  have hρinv : 1 ≤ ρ⁻¹ := one_le_inv₀ hρpos |>.mpr hρle
  rw [hfac, hexT]
  calc ‖c0 ^ (N + 1) * ∑ β ∈ matchSet, smallTaylorCoeff tail (P.pointAt j x) β *
          ∏ t, P.shifted j t x ^ β t‖
      ≤ ‖c0 ^ (N + 1)‖ * ∑ β ∈ matchSet, ‖smallTaylorCoeff tail (P.pointAt j x) β *
          ∏ t, P.shifted j t x ^ β t‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ = ∑ β ∈ matchSet, ‖c0 ^ (N + 1)‖ *
          ‖smallTaylorCoeff tail (P.pointAt j x) β * ∏ t, P.shifted j t x ^ β t‖ := by
        rw [Finset.mul_sum]
    _ ≤ ∑ β ∈ matchSet, Cst * (W / ρ) ^ Nw *
          ‖Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
            flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
        refine Finset.sum_le_sum fun β hβ => ?_
        have hmatch : P.Matches j hj.le α β := (matches_mem_iff P j hj.le α β).mp hβ
        have hβ0 : β i0 = 0 := hmatch.1 i0 hnotE
        have hcoeffLe : ‖smallTaylorCoeff tail (P.pointAt j x) β‖ ≤ Mjet * ρ⁻¹ ^ ∑ t, β t :=
          hcoeff p (P.pointAt j x) β hpt (by simpa [FlagPresentation.pointAt] using hball)
            (by simpa [c0] using hc0bin) hβ0
        let degβ : ℕ := ∑ t, β t
        have hdegLe : degβ ≤ matchSet.sup (fun γ => ∑ t, γ t) := by
          simpa [degβ] using Finset.le_sup (f := fun γ => ∑ t, γ t) hβ
        have hdegNw : degβ + (N + 1) ≤ Nw := Nat.add_le_add_right hdegLe (N + 1)
        have hnode : P.nodeExponent j hj (β + basis0) =
            P.nodeExponent j hj β + ((N + 1 : ℕ) : ℝ) * P.exponent i1 ⟨j, hj⟩ := by
          rw [P.nodeExponent_add j hj β basis0, hnodeB]
        have hexp :
            Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
                flagScales (fastExtension D) x ⟨j, hj⟩) =
              Complex.exp (-((P.nodeExponent j hj β : ℝ) : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                Complex.exp (-((P.exponent i1 ⟨j, hj⟩ : ℝ) : ℂ) *
                  flagScales (fastExtension D) x ⟨j, hj⟩) ^ (N + 1) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_add, hnode]
          congr 1
          push_cast
          ring
        have hmonomial :
            c0 ^ (N + 1) * ∏ t, P.shifted j t x ^ β t =
              Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
                  flagScales (fastExtension D) x ⟨j, hj⟩) *
                (P.shifted (j + 1) i1 x ^ (N + 1) * ∏ t, P.shifted (j + 1) t x ^ β t) := by
          rw [hexp, hc0shift, P.shifted_eq_mul hj i1 x, P.prod_shifted_eq hj β x]
          ring
        have hrest : ‖P.shifted (j + 1) i1 x ^ (N + 1) * ∏ t, P.shifted (j + 1) t x ^ β t‖ ≤
            W ^ (degβ + (N + 1)) := by
          have h1 : ‖∏ t, P.shifted (j + 1) t x ^ β t‖ ≤ W ^ degβ := norm_prod_pow_le (fun t => hshift t) β
          have h2 : ‖P.shifted (j + 1) i1 x ^ (N + 1)‖ ≤ W ^ (N + 1) := by
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hshift i1) _
          calc ‖P.shifted (j + 1) i1 x ^ (N + 1) * ∏ t, P.shifted (j + 1) t x ^ β t‖
              = ‖P.shifted (j + 1) i1 x ^ (N + 1)‖ * ‖∏ t, P.shifted (j + 1) t x ^ β t‖ := norm_mul _ _
            _ ≤ W ^ (N + 1) * W ^ degβ := mul_le_mul h2 h1 (norm_nonneg _) (pow_nonneg hW0 _)
            _ = W ^ (degβ + (N + 1)) := by ring
        have hmonLe : ρ⁻¹ ^ degβ * W ^ (degβ + (N + 1)) ≤ (W / ρ) ^ (degβ + (N + 1)) := by
          rw [div_eq_mul_inv, mul_pow, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hW0 _)
          exact pow_le_pow_right₀ hρinv (Nat.le_add_right _ _)
        have hdegPow : (W / ρ) ^ (degβ + (N + 1)) ≤ (W / ρ) ^ Nw := pow_le_pow_right₀ hbase hdegNw
        have hnnExp : 0 ≤ ‖Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
            flagScales (fastExtension D) x ⟨j, hj⟩)‖ := norm_nonneg _
        calc ‖c0 ^ (N + 1)‖ * ‖smallTaylorCoeff tail (P.pointAt j x) β * ∏ t, P.shifted j t x ^ β t‖
            = ‖smallTaylorCoeff tail (P.pointAt j x) β‖ * ‖c0 ^ (N + 1) * ∏ t, P.shifted j t x ^ β t‖ := by
              rw [norm_mul (smallTaylorCoeff tail (P.pointAt j x) β), norm_mul (c0 ^ (N + 1))]
              ring
          _ = ‖smallTaylorCoeff tail (P.pointAt j x) β‖ *
                (‖Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
                  flagScales (fastExtension D) x ⟨j, hj⟩)‖ *
                  ‖P.shifted (j + 1) i1 x ^ (N + 1) * ∏ t, P.shifted (j + 1) t x ^ β t‖) := by
              rw [hmonomial, norm_mul]
          _ ≤ (Mjet * ρ⁻¹ ^ degβ) *
                (‖Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
                  flagScales (fastExtension D) x ⟨j, hj⟩)‖ * W ^ (degβ + (N + 1))) := by
              refine mul_le_mul hcoeffLe ?_ (mul_nonneg hnnExp (norm_nonneg _))
                (mul_nonneg hMjet (pow_nonneg (le_trans zero_le_one hρinv) _))
              exact mul_le_mul_of_nonneg_left hrest hnnExp
          _ = Cst * (ρ⁻¹ ^ degβ * W ^ (degβ + (N + 1))) *
                ‖Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
                  flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
              dsimp only [Cst]
              ring
          _ ≤ Cst * (W / ρ) ^ Nw *
                ‖Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
                  flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
              refine mul_le_mul_of_nonneg_right ?_ hnnExp
              exact mul_le_mul_of_nonneg_left (hmonLe.trans hdegPow) hCst
    _ = Cst * (W / ρ) ^ Nw * ∑ β ∈ matchSet,
          ‖Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
            flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by rw [← Finset.mul_sum]
    _ ≤ Cst * (W / ρ) ^ Nw * Ssum :=
        mul_le_mul_of_nonneg_left hsumImg (mul_nonneg hCst (pow_nonneg (div_nonneg hW0 hρpos.le) _))

/-- Passing to the next band only zeroes already-extracted slots, so a stage-true room point stays in the room. -/
private theorem small_pointAt_succ_mem_narrow {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (j : ℕ)
    (x : ComplexSpace (n + k))
    (hpt : (smallBasePres g (fastChartData A) ν hν).pointAt j x ∈
      smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p) :
    (smallBasePres g (fastChartData A) ν hν).pointAt (j + 1) x ∈
      smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
  classical
  let P := smallBasePres g (fastChartData A) ν hν
  obtain ⟨hOrd, hCoef, hSlots, -, -, -, hFloor⟩ := hpt
  have h2 : (P.pointAt (j + 1) x).2 = (P.pointAt j x).2 := by simp [FlagPresentation.pointAt]
  have hslot : ∀ t, ‖(P.pointAt (j + 1) x).1 t‖ < κ.slot := by
    intro t
    by_cases hE : P.Early (j + 1) t
    · have h0 : (P.pointAt (j + 1) x).1 t = 0 := by simp [FlagPresentation.pointAt, hE]
      simpa [h0] using κ.slot_pos
    · have hnotj : ¬ P.Early j t := fun h => hE ((P.early_succ_iff j t).mpr (Or.inl h))
      have hsame : (P.pointAt (j + 1) x).1 t = (P.pointAt j x).1 t := by
        simp [FlagPresentation.pointAt, hE, hnotj]
      simpa [hsame] using hSlots t
  have hFloor1 : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (P.pointAt (j + 1) x).2‖ := by
    rw [h2]; exact hFloor
  have hfac := small_factors_ne g κ (P.pointAt (j + 1) x) (fun t => (hslot t).le.trans (by linarith [κ.slot_pos]))
    hFloor1
  refine ⟨by rw [h2]; exact hOrd, by rw [h2]; exact hCoef, hslot, hfac.1, hfac.2, ?_, hFloor1⟩
  intro hs
  cases hs

set_option maxHeartbeats 8000000 in
/-- At the retirement node the stage-true value is the head plus `(Z_k⁻¹)^(N+1)` times the tail, `N` the transition
degree: the head has the transition bound of a fixed polydisc, the children of the power part vanish at the next band,
and its extraction is charged to the Taylor-remainder dropped pairs. Source: `08-mixed.tex:646–675,1166–1183`. -/
private theorem smallBin_retire_at {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a))
    (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m) (hjRet : j = g.retirementNode.val) (α : Space j) (cut : ℝ) :
    ∃ (Nw : ℕ) (Cst ρ M : ℝ), 0 ≤ Cst ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (p : ℤ) (terms : Finset ℝ), (∀ a ∈ terms, a < cut) →
        (∀ a, a < cut → (∃ β, (smallBasePres g (fastChartData A) ν hν).Matches (j + 1) hj (Fin.snoc α a) β) →
          a ∈ terms) →
        ∀ (x : ComplexSpace (n + k)) (W : ℝ), 1 ≤ W →
          (smallBasePres g (fastChartData A) ν hν).pointAt j x ∈
            smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p →
          complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
          binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
          (∀ t, (smallBasePres g (fastChartData A) ν hν).Current j t →
            ‖(smallBasePres g (fastChartData A) ν hν).argument t x‖ ≤ ρ / 4) →
          (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).shifted (j + 1) t x‖ ≤ W) →
          ‖((smallBasePres g (fastChartData A) ν hν).withRoomValue
                (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
                (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
                (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)
                (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν true p)
                  (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true p))).extract j hj.le α x -
              ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                  (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
                  (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
                  (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)
                  (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν true p)
                    (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true p))).extract (j + 1) hj
                  (Fin.snoc α a) x‖ ≤
            Cst * M * (W / ρ) ^ Nw *
              ∑ q ∈ (smallBasePres g (fastChartData A) ν hν).droppedPairs j hj α cut
                  ((smallBasePres g (fastChartData A) ν hν).transitionDegree j hj α cut),
                ‖Complex.exp (-((smallBasePres g (fastChartData A) ν hν).nodeExponent j hj (q.1 + q.2) : ℂ) *
                  flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
  classical
  let P := smallBasePres g (fastChartData A) ν hν
  let Ddeg : ℕ := P.transitionDegree j hj α cut
  obtain ⟨NwH, CstH, ρH, MH, hCstH, hMH, hρHpos, hρHle, hhead⟩ :=
    smallRetirementHead_extract_transition g G I κ word ν hν j hj α cut Ddeg
  obtain ⟨NwT, CstT, ρT, hCstT, hρTpos, hρTle, htail⟩ :=
    smallRetirementTail_extract_charge g G I κ word ν hν j hj hjRet α cut Ddeg
  let ρS : ℝ := min ρH ρT
  have hρSpos : 0 < ρS := lt_min hρHpos hρTpos
  have hρSle : ρS ≤ 1 := le_trans (min_le_left ρH ρT) hρHle
  let Nw : ℕ := max NwH NwT
  let Cst : ℝ := CstH * MH + CstT
  have hCst : 0 ≤ Cst := add_nonneg (mul_nonneg hCstH hMH) hCstT
  refine ⟨Nw, Cst, ρS, 1, hCst, hρSpos, hρSle, ?_⟩
  intro p terms htermsCut htermsCover x W hW hptj hball hbin harg hshift
  let narrow := smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p
  have hnarrow : IsOpen narrow := smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p
  let v := smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p
  have hv : AnalyticOnNhd ℂ v narrow :=
    AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν true p)
      (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true p)
  have hpt1 : P.pointAt (j + 1) x ∈ narrow := small_pointAt_succ_mem_narrow g G κ ν hν p j x hptj
  have hW0 : 0 ≤ W := le_trans (by norm_num : (0 : ℝ) ≤ 1) hW
  have hargH : ∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρH / 4 := by
    intro t ht
    exact (harg t ht).trans (div_le_div_of_nonneg_right (min_le_left ρH ρT) (by norm_num))
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  let W74 := smallPresWideRoom G g (fastChartData A) κ.cutoff (7 / 8 * κ.slot) ν true p
  have hW74 : IsOpen W74 := smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff (7 / 8 * κ.slot) ν true p
  let head := smallRetirementHead g (fastChartData A) word κ.gevrey ν p Ddeg
  let tail := smallRetirementTail g (fastChartData A) word κ.gevrey ν p Ddeg
  have hheadW : AnalyticOnNhd ℂ head W74 := (smallRetirement_analytic g G I κ word ν p Ddeg).1
  have hheadN : AnalyticOnNhd ℂ head narrow := hheadW.mono (small_narrow_sub_wide74 g G κ ν p)
  have htailN : AnalyticOnNhd ℂ tail narrow :=
    ((smallRetirement_analytic g G I κ word ν p Ddeg).2).mono (small_narrow_sub_wide74 g G κ ν p)
  let powTail : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
    fun y => y.1 i0 ^ (Ddeg + 1) * tail y
  have hpow : AnalyticOnNhd ℂ powTail narrow := slotPow_mul_analytic htailN i0 (Ddeg + 1)
  have hsumA : AnalyticOnNhd ℂ (fun z => head z + powTail z) narrow := hheadN.add hpow
  have heqv : ∀ z ∈ narrow, v z = head z + powTail z := fun z hz =>
    smallRetirement_value_split g G I κ word ν p Ddeg z hz
  have hsplit (l : ℕ) (hl : l ≤ m) (α' : Space l) (hptl : P.pointAt l x ∈ narrow) :
      (P.withRoomValue narrow hnarrow v hv).extract l hl α' x =
        (P.withRoomValue narrow hnarrow head hheadN).extract l hl α' x +
          (P.withRoomValue narrow hnarrow powTail hpow).extract l hl α' x :=
    (extract_congr_of_eqOn P hnarrow hv hsumA heqv hl α' x hptl).trans
      (extract_add P hnarrow hheadN hpow hsumA hl α' x hptl)
  have hcur : P.Current j i0 := by
    have hfirst := small_inverse_slot_firstIndex g ν hν
    unfold FlagPresentation.Current
    rw [hfirst, hjRet]
  have hearly : P.Early (j + 1) i0 := (P.early_succ_iff j i0).mpr (Or.inr hcur)
  have hvan (a : ℝ) (ha : a < cut) :
      (P.withRoomValue narrow hnarrow powTail hpow).extract (j + 1) hj (Fin.snoc α a) x = 0 := by
    have hdeg : ∀ β, P.Matches (j + 1) hj (Fin.snoc α a) β → β i0 < Ddeg + 1 := by
      intro β hβ
      exact Nat.lt_succ_of_le (fast_retained_slot_degree_le P hj α cut hβ ha hcur)
    exact extract_mul_pow_early_zero P hnarrow htailN i0 (Ddeg + 1) hpow hj (Fin.snoc α a) x hearly hdeg hpt1
  have hagreej := extract_room_agree P hnarrow hW74 hheadN hheadW hj.le α x
  have hagree1 (a : ℝ) := extract_room_agree P hnarrow hW74 hheadN hheadW hj (Fin.snoc α a) x
  let Ssum : ℝ := ∑ q ∈ P.droppedPairs j hj α cut Ddeg,
    ‖Complex.exp (-(P.nodeExponent j hj (q.1 + q.2) : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩)‖
  have hheadLe : ‖(P.withRoomValue W74 hW74 head hheadW).extract j hj.le α x -
        ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
          (P.withRoomValue W74 hW74 head hheadW).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
      CstH * MH * (W / ρH) ^ NwH * Ssum :=
    hhead p terms htermsCut htermsCover x W hW hptj hargH hshift
  have htailLe : ‖(P.withRoomValue narrow hnarrow powTail hpow).extract j hj.le α x‖ ≤
      CstT * (W / ρT) ^ NwT * Ssum := by
    exact htail p x W hW hptj hball hbin hshift
  have hdiffEq :
      (P.withRoomValue narrow hnarrow v hv).extract j hj.le α x -
          ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
            (P.withRoomValue narrow hnarrow v hv).extract (j + 1) hj (Fin.snoc α a) x =
        ((P.withRoomValue W74 hW74 head hheadW).extract j hj.le α x -
            ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
              (P.withRoomValue W74 hW74 head hheadW).extract (j + 1) hj (Fin.snoc α a) x) +
          (P.withRoomValue narrow hnarrow powTail hpow).extract j hj.le α x := by
    have hsumV : ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
          (P.withRoomValue narrow hnarrow v hv).extract (j + 1) hj (Fin.snoc α a) x =
        ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
          (P.withRoomValue W74 hW74 head hheadW).extract (j + 1) hj (Fin.snoc α a) x := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hsplit (j + 1) hj (Fin.snoc α a) hpt1, hvan a (htermsCut a ha), add_zero, hagree1 a]
    rw [hsplit j hj.le α hptj, hsumV, hagreej]
    ring
  have hbaseS : 1 ≤ W / ρS := (one_le_div hρSpos).mpr ((min_le_left ρH ρT).trans (hρHle.trans hW))
  have hdivH : W / ρH ≤ W / ρS := div_le_div_of_nonneg_left hW0 hρSpos (min_le_left ρH ρT)
  have hdivT : W / ρT ≤ W / ρS := div_le_div_of_nonneg_left hW0 hρSpos (min_le_right ρH ρT)
  have hpowH : (W / ρH) ^ NwH ≤ (W / ρS) ^ Nw :=
    (pow_le_pow_left₀ (div_nonneg hW0 hρHpos.le) hdivH NwH).trans
      (pow_le_pow_right₀ hbaseS (Nat.le_max_left NwH NwT))
  have hpowT : (W / ρT) ^ NwT ≤ (W / ρS) ^ Nw :=
    (pow_le_pow_left₀ (div_nonneg hW0 hρTpos.le) hdivT NwT).trans
      (pow_le_pow_right₀ hbaseS (Nat.le_max_right NwH NwT))
  have hS0 : 0 ≤ Ssum := Finset.sum_nonneg fun _ _ => norm_nonneg _
  show ‖(P.withRoomValue narrow hnarrow v hv).extract j hj.le α x -
      ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
        (P.withRoomValue narrow hnarrow v hv).extract (j + 1) hj (Fin.snoc α a) x‖ ≤ Cst * 1 * (W / ρS) ^ Nw * Ssum
  rw [hdiffEq]
  calc _ ≤ ‖(P.withRoomValue W74 hW74 head hheadW).extract j hj.le α x -
            ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
              (P.withRoomValue W74 hW74 head hheadW).extract (j + 1) hj (Fin.snoc α a) x‖ +
          ‖(P.withRoomValue narrow hnarrow powTail hpow).extract j hj.le α x‖ := norm_add_le _ _
    _ ≤ CstH * MH * (W / ρH) ^ NwH * Ssum + CstT * (W / ρT) ^ NwT * Ssum := add_le_add hheadLe htailLe
    _ ≤ CstH * MH * (W / ρS) ^ Nw * Ssum + CstT * (W / ρS) ^ Nw * Ssum := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowH (mul_nonneg hCstH hMH)) hS0
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowT hCstT) hS0
    _ = Cst * 1 * (W / ρS) ^ Nw * Ssum := by
        dsimp only [Cst]
        ring

set_option maxHeartbeats 8000000 in
/-- The bin transition estimate at one point, at the Taylor degree `transitionDegree`: the premises are read at the
point itself (the room, the ordinary part in the `3/2` chart ball, the bin, on the meromorphic bands the retained ratio
with the margins that a small ball about a centre keeps, current arguments at most `ρ (δ / W)^Np / 4` and shifted bases
at most `W`). Source: `08-mixed.tex:646–675,1152–1183,1299–1303`. -/
private theorem smallPreChart_bin_transition_estimate_at {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m),
      (g.leadingNode 0).val < j → j < g.retirementNode.val + 1 → ∀ (α : Space j) (cut : ℝ),
      ∃ (Nw Np : ℕ) (Cst ρ M : ℝ), 0 ≤ Cst ∧ 0 < ρ ∧ ρ ≤ 1 ∧
        ∀ (p : ℤ) (terms : Finset ℝ), (∀ a ∈ terms, a < cut) →
          (∀ a, a < cut → (∃ β, (smallBasePres g (fastChartData A) ν hν).Matches (j + 1) hj (Fin.snoc α a) β) →
            a ∈ terms) →
          ∀ (x : ComplexSpace (n + k)) (W delta : ℝ), 1 ≤ W → 0 < delta → delta ≤ 1 →
            x ∈ ((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j) p)
              (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j) p)
              (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν (bandStage g.ratioNode j) p)
              (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν (bandStage g.ratioNode j) p)
                (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j) p))).extractDomain j →
            complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
            binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
            (j ≤ g.ratioNode.val →
              2 ≤ 3 * smallPoleInverseRadius S ν * ‖(fastPoleRatio g (fastExtension D)).value
                ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖ ∧
              -(9 / 32 * ‖(fastPoleRatio g (fastExtension D)).value
                ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖) ≤
                ((fastPoleRatio g (fastExtension D)).value
                  ((smallBasePres g (fastChartData A) ν hν).pointAt j x)).re ∧
              (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value
                ((smallBasePres g (fastChartData A) ν hν).pointAt j x)) delta ∧
              ‖(fastPoleRatio g (fastExtension D)).value
                ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖ ≤ W) →
            (∀ t, (smallBasePres g (fastChartData A) ν hν).Current j t →
              ‖(smallBasePres g (fastChartData A) ν hν).argument t x‖ ≤ ρ * (delta / W) ^ Np / 4) →
            (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).shifted (j + 1) t x‖ ≤ W) →
            ‖((smallBasePres g (fastChartData A) ν hν).withRoomValue
                (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j) p)
                (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j) p)
                (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν (bandStage g.ratioNode j) p)
                (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν (bandStage g.ratioNode j) p)
                  (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j) p))).extract
                  j hj.le α x -
                ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                  ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                    (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j) p)
                    (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j) p)
                    (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν (bandStage g.ratioNode j) p)
                    (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν (bandStage g.ratioNode j) p)
                      (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν
                        (bandStage g.ratioNode j) p))).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
              Cst * M * delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw *
                ∑ q ∈ (smallBasePres g (fastChartData A) ν hν).droppedPairs j hj α cut
                    ((smallBasePres g (fastChartData A) ν hν).transitionDegree j hj α cut),
                  ‖Complex.exp (-((smallBasePres g (fastChartData A) ν hν).nodeExponent j hj (q.1 + q.2) : ℂ) *
                    flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
  intro ν hν j hj _hlead hret α cut
  by_cases hratio : g.ratioNode.val < j
  · have hband : bandStage g.ratioNode j = true := by
      simpa [bandStage, decide_eq_true_iff] using hratio
    by_cases hbefore : j < g.retirementNode.val
    · obtain ⟨Nw, Cst, ρ, M, hCst, hρ, hρ1, hmain⟩ := smallBin_true_at g G I κ word ν hν j hj hbefore α cut
      refine ⟨Nw, 0, Cst, ρ, M, hCst, hρ, hρ1, ?_⟩
      intro p terms htermsCut htermsCover x W delta hW _hδ _hδ1 hx hball hbin _hside harg hshift
      have hxroom : (smallBasePres g (fastChartData A) ν hν).pointAt j x ∈
          smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
        have h2 := hx.2
        rw [hband] at h2
        exact h2
      have hres := hmain p terms htermsCut htermsCover x W hW hxroom hball hbin
        (fun t ht => by simpa [pow_zero, mul_one] using harg t ht) hshift
      simpa only [hband, pow_zero, mul_one] using hres
    · have hjRet : j = g.retirementNode.val := by omega
      obtain ⟨Nw, Cst, ρ, M, hCst, hρ, hρ1, hmain⟩ := smallBin_retire_at g G I κ word ν hν j hj hjRet α cut
      refine ⟨Nw, 0, Cst, ρ, M, hCst, hρ, hρ1, ?_⟩
      intro p terms htermsCut htermsCover x W delta hW _hδ _hδ1 hx hball hbin _hside harg hshift
      have hxroom : (smallBasePres g (fastChartData A) ν hν).pointAt j x ∈
          smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
        have h2 := hx.2
        rw [hband] at h2
        exact h2
      have hres := hmain p terms htermsCut htermsCover x W hW hxroom hball hbin
        (fun t ht => by simpa [pow_zero, mul_one] using harg t ht) hshift
      simpa only [hband, pow_zero, mul_one] using hres
  · have hjk : j ≤ g.ratioNode.val := Nat.le_of_not_lt hratio
    have hband : bandStage g.ratioNode j = false := by
      simp only [bandStage]
      exact decide_eq_false hratio
    obtain ⟨Nw, Np, Cst, ρ, M, hCst, hρ, hρ1, hmain⟩ := smallBin_false_at g G I κ word ν hν j hj hjk α cut
    refine ⟨Nw, Np, Cst, ρ, M, hCst, hρ, hρ1, ?_⟩
    intro p terms htermsCut htermsCover x W delta hW hδ hδ1 hx hball hbin hside harg hshift
    have hxroom : (smallBasePres g (fastChartData A) ν hν).pointAt j x ∈
        smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p := by
      have h2 := hx.2
      rw [hband] at h2
      exact h2
    obtain ⟨h2C, hsec, hsep, hCW⟩ := hside hjk
    have hres := hmain p terms htermsCut htermsCover x W delta hW hδ hδ1 hxroom hball hbin h2C hsec hsep hCW
      harg hshift
    simpa only [hband] using hres

/-- After the bin node, a point whose ordinary part lies in the ordinary domain and in the `3/2` chart ball and whose late
arguments are at most half the slot radius lies in the room of every bin. Source: `08-mixed.tex:1138–1183,1206–1210`. -/
private theorem smallBin_true_room {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (j : ℕ)
    (x : ComplexSpace (n + k))
    (hxo : complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain)
    (hxb : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * κ.radius))
    (harg : ∀ t, ¬ (smallBasePres g (fastChartData A) ν hν).Early j t →
      ‖(smallBasePres g (fastChartData A) ν hν).argument t x‖ ≤ κ.slot / 2) :
    (smallBasePres g (fastChartData A) ν hν).pointAt j x ∈
      smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
  classical
  set B := smallBasePres g (fastChartData A) ν hν with hB
  have hr := κ.slot_pos
  have hslot : ∀ t, ‖(B.pointAt j x).1 t‖ ≤ κ.slot / 2 := by
    intro t
    by_cases he : B.Early j t
    · have h0 : (B.pointAt j x).1 t = 0 := by simp [FlagPresentation.pointAt, he]
      rw [h0, norm_zero]; positivity
    · have h1 : (B.pointAt j x).1 t = B.argument t x := by simp [FlagPresentation.pointAt, he]
      rw [h1]; exact harg t he
  have hxb2 : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) hxb
  have hunit := small_ratioUnit_lower_ball g κ (complexOrdinaryPart x) (Metric.ball_subset_closedBall hxb2)
  have hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ := by
    have := κ.cutoff_small
    have := κ.cutoff_pos
    linarith
  have h2 : (B.pointAt j x).2 = complexOrdinaryPart x := by simp [FlagPresentation.pointAt]
  have hfloor' : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (B.pointAt j x).2‖ := by rw [h2]; exact hfloor
  have hfac := small_factors_ne g κ (B.pointAt j x) (fun t => (hslot t).trans (by linarith)) hfloor'
  refine ⟨by rw [h2]; exact hxo, by rw [h2]; exact κ.coefficient_cover _ hxb2,
    fun t => lt_of_le_of_lt (hslot t) (by linarith), hfac.1, hfac.2, ?_, hfloor'⟩
  intro hs
  cases hs

/-- Before the bin node, a point whose ordinary part lies in the ordinary domain and in the `3/2` chart ball, in the
bin, with small late arguments, at which the retained ratio is at least `2/(3 r)` (`r` the inverse-ratio radius), in the
sector `Re ≥ -(9/32) ‖·‖` and `δ`-separated, lies in the room of the bin. Source: `08-mixed.tex:529–570,646–675`. -/
private theorem smallBin_false_room {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν)
    (p : ℤ) (j : ℕ) (hjk : j ≤ g.ratioNode.val) (x : ComplexSpace (n + k)) (δ : ℝ) (hδ : 0 < δ)
    (hxo : complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain)
    (hxb : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * κ.radius))
    (hbin : binModulus (fastExtension D) g.ratioNode x ∈ binRange p)
    (harg : ∀ t, ¬ (smallBasePres g (fastChartData A) ν hν).Early j t →
      ‖(smallBasePres g (fastChartData A) ν hν).argument t x‖ ≤ κ.slot / 2)
    (hC2 : 2 ≤ 3 * smallPoleInverseRadius S ν * ‖(fastPoleRatio g (fastExtension D)).value
      ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖)
    (hsec : -(9 / 32 * ‖(fastPoleRatio g (fastExtension D)).value
      ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖) ≤
      ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x)).re)
    (hsep : (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value
      ((smallBasePres g (fastChartData A) ν hν).pointAt j x)) δ) :
    (smallBasePres g (fastChartData A) ν hν).pointAt j x ∈
      smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p := by
  classical
  set B := smallBasePres g (fastChartData A) ν hν with hB
  set Q := fastPoleRatio g (fastExtension D) with hQ
  set c : ℂ := Q.value (B.pointAt j x) with hc
  have hT := smallBin_true_room g G κ ν hν p j x hxo hxb harg
  obtain ⟨hOrd, hCoef, hSlots, hnum, hden, -, hfloor⟩ := hT
  obtain ⟨hsPIR0, hsPIR1, hsPIReq⟩ := small_poleInverseRadius_bounds S ν
  obtain ⟨hR0, hR1⟩ := small_retainedRadius_bounds S
  have hσ0 : (0 : ℝ) ≤ mixedSmallSlopeShift S ν := Nat.cast_nonneg _
  have hD1 : (1 : ℝ) ≤ mixedRateDenominator S := by exact_mod_cast I.costs.denominator_positive
  have hslot2 : ∀ t, ‖(B.pointAt j x).1 t‖ ≤ 2 * κ.slot := fun t => (hSlots t).le.trans (by linarith [κ.slot_pos])
  have hlate : ¬ B.Early j Q.inverseSlot := by
    have h : flagFirstIndex (B.exponent Q.inverseSlot) = g.retirementNode.val :=
      small_inverse_slot_firstIndex g ν hν
    have := g.ratio_lt_retirement
    unfold FlagPresentation.Early
    omega
  have hyinv : (B.pointAt j x).1 Q.inverseSlot = B.argument Q.inverseSlot x := by
    simp [FlagPresentation.pointAt, hlate]
  have hinv0 : (B.pointAt j x).1 Q.inverseSlot ≠ 0 := by
    rw [hyinv]
    exact left_ne_zero_of_mul_eq_one (smallPreChart_inverse_mul_scale g ν hν x)
  have hcbig : 2 / (3 * smallPoleInverseRadius S ν) ≤ ‖c‖ := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hcbig
    have : 0 < 2 / (3 * smallPoleInverseRadius S ν) := by positivity
    linarith
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hball2 : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hxb)
  have hcLower : 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) ≤ ‖c‖ := by
    have hlow := small_ratio_norm_lower g κ ν hν j (hjk.trans g.ratio_lt_retirement.le) x hslot2
    have hunit := small_ratioUnit_lower_ball g κ (complexOrdinaryPart x) hball2
    have hu : 4096 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ :=
      κ.cutoff_small.trans hunit
    have hZ : (2 : ℝ) ^ (p - 2) ≤ ‖flagScales (fastExtension D) x g.ratioNode‖ := hbin.1
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (p - 2) := (zpow_pos (by norm_num) _).le
    calc 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2)
        ≤ 3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
            ‖flagScales (fastExtension D) x g.ratioNode‖ := by gcongr
      _ ≤ ‖c‖ := hlow
  set hz : ℂ := smallInverseRatio g (fastExtension D) (B.pointAt j x) with hhzdef
  have hhz : hz = c⁻¹ := small_inverseRatio_eq_inv g (B.pointAt j x)
  have hhzn : ‖hz‖ = ‖c‖⁻¹ := by rw [hhz, norm_inv]
  have hhzpos : 0 < ‖hz‖ := by rw [hhzn]; positivity
  have hhz_le : ‖hz‖ ≤ 3 / 2 * smallPoleInverseRadius S ν := by
    rw [hhzn]
    calc ‖c‖⁻¹ ≤ (2 / (3 * smallPoleInverseRadius S ν))⁻¹ := inv_anti₀ (by positivity) hcbig
      _ = 3 / 2 * smallPoleInverseRadius S ν := by rw [inv_div]; ring
  have hhz_sec : -(9 / 32 * ‖hz‖) ≤ hz.re := by
    rw [hhz]
    exact small_sector_inv hc0 hsec
  have hbudget : 4 * ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) * ‖hz‖ < mixedRateDenominator S := by
    have hpp : 0 < (2 : ℝ) ^ p := zpow_pos (by norm_num) _
    have hp2 : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ p / 4 := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have hcut : (fastCutoff κ.cutoff p : ℝ) ≤ κ.cutoff * (2 : ℝ) ^ p + 1 := by
      simp only [fastCutoff, Nat.cast_add, Nat.cast_one]
      have := Nat.floor_le (show 0 ≤ κ.cutoff * (2 : ℝ) ^ p by positivity [κ.cutoff_pos])
      linarith
    have hmain : 4 * (κ.cutoff * (2 : ℝ) ^ p) * ‖hz‖ ≤ 1 / 4 := by
      rw [hhzn, ← div_eq_mul_inv, div_le_iff₀ hcpos]
      rw [hp2] at hcLower
      have hcp := κ.cutoff_pos
      nlinarith
    have h1 : 4 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * ‖hz‖ ≤ 1 / 4 := by
      calc 4 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * ‖hz‖
          ≤ 4 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * (3 / 2 * smallPoleInverseRadius S ν) := by gcongr
        _ = 3 / 4 * mixedRetainedRadius S := by rw [← hsPIReq]; ring
        _ ≤ 1 / 4 := by nlinarith
    have h4 : 0 ≤ 4 * ‖hz‖ := by positivity
    nlinarith
  refine ⟨hOrd, hCoef, hSlots, hnum, hden, fun _ => ⟨hinv0, ?_, ?_, hbudget, ⟨δ, hδ, hsep⟩⟩, hfloor⟩
  · have : 3 / 2 * smallPoleInverseRadius S ν < mixedRetainedRadius S := by
      rw [← hsPIReq]; nlinarith
    linarith
  · nlinarith

set_option maxHeartbeats 8000000 in
/-- Uniform fixed-degree transition tails on the actual bin domains, on a ball about a centre that carries the premises
(field `bin_transition_estimate`). Source: `08-mixed.tex:646–675,1152–1183,1299–1303`. -/
theorem smallPreChart_bin_transition_estimate {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    let pres := fun (ν : ℝ) (hν : 0 ≤ ν) (st : Bool) (p : ℤ) =>
      (smallBasePres g (fastChartData A) ν hν).withRoomValue
        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν st p)
        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν st p)
        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν st p)
        (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν st p)
          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν st p));
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m),
      (g.leadingNode 0).val < j → j < g.retirementNode.val + 1 → ∀ (α : Space j) (cut : ℝ),
      ∃ (N Nw Np : ℕ) (Cst ρ M C₀ ε₀ e₀ : ℝ), 0 ≤ Cst ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 < e₀ ∧
        (∀ q ∈ (smallBasePres g (fastChartData A) ν hν).droppedPairs j hj α cut N,
          cut ≤ (smallBasePres g (fastChartData A) ν hν).nodeExponent j hj (q.1 + q.2)) ∧
        ∀ (p : ℤ) (terms : Finset ℝ), (∀ a ∈ terms, a < cut) →
          (∀ a, a < cut → (∃ β, (smallBasePres g (fastChartData A) ν hν).Matches (j + 1) hj (Fin.snoc α a) β) → a ∈ terms) →
          ∀ (x₀ : ComplexSpace (n + k)) (W delta : ℝ), 1 ≤ W → 0 < delta → delta ≤ 1 →
            x₀ ∈ (pres ν hν (bandStage g.ratioNode j) p).extractDomain j →
            complexOrdinaryPart x₀ ∈ κ.box →
            (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
            (j ≤ g.ratioNode.val → (fastPoleRatio g (fastExtension D)).Regular ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀) ∧
              poleRatioSector (smallPoleInverseRadius S ν) ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀)) ∧
              (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀)) delta ∧
              ‖(fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀)‖ ≤ W ∧
              ∃ delta' : ℝ, 0 < delta' ∧
              (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x₀)) delta' ∧
              smallDetuning ν hν j x₀ ≤ e₀ * delta') →
            (∀ t, ¬ (smallBasePres g (fastChartData A) ν hν).Early j t → ‖(smallBasePres g (fastChartData A) ν hν).argument t x₀‖ ≤ e₀) →
            (∀ t, (smallBasePres g (fastChartData A) ν hν).Current j t → ‖(smallBasePres g (fastChartData A) ν hν).argument t x₀‖ ≤ ρ * (delta / W) ^ Np / 4) →
            (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).shifted (j + 1) t x₀‖ ≤ W) →
            ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m Np C₀ ε₀ 0 W 0 delta),
            binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
            x ∈ (pres ν hν (bandStage g.ratioNode j) p).extractDomain j ∧
            ‖(pres ν hν (bandStage g.ratioNode j) p).extract j hj.le α x -
                ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                  (pres ν hν (bandStage g.ratioNode j) p).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
              Cst * M * delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw *
                ∑ q ∈ (smallBasePres g (fastChartData A) ν hν).droppedPairs j hj α cut N,
                  ‖Complex.exp (-((smallBasePres g (fastChartData A) ν hν).nodeExponent j hj (q.1 + q.2) : ℂ) *
                    flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
  classical
  dsimp only []
  intro ν hν j hj hlead hret α cut
  set P := smallBasePres g (fastChartData A) ν hν with hP
  set Q := fastPoleRatio g (fastExtension D) with hQ
  obtain ⟨Nw₁, Np₁, Cst₁, ρ₁, M₁, hCst₁, hρ₁, hρ₁1, hat⟩ :=
    smallPreChart_bin_transition_estimate_at g G I κ word ν hν j hj hlead hret α cut
  have hdrop := (FlagPresentation.extract_transition_bound_deg_rooms P j hj α cut).1
  obtain ⟨Ca, _Ka, _κa, _ca, hCa, _hKa, _hκa, _hca, hmotA⟩ := smallPoint_motion g κ ν hν
  obtain ⟨Cb, κ₄, hCb, hκ₄, hmotB⟩ := smallBin_lateArgument_relative_motion g κ ν hν
  obtain ⟨Cc, κ₅, ε₁, hCc, hκ₅, hε₁, hmotC⟩ := smallRatio_relative_motion g κ ν hν
  obtain ⟨Cd, κ₆, hCd, hκ₆, hmotD⟩ := smallBin_shifted_relative_motion g κ ν hν
  have hslot := κ.slot_pos
  set Mf : ℝ := (mixedRetainedLatticeBound S ν : ℝ) + 1 with hMf
  have hMf1 : (1 : ℝ) ≤ Mf := by
    have : (0 : ℝ) ≤ (mixedRetainedLatticeBound S ν : ℝ) := Nat.cast_nonneg _
    linarith
  have hMf0 : 0 < Mf := lt_of_lt_of_le one_pos hMf1
  set card : ℝ := (P.count : ℝ) with hcard
  have hcard0 : 0 ≤ card := Nat.cast_nonneg _
  set e₀ : ℝ := κ.slot / 4 with he₀
  have he₀pos : 0 < e₀ := by positivity
  have he₀slot : e₀ ≤ κ.slot / 4 := le_rfl
  set K4 : ℝ := κ₄ * card * e₀ with hK4
  have hK40 : 0 ≤ K4 := by positivity
  set Np : ℕ := Np₁ + 1 with hNp
  set ρ : ℝ := min (ρ₁ / (8 * 4 ^ Np₁)) (1 / (8 * Mf)) with hρdef
  have hρpos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρa : ρ ≤ ρ₁ / (8 * 4 ^ Np₁) := min_le_left _ _
  have hρb : ρ ≤ 1 / (8 * Mf) := min_le_right _ _
  have h4pow : (1 : ℝ) ≤ 4 ^ Np₁ := one_le_pow₀ (by norm_num)
  have hρρ₁ : ρ ≤ ρ₁ := hρa.trans (div_le_self hρ₁.le (by nlinarith))
  have hρ1 : ρ ≤ 1 := hρρ₁.trans hρ₁1
  set C₀ : ℝ := max (max Ca Cb) (max Cc Cd) with hC₀
  have hC₀1 : 1 ≤ C₀ := le_trans hCa (le_trans (le_max_left _ _) (le_max_left _ _))
  have hCaC : Ca ≤ C₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCbC : Cb ≤ C₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCcC : Cc ≤ C₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCdC : Cd ≤ C₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  set a2 : ℝ := (κ.slot / 4) / (K4 + 1) with ha2
  set a3 : ℝ := (ρ₁ / (8 * 4 ^ Np₁)) / (K4 + 1) with ha3
  set a4 : ℝ := 1 / (κ₆ * card + 1) with ha4
  set a5 : ℝ := (1 / 64) / (κ₅ + 1) with ha5
  set a6 : ℝ := (1 / (2 * Mf)) / (κ₅ + 1) with ha6
  set a7 : ℝ := (1 / (32 * Mf)) / (K4 + 1) with ha7
  set ε₀ : ℝ := min (min 1 ε₁) (min a2 (min a3 (min a4 (min a5 (min a6 a7))))) with hε₀
  have hκ₆c : 0 ≤ κ₆ * card := mul_nonneg hκ₆ hcard0
  have hε₀pos : 0 < ε₀ := by
    refine lt_min (lt_min one_pos hε₁) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have hε₀1 : ε₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀ε₁ : ε₀ ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₀a2 : ε₀ ≤ a2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀a3 : ε₀ ≤ a3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀a4 : ε₀ ≤ a4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₀a5 : ε₀ ≤ a5 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hε₀a6 : ε₀ ≤ a6 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hε₀a7 : ε₀ ≤ a7 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  -- the products that the motions need
  have hK2 : ε₀ * K4 ≤ κ.slot / 4 :=
    (mul_le_mul_of_nonneg_right hε₀a2 hK40).trans (fastBin_frac_mul_le _ _ (by positivity) hK40)
  have hK3 : ε₀ * K4 ≤ ρ₁ / (8 * 4 ^ Np₁) :=
    (mul_le_mul_of_nonneg_right hε₀a3 hK40).trans (fastBin_frac_mul_le _ _ (by positivity) hK40)
  have hK4' : ε₀ * (κ₆ * card) ≤ 1 := by
    have := (mul_le_mul_of_nonneg_right hε₀a4 hκ₆c).trans
      (fastBin_frac_mul_le 1 (κ₆ * card) zero_le_one hκ₆c)
    simpa [ha4, one_div] using this
  have hK5 : ε₀ * κ₅ ≤ 1 / 64 :=
    (mul_le_mul_of_nonneg_right hε₀a5 hκ₅).trans (fastBin_frac_mul_le _ _ (by positivity) hκ₅)
  have hK6 : ε₀ * κ₅ ≤ 1 / (2 * Mf) :=
    (mul_le_mul_of_nonneg_right hε₀a6 hκ₅).trans (fastBin_frac_mul_le _ _ (by positivity) hκ₅)
  have hK7 : ε₀ * K4 ≤ 1 / (32 * Mf) :=
    (mul_le_mul_of_nonneg_right hε₀a7 hK40).trans (fastBin_frac_mul_le _ _ (by positivity) hK40)
  set Cst : ℝ := Cst₁ * 2 ^ Np₁ * 2 ^ ((Np₁ + 1) * Nw₁) with hCst
  refine ⟨P.transitionDegree j hj α cut, Nw₁, Np, Cst, ρ, M₁, C₀, ε₀, e₀, by positivity, hρpos, hρ1, hC₀1,
    hε₀pos, he₀pos, hdrop, ?_⟩
  intro p terms htermsCut htermsCover x₀ W δ hW hδ hδ1 hx₀ hbox hsc hpole hlate hcur hshift x hx hbin
  have hW0 : 0 < W := lt_of_lt_of_le one_pos hW
  have hx₀b : complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) (κ.box_inner hbox)
  -- the scale of the ball
  set ε : ℝ := ε₀ * δ ^ Np / (C₀ * W) ^ Np with hεdef
  have hCW : 1 ≤ C₀ * W := one_le_mul_of_one_le_of_one_le hC₀1 hW
  have hεpos : 0 < ε := by positivity
  set τ : ℝ := (δ / W) ^ Np with hτ
  have hδW0 : 0 < δ / W := div_pos hδ hW0
  have hδW1 : δ / W ≤ 1 := (div_le_one hW0).mpr (hδ1.trans hW)
  have hτδW : τ ≤ δ / W := pow_le_of_le_one hδW0.le hδW1 (by omega)
  have hτW : τ * W ≤ δ := by
    calc τ * W ≤ δ / W * W := mul_le_mul_of_nonneg_right hτδW hW0.le
      _ = δ := by field_simp
  have hτδ : τ ≤ δ := hτδW.trans (div_le_self hδ.le hW)
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := hτδ.trans hδ1
  have hτ₁ : τ ≤ (δ / W) ^ Np₁ := pow_le_pow_of_le_one hδW0.le hδW1 (by omega)
  have hετ : ε ≤ ε₀ * τ := by
    rw [hεdef, hτ, div_pow, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε₀pos.le
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hW0.le (le_mul_of_one_le_left hW0.le hC₀1) _)
  have hεε₀ : ε ≤ ε₀ := hετ.trans (mul_le_of_le_one_right hε₀pos.le hτ1)
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  have hclose0 : ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) := by
    have hd : dist x x₀ < poleCauchyRadius m Np C₀ ε₀ 0 W 0 δ := hx
    rw [dist_eq_norm] at hd
    have hr : poleCauchyRadius m Np C₀ ε₀ 0 W 0 δ = ε / (C₀ * W) ^ (m + 1) := by
      simp only [poleCauchyRadius, mul_zero, neg_zero, Real.exp_zero, mul_one]
      rw [hεdef, div_div, ← pow_add]
      congr 2
      ring
    rwa [hr] at hd
  have hclose : ∀ C' : ℝ, 1 ≤ C' → C' ≤ C₀ → ‖x - x₀‖ < ε / (C' * W) ^ (m + 1) := by
    intro C' hC' hC'C
    refine lt_of_lt_of_le hclose0 ?_
    exact div_le_div_of_nonneg_left hεpos.le (pow_pos (by nlinarith) _)
      (pow_le_pow_left₀ (by nlinarith) (mul_le_mul_of_nonneg_right hC'C hW0.le) _)
  -- the ordinary part
  have hscRe : ∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ W :=
    fun l hl => (Complex.abs_re_le_norm _).trans (hsc l hl)
  obtain ⟨hxo, hxb, -⟩ := hmotA j W W ε hW hW0.le hεpos hε1 x₀ x hx₀b hsc hscRe (hclose Ca hCa hCaC)
  -- the late arguments
  have hlateSum : ∑ t', (if P.Early j t' then 0 else ‖P.argument t' x₀‖) ≤ card * e₀ := by
    calc ∑ t', (if P.Early j t' then 0 else ‖P.argument t' x₀‖) ≤ ∑ _t' : Fin P.count, e₀ := by
          refine Finset.sum_le_sum fun t' _ => ?_
          split_ifs with ht'
          · exact he₀pos.le
          · exact hlate t' ht'
      _ = card * e₀ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmoveB : ∀ t, ¬ P.Early j t → ‖P.argument t x - P.argument t x₀‖ ≤ ε₀ * τ * K4 := by
    intro t ht
    calc ‖P.argument t x - P.argument t x₀‖
        ≤ ε * κ₄ * ∑ t', (if P.Early j t' then 0 else ‖P.argument t' x₀‖) :=
          hmotB j W ε hW hεpos hε1 x₀ x hx₀b hsc (hclose Cb hCb hCbC) t ht
      _ ≤ ε * κ₄ * (card * e₀) := by gcongr
      _ = ε * K4 := by rw [hK4]; ring
      _ ≤ ε₀ * τ * K4 := mul_le_mul_of_nonneg_right hετ hK40
  have hmoveB' : ε₀ * τ * K4 ≤ κ.slot / 4 := by
    calc ε₀ * τ * K4 = (ε₀ * K4) * τ := by ring
      _ ≤ (κ.slot / 4) * 1 := mul_le_mul hK2 hτ1 hτ0 (by positivity)
      _ = κ.slot / 4 := mul_one _
  have hargx : ∀ t, ¬ P.Early j t → ‖P.argument t x‖ ≤ κ.slot / 2 := by
    intro t ht
    have h1 := norm_le_norm_add_norm_sub' (P.argument t x) (P.argument t x₀)
    have h2 := hmoveB t ht
    have h3 := hlate t ht
    linarith
  -- the current arguments at the ball point
  have hcurx : ∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρ₁ * (δ / 2 / (2 * W)) ^ Np₁ / 4 := by
    intro t ht
    have hnot : ¬ P.Early j t := FlagPresentation.not_early_of_current P j t ht
    have h1 := norm_le_norm_add_norm_sub' (P.argument t x) (P.argument t x₀)
    have h2 := hmoveB t hnot
    have h3 := hcur t ht
    have hrw : δ / 2 / (2 * W) = (δ / W) / 4 := by field_simp; ring
    rw [hrw, div_pow]
    set τ₁ : ℝ := (δ / W) ^ Np₁ with hτ₁def
    have hτ₁0 : 0 ≤ τ₁ := by positivity
    have hA : ρ * τ / 4 ≤ ρ₁ / (8 * 4 ^ Np₁) * τ₁ / 4 := by gcongr
    have hB : ε₀ * τ * K4 ≤ ρ₁ / (8 * 4 ^ Np₁) * τ₁ := by
      calc ε₀ * τ * K4 = (ε₀ * K4) * τ := by ring
        _ ≤ ρ₁ / (8 * 4 ^ Np₁) * τ₁ := mul_le_mul hK3 hτ₁ hτ0 (by positivity)
    have hC : ρ₁ / (8 * 4 ^ Np₁) * τ₁ / 4 + ρ₁ / (8 * 4 ^ Np₁) * τ₁ ≤ ρ₁ * (τ₁ / 4 ^ Np₁) / 4 := by
      have h4 : (0 : ℝ) < 4 ^ Np₁ := by positivity
      set u : ℝ := ρ₁ * τ₁ / 4 ^ Np₁ with hu
      have hu0 : 0 ≤ u := by positivity
      have e1 : ρ₁ / (8 * 4 ^ Np₁) * τ₁ / 4 + ρ₁ / (8 * 4 ^ Np₁) * τ₁ = (5 / 32) * u := by
        rw [hu]; field_simp; ring
      have e2 : ρ₁ * (τ₁ / 4 ^ Np₁) / 4 = (1 / 4) * u := by
        rw [hu]; field_simp
      rw [e1, e2]
      nlinarith
    linarith
  -- the shifted bases at the ball point
  have hshiftx : ∀ t, ‖P.shifted (j + 1) t x‖ ≤ 2 * W := by
    intro t
    have hsc1 : ∀ l : Fin m, j + 1 ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W :=
      fun l hl => hsc l (by omega)
    have hm := hmotD (j + 1) W ε hW hεpos hε1 x₀ x hx₀b hsc1 (hclose Cd hCd hCdC) t
    have hsum : ∑ t', ‖P.shifted (j + 1) t' x₀‖ ≤ card * W := by
      calc ∑ t', ‖P.shifted (j + 1) t' x₀‖ ≤ ∑ _t' : Fin P.count, W :=
            Finset.sum_le_sum fun t' _ => hshift t'
        _ = card * W := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm' : ‖P.shifted (j + 1) t x - P.shifted (j + 1) t x₀‖ ≤ W := by
      calc ‖P.shifted (j + 1) t x - P.shifted (j + 1) t x₀‖ ≤ ε * κ₆ * ∑ t', ‖P.shifted (j + 1) t' x₀‖ := hm
        _ ≤ ε₀ * κ₆ * (card * W) := by gcongr
        _ = (ε₀ * (κ₆ * card)) * W := by ring
        _ ≤ 1 * W := mul_le_mul_of_nonneg_right hK4' hW0.le
        _ = W := one_mul W
    have h1 := norm_le_norm_add_norm_sub' (P.shifted (j + 1) t x) (P.shifted (j + 1) t x₀)
    linarith [hshift t]
  -- the retained ratio at the ball point
  have hpolex : j ≤ g.ratioNode.val →
      2 ≤ 3 * smallPoleInverseRadius S ν * ‖Q.value (P.pointAt j x)‖ ∧
      -(9 / 32 * ‖Q.value (P.pointAt j x)‖) ≤ (Q.value (P.pointAt j x)).re ∧
      (smallPoleLattices S ν).Separated (Q.value (P.pointAt j x)) (δ / 2) ∧
      ‖Q.value (P.pointAt j x)‖ ≤ 2 * W := by
    intro hjk
    obtain ⟨-, hsec₀, hsep₀, hCW₀, -⟩ := hpole hjk
    obtain ⟨hc₀ne, hc₀inv, hc₀re⟩ := hsec₀
    obtain ⟨hsPIR0, -, -⟩ := small_poleInverseRadius_bounds S ν
    have hslot₀ : ∀ t, ‖(P.pointAt j x₀).1 t‖ ≤ κ.slot := by
      intro t
      by_cases he : P.Early j t
      · have h0 : (P.pointAt j x₀).1 t = 0 := by simp [FlagPresentation.pointAt, he]
        rw [h0, norm_zero]; exact hslot.le
      · have h1 : (P.pointAt j x₀).1 t = P.argument t x₀ := by simp [FlagPresentation.pointAt, he]
        rw [h1]; linarith [hlate t he]
    have hΔ := hmotC j W ε (by omega) hW hεpos (hεε₀.trans hε₀ε₁) x₀ x hbox hsc hslot₀ (hclose Cc hCc hCcC)
    set c₀ := Q.value (P.pointAt j x₀) with hc₀
    set c := Q.value (P.pointAt j x) with hc
    have hc₀pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀ne
    have hc₀big : 1 ≤ smallPoleInverseRadius S ν * ‖c₀‖ := by
      rw [norm_inv] at hc₀inv
      rw [inv_le_iff_one_le_mul₀ hc₀pos] at hc₀inv
      linarith
    have hq4 : -(1 / 4 * ‖c₀‖) ≤ c₀.re := by
      have hinv0 : c₀⁻¹ ≠ 0 := inv_ne_zero hc₀ne
      have h' : -(1 / 4 * ‖c₀⁻¹‖) ≤ (c₀⁻¹).re := by linarith
      have := small_sector_inv hinv0 h'
      rwa [inv_inv] at this
    have hεκ : ε * κ₅ ≤ 1 / 64 := (mul_le_mul_of_nonneg_right hεε₀ hκ₅).trans hK5
    have hΔ1 : ‖c - c₀‖ ≤ ‖c₀‖ / 64 := by
      calc ‖c - c₀‖ ≤ ε * κ₅ * ‖c₀‖ := hΔ
        _ ≤ 1 / 64 * ‖c₀‖ := mul_le_mul_of_nonneg_right hεκ (norm_nonneg _)
        _ = ‖c₀‖ / 64 := by ring
    have hΔ2 : Mf * ‖c - c₀‖ ≤ δ / 2 := by
      have hεκW : ε * κ₅ * ‖c₀‖ ≤ ε₀ * κ₅ * δ := by
        calc ε * κ₅ * ‖c₀‖ ≤ ε₀ * τ * κ₅ * W :=
              mul_le_mul (mul_le_mul_of_nonneg_right hετ hκ₅) hCW₀ (norm_nonneg _) (by positivity)
          _ = ε₀ * κ₅ * (τ * W) := by ring
          _ ≤ ε₀ * κ₅ * δ := mul_le_mul_of_nonneg_left hτW (by positivity)
      calc Mf * ‖c - c₀‖ ≤ Mf * (ε₀ * κ₅ * δ) := mul_le_mul_of_nonneg_left (hΔ.trans hεκW) hMf0.le
        _ = (ε₀ * κ₅) * Mf * δ := by ring
        _ ≤ (1 / (2 * Mf)) * Mf * δ := by gcongr
        _ = δ / 2 := by field_simp
    have hcn : ‖c₀‖ - ‖c₀‖ / 64 ≤ ‖c‖ := by
      have := norm_sub_norm_le c₀ c
      rw [norm_sub_rev] at this
      linarith
    have hcn' : ‖c‖ ≤ ‖c₀‖ + ‖c₀‖ / 64 := by
      have := norm_sub_norm_le c c₀
      linarith
    have hre : c₀.re - ‖c - c₀‖ ≤ c.re := by
      have h1 := Complex.abs_re_le_norm (c - c₀)
      rw [Complex.sub_re] at h1
      have h2 := neg_abs_le (c.re - c₀.re)
      linarith
    refine ⟨?_, ?_, ?_, by linarith⟩
    · have : smallPoleInverseRadius S ν * (‖c₀‖ - ‖c₀‖ / 64) ≤ smallPoleInverseRadius S ν * ‖c‖ :=
        mul_le_mul_of_nonneg_left hcn hsPIR0.le
      nlinarith
    · nlinarith [norm_nonneg c₀]
    · intro i q
      have h0 := hsep₀ i q
      have hmul : ((smallPoleLattices S ν).multiple i) ≤ Mf := by
        show (i.val : ℝ) + 1 ≤ (mixedRetainedLatticeBound S ν : ℝ) + 1
        have : i.val < mixedRetainedLatticeBound S ν := i.isLt
        have : (i.val : ℝ) ≤ mixedRetainedLatticeBound S ν := by exact_mod_cast this.le
        linarith
      have hmul0 : 0 ≤ (smallPoleLattices S ν).multiple i := ((smallPoleLattices S ν).multiple_positive i).le
      set Lq : ℂ := (((smallPoleLattices S ν).offset i + (smallPoleLattices S ν).period i * q : ℝ) : ℂ)
      set mu : ℂ := ((smallPoleLattices S ν).multiple i : ℂ)
      have hdecomp : mu * c₀ - Lq = (mu * c - Lq) - mu * (c - c₀) := by ring
      have htri := norm_sub_le (mu * c - Lq) (mu * (c - c₀))
      rw [← hdecomp] at htri
      have hmn : ‖mu * (c - c₀)‖ ≤ δ / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmul0]
        exact (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans hΔ2
      linarith
  -- membership at the ball point
  have hmem : x ∈ ((smallBasePres g (fastChartData A) ν hν).withRoomValue
      (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j) p)
      (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j) p)
      (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν (bandStage g.ratioNode j) p)
      (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν (bandStage g.ratioNode j) p)
        (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j) p))).extractDomain
        j := by
    refine ⟨hxo, ?_⟩
    show P.pointAt j x ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν (bandStage g.ratioNode j) p
    by_cases hratio : g.ratioNode.val < j
    · have hband : bandStage g.ratioNode j = true := by
        simpa [bandStage, decide_eq_true_iff] using hratio
      rw [hband]
      exact smallBin_true_room g G κ ν hν p j x hxo hxb hargx
    · have hband : bandStage g.ratioNode j = false := by
        simp only [bandStage]
        exact decide_eq_false hratio
      have hjk : j ≤ g.ratioNode.val := Nat.le_of_not_lt hratio
      rw [hband]
      obtain ⟨h2C, hsecx, hsepx, -⟩ := hpolex hjk
      exact smallBin_false_room g G I κ ν hν p j hjk x (δ / 2) (by positivity) hxo hxb hbin hargx h2C hsecx hsepx
  refine ⟨hmem, ?_⟩
  -- the point estimate at `2 W` and `δ / 2`
  have hxball : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) :=
    Metric.ball_subset_closedBall hxb
  have hpt := hat p terms htermsCut htermsCover x (2 * W) (δ / 2) (by linarith) (by positivity) (by linarith)
    hmem hxball hbin hpolex hcurx hshiftx
  refine fastBin_ball_arith (norm_nonneg _) hCst₁ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hW hδ hδ1 hρ₁
    hρpos hρρ₁ ?_
  exact hpt

end Hilbert16.MixedLayers
