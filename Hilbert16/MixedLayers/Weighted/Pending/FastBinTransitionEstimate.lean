import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastBaseUniformBound
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.FastShiftedMotion
import Hilbert16.MixedLayers.Weighted.Pending.BinTransitionShared
import Hilbert16.MixedLayers.Weighted.Pending.FastEndpointAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFactorBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFalseAnalyticWide
import Hilbert16.MixedLayers.Weighted.Pending.FastImbalanceOmega
import Hilbert16.MixedLayers.Weighted.Pending.FastInverseScale
import Hilbert16.MixedLayers.Weighted.Pending.FastJetCauchy
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastJointWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastLateArgumentMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastPointMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseLate
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleMargin
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioRelativeMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotShiftZero
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.RatioMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastTrueAnalyticWide
import Hilbert16.MixedLayers.Weighted.Pending.FastUnitLowerBall
import Hilbert16.MixedLayers.Weighted.Pending.FastValueJointAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FlagRowsLex
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.PrefixValueSmooth
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
import Hilbert16.Retest.PrefixSupport
/-!
# Fixed-degree transition tails on the bin domains
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}


end Hilbert16.MixedLayers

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
private theorem FlagPresentation.extract_transition_bound_rooms (P : FlagPresentation E) (j : ℕ) (hj : j < m)
    (α : Space j) (cut : ℝ) :
    ∃ (Nw : ℕ) (Cst : ℝ), 0 ≤ Cst ∧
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
              ∑ p ∈ P.droppedPairs j hj α cut 0,
                ‖Complex.exp (-(P.nodeExponent j hj (p.1 + p.2) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
  classical
  let matchSet := (P.matches_finite' j hj.le α).toFinset
  let Nw : ℕ := matchSet.sup (fun β => ∑ t, β t) + 1
  let Cst : ℝ := (4 / 3 : ℝ) ^ P.count
  refine ⟨Nw, Cst, pow_nonneg (by norm_num) _, ?_⟩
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

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

set_option maxHeartbeats 3200000

private theorem fast_amplitudes_norm_le (u : MixedCoefficientPoint S) :
    ‖fastAmplitudes u‖ ≤ ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [fastAmplitudes, Fin.append_left]
    exact (norm_le_pi_norm u.1 j).trans (norm_fst_le u)
  · intro j
    simp only [fastAmplitudes, Fin.append_right]
    exact (norm_le_pi_norm u.2.1 j).trans ((norm_fst_le u.2).trans (norm_snd_le u))

private theorem fast_amplitudes_add (u v : MixedCoefficientPoint S) :
    fastAmplitudes (u + v) = fastAmplitudes u + fastAmplitudes v := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> simp [fastAmplitudes, Fin.append_left, Fin.append_right]

private theorem fast_exp_shift_norm_le (s r : ℝ) (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖Complex.exp (-(s : ℂ) * z)‖ ≤ Real.exp (|s| * r) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc (-(s : ℂ) * z).re ≤ ‖-(s : ℂ) * z‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ = |s| * ‖z‖ := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |s| * r := mul_le_mul_of_nonneg_left hz (abs_nonneg s)

private theorem fast_slotShift_norm_lt_two {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (ν ρ B : ℝ)
    (hρ : 0 ≤ ρ) (hBν : |fastChargeWeight ν| ≤ B)
    (hBω : |(fastOmega S : ℝ)| ≤ B) (hfactor : (1 + ρ) * Real.exp (B * ρ) < 8 / 7)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hz : ∀ t, ‖z t‖ ≤ 7 / 4 * κ.slot)
    (v : ℂ × ℂ) (hv : ∀ c, ‖fastClockShift v c‖ ≤ ρ) :
    ∀ t, ‖fastSlotShift g (fastOmega S : ℝ) ν v z t‖ < 2 * κ.slot := by
  intro t
  have hA : 0 < 7 / 4 * κ.slot := mul_pos (by norm_num) κ.slot_pos
  have hB0 : 0 ≤ B := (abs_nonneg (fastChargeWeight ν)).trans hBν
  have hcharge : ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 1)‖ ≤
      Real.exp (B * ρ) := by
    calc ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 1)‖
        ≤ Real.exp (|fastChargeWeight ν| * ρ) := fast_exp_shift_norm_le _ _ _ (hv 1)
      _ ≤ Real.exp (B * ρ) := Real.exp_le_exp.mpr (by gcongr)
  have hshift : ‖Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖ ≤
      Real.exp (B * ρ) := by
    calc ‖Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖
        ≤ Real.exp (|(fastOmega S : ℝ)| * ρ) := fast_exp_shift_norm_le _ _ _ (hv 0)
      _ ≤ Real.exp (B * ρ) := Real.exp_le_exp.mpr (by gcongr)
  have hshiftTerm : ‖fastSlotAt g z .shift trivial‖ ≤ 7 / 4 * κ.slot := by
    unfold fastSlotAt
    exact hz _
  have hlead (c : Fin 2) : ‖fastSlotAt g z (.leadInverse c) (by trivial)‖ ≤ 7 / 4 * κ.slot := by
    unfold fastSlotAt
    exact hz _
  have hordinary : ‖(z t + fastClockShift v 0 * fastSlotAt g z .shift trivial) *
      Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖ < 2 * κ.slot := by
    rw [norm_mul]
    have hsum : ‖z t + fastClockShift v 0 * fastSlotAt g z .shift trivial‖ ≤
        (1 + ρ) * (7 / 4 * κ.slot) := by
      calc ‖z t + fastClockShift v 0 * fastSlotAt g z .shift trivial‖
          ≤ ‖z t‖ + ‖fastClockShift v 0 * fastSlotAt g z .shift trivial‖ := norm_add_le _ _
        _ ≤ 7 / 4 * κ.slot + ρ * (7 / 4 * κ.slot) := by
          gcongr
          · exact hz t
          · rw [norm_mul]
            exact mul_le_mul (hv 0) hshiftTerm (norm_nonneg _) hρ
        _ = (1 + ρ) * (7 / 4 * κ.slot) := by ring
    calc ‖z t + fastClockShift v 0 * fastSlotAt g z .shift trivial‖ *
          ‖Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖
        ≤ ((1 + ρ) * (7 / 4 * κ.slot)) * Real.exp (B * ρ) :=
          mul_le_mul hsum hshift (norm_nonneg _) (by positivity)
      _ = ((1 + ρ) * Real.exp (B * ρ)) * (7 / 4 * κ.slot) := by ring
      _ < (8 / 7 : ℝ) * (7 / 4 * κ.slot) := mul_lt_mul_of_pos_right hfactor hA
      _ = 2 * κ.slot := by ring
  have htheta (c : Fin 2) :
      ‖z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial)‖ < 2 * κ.slot := by
    calc ‖z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial)‖
        ≤ (1 + ρ) * (7 / 4 * κ.slot) := by
          calc _ ≤ ‖z t‖ + ‖fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial)‖ := norm_add_le _ _
            _ ≤ 7 / 4 * κ.slot + ρ * (7 / 4 * κ.slot) := by
              gcongr
              · exact hz t
              · rw [norm_mul]
                exact mul_le_mul (hv c) (hlead c) (norm_nonneg _) hρ
            _ = (1 + ρ) * (7 / 4 * κ.slot) := by ring
      _ ≤ (1 + ρ) * Real.exp (B * ρ) * (7 / 4 * κ.slot) := by
          have hExp : 1 ≤ Real.exp (B * ρ) := Real.one_le_exp_iff.mpr (mul_nonneg hB0 hρ)
          have hfactor' : 1 + ρ ≤ (1 + ρ) * Real.exp (B * ρ) := by
            calc 1 + ρ = (1 + ρ) * 1 := by ring
              _ ≤ (1 + ρ) * Real.exp (B * ρ) := mul_le_mul_of_nonneg_left hExp (by positivity)
          calc (1 + ρ) * (7 / 4 * κ.slot) ≤
                ((1 + ρ) * Real.exp (B * ρ)) * (7 / 4 * κ.slot) :=
                  mul_le_mul_of_nonneg_right hfactor' (by positivity)
            _ = (1 + ρ) * Real.exp (B * ρ) * (7 / 4 * κ.slot) := by ring
      _ < 2 * κ.slot := by
          calc _ < (8 / 7 : ℝ) * (7 / 4 * κ.slot) := by
                exact mul_lt_mul_of_pos_right hfactor (by positivity)
            _ = 2 * κ.slot := by ring
  have hsimple : ‖z t‖ * Real.exp (B * ρ) < 2 * κ.slot := by
    calc ‖z t‖ * Real.exp (B * ρ)
        ≤ (7 / 4 * κ.slot) * Real.exp (B * ρ) := mul_le_mul_of_nonneg_right (hz t) (by positivity)
      _ = 1 * ((7 / 4 * κ.slot) * Real.exp (B * ρ)) := by ring
      _ ≤ (1 + ρ) * ((7 / 4 * κ.slot) * Real.exp (B * ρ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 + ρ) * Real.exp (B * ρ) * (7 / 4 * κ.slot) := by ring
      _ < 2 * κ.slot := by
          calc _ < (8 / 7 : ℝ) * (7 / 4 * κ.slot) := by
                exact mul_lt_mul_of_pos_right hfactor (by positivity)
            _ = 2 * κ.slot := by ring
  cases hs : ((fastSlotEquiv g).symm t).1 with
  | charge =>
      simp only [fastSlotShift, hs]
      calc ‖z t * Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 1)‖
          = ‖z t‖ * ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 1)‖ := norm_mul _ _
        _ ≤ ‖z t‖ * Real.exp (B * ρ) := mul_le_mul_of_nonneg_left hcharge (norm_nonneg _)
        _ < 2 * κ.slot := hsimple
  | shift =>
      simp only [fastSlotShift, hs]
      calc ‖z t * Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖
          = ‖z t‖ * ‖Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖ := norm_mul _ _
        _ ≤ ‖z t‖ * Real.exp (B * ρ) := mul_le_mul_of_nonneg_left hshift (norm_nonneg _)
        _ < 2 * κ.slot := hsimple
  | shiftNode l =>
      simp only [fastSlotShift, hs]
      calc ‖z t * Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖
          = ‖z t‖ * ‖Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖ := norm_mul _ _
        _ ≤ ‖z t‖ * Real.exp (B * ρ) := mul_le_mul_of_nonneg_left hshift (norm_nonneg _)
        _ < 2 * κ.slot := hsimple
  | shiftOrdinary =>
      simp only [fastSlotShift, hs]
      simpa [otherMixedClock] using hordinary
  | inverse =>
      simpa [fastSlotShift, hs] using
        (lt_of_le_of_lt (hz t) (by nlinarith [κ.slot_pos]))
  | thetaNode c l =>
      simpa [fastSlotShift, hs] using
        (lt_of_le_of_lt (hz t) (by nlinarith [κ.slot_pos]))
  | thetaOrdinary c =>
      simp only [fastSlotShift, hs]
      exact htheta c
  | leadInverse c =>
      simpa [fastSlotShift, hs] using
        (lt_of_le_of_lt (hz t) (by nlinarith [κ.slot_pos]))

private theorem fast_correction_shift_close {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (ν ρ : ℝ) (hρ : 0 ≤ ρ) (c : Fin 2) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hz : ∀ t, ‖z t‖ ≤ 7 / 4 * κ.slot)
    (hv : ∀ c, ‖fastClockShift v c‖ ≤ ρ) :
    ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        fastSlotShift g (fastOmega S : ℝ) ν v z t -
      ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ ≤ ρ / 4 := by
  have hlead (c : Fin 2) : ‖fastSlotAt g z (.leadInverse c) (by trivial)‖ ≤ 2 * κ.slot := by
    unfold fastSlotAt
    exact (hz _).trans (by nlinarith [κ.slot_pos])
  have hleadTerm (c : Fin 2) :
      ‖fastThetaCoeff g c (.thetaOrdinary c) *
        (fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial))‖ ≤
      ‖fastThetaCoeff g c (.thetaOrdinary c)‖ * (ρ * (2 * κ.slot)) := by
    calc ‖fastThetaCoeff g c (.thetaOrdinary c) *
          (fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial))‖ =
        ‖fastThetaCoeff g c (.thetaOrdinary c)‖ *
          (‖fastClockShift v c‖ * ‖fastSlotAt g z (.leadInverse c) (by trivial)‖) := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖fastThetaCoeff g c (.thetaOrdinary c)‖ * (ρ * (2 * κ.slot)) := by
            apply mul_le_mul_of_nonneg_left
            · calc ‖fastClockShift v c‖ * ‖fastSlotAt g z (.leadInverse c) (by trivial)‖
                  ≤ ρ * ‖fastSlotAt g z (.leadInverse c) (by trivial)‖ :=
                    mul_le_mul_of_nonneg_right (hv c) (norm_nonneg _)
                _ ≤ ρ * (2 * κ.slot) := mul_le_mul_of_nonneg_left (hlead c) hρ
            · exact norm_nonneg _
  have hterm : ∀ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
      (fastSlotShift g (fastOmega S : ℝ) ν v z t - z t)‖ ≤
        ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * (ρ * (2 * κ.slot)) := by
    intro t
    cases hs : ((fastSlotEquiv g).symm t).1 with
    | thetaOrdinary c' =>
        by_cases hcc : c' = c
        · subst c'
          have hshift : fastSlotShift g (fastOmega S : ℝ) ν v z t =
              z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial) := by
            simp [fastSlotShift, hs]
          rw [hshift]
          have hdiff : (z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial)) - z t =
              fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial) := by abel
          rw [hdiff]
          exact hleadTerm c
        · simp [fastSlotShift, fastThetaCoeff, hs, hcc]
    | charge => simp [fastSlotShift, fastThetaCoeff, hs]
    | shift => simp [fastSlotShift, fastThetaCoeff, hs]
    | shiftNode l => simp [fastSlotShift, fastThetaCoeff, hs]
    | shiftOrdinary => simp [fastSlotShift, fastThetaCoeff, hs]
    | inverse => simp [fastSlotShift, fastThetaCoeff, hs]
    | thetaNode c' l =>
        have hrhs : 0 ≤ ‖fastThetaCoeff g c (.thetaNode c' l)‖ * (ρ * (2 * κ.slot)) :=
          mul_nonneg (norm_nonneg _) (mul_nonneg hρ (mul_nonneg (by norm_num) κ.slot_pos.le))
        simpa [fastSlotShift, hs] using hrhs
    | leadInverse c' => simp [fastSlotShift, fastThetaCoeff, hs]
  have hcoeff :
      (∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) ≤
        ∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) := by
    have heq : (∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) =
        ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ := by
      exact (fastSlotEquiv g).symm.sum_comp (fun s => ‖fastThetaCoeff g c s.1‖)
    rw [heq]
    have hc_cases : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    rcases hc_cases with hc | hc
    · rw [hc]
      refine Finset.sum_le_sum fun s hs => ?_
      nlinarith [norm_nonneg (fastThetaCoeff g 1 s.1)]
    · rw [hc]
      refine Finset.sum_le_sum fun s hs => ?_
      nlinarith [norm_nonneg (fastThetaCoeff g 0 s.1)]
  have hsum_bound : κ.slot *
      (∑ s : FastSlotIndex g, (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)) ≤ 1 / 8 := by
    have hterms : 0 ≤ ∑ s : FastSlotIndex g,
        (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [κ.slot_small]
  have hsum :
      ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          (fastSlotShift g (fastOmega S : ℝ) ν v z t - z t)‖ ≤
        (∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) * (ρ * (2 * κ.slot)) := by
    calc _ ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          (fastSlotShift g (fastOmega S : ℝ) ν v z t - z t)‖ := norm_sum_le _ _
      _ ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * (ρ * (2 * κ.slot)) :=
          Finset.sum_le_sum fun t ht => hterm t
      _ = _ := by rw [← Finset.sum_mul]
  calc ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          fastSlotShift g (fastOmega S : ℝ) ν v z t -
        ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ =
      ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          (fastSlotShift g (fastOmega S : ℝ) ν v z t - z t)‖ := by
        congr 1
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro t ht
        ring
    _ ≤ (∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) * (ρ * (2 * κ.slot)) := hsum
    _ ≤ (∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)) * (ρ * (2 * κ.slot)) := by
        exact mul_le_mul_of_nonneg_right hcoeff
          (mul_nonneg hρ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) κ.slot_pos.le))
    _ = ρ * 2 * (κ.slot *
          (∑ s : FastSlotIndex g,
            (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖))) := by ring
    _ ≤ ρ * 2 * (1 / 8) := by gcongr
    _ = ρ / 4 := by ring

/-- After the ratio transition the word jet of the presentation value is bounded independently of the bin on the points
whose coefficient point lies in the `7/4` room radii and whose small arguments lie in the `7/4` slot polydisc, where the
truncated inverse-ratio series is dominated with ratio `5/12`. Source: `08-mixed.tex:1073–1137,1130–1135,1166–1183`. -/
private theorem fastValue_true_uniform_bound {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (p : ℤ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n),
      y.2 ∈ (fastChartData A).ordinaryDomain →
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ ≤ 7 / 4 * κ.amplitude →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ < 7 / 4 * κ.state →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 - complexify S.parameterCenter‖ < 7 / 4 * κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 7 / 4 * κ.slot) →
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ →
      (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate *
          ‖((fastPoleRatio g (fastExtension D)).value y)⁻¹‖ ≤ 5 / 12 →
      ‖fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p y‖ ≤ M₀ := by
  obtain ⟨M_b, hM_b, hbase⟩ := fastBaseValueAt_true_uniform_bound g Φ κ ν
  obtain ⟨K₀, hK₀, hjet⟩ := norm_mixedOutputJet_le C word
  let B : ℝ := max |fastChargeWeight ν| |(fastOmega S : ℝ)|
  let ρs : ℝ := min (1 / 64) (Real.log (9 / 8) / (B + 1))
  let ρ : ℝ := min ρs (min (κ.amplitude / 8) (min (κ.state / 4) (κ.parameter / 4)) )
  have hB : 0 ≤ B := by simp [B]
  have hlog : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
  have hρs : 0 < ρs := lt_min (by norm_num) (div_pos hlog (by positivity))
  have hρ : 0 < ρ := by
    change 0 < min ρs (min (κ.amplitude / 8) (min (κ.state / 4) (κ.parameter / 4)))
    exact lt_min hρs (lt_min (div_pos κ.amplitude_pos (by norm_num))
      (lt_min (div_pos κ.state_pos (by norm_num)) (div_pos κ.parameter_pos (by norm_num))))
  have hρs' : ρ ≤ ρs := min_le_left _ _
  have hρamp : ρ ≤ κ.amplitude / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hρstate : ρ ≤ κ.state / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρparam : ρ ≤ κ.parameter / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρsmall : ρ ≤ 1 / 64 := hρs'.trans (min_le_left _ _)
  have hρlog : ρ ≤ Real.log (9 / 8) / (B + 1) := hρs'.trans (min_le_right _ _)
  have hBρ : B * ρ ≤ Real.log (9 / 8) := by
    have h' : ρ * (B + 1) ≤ Real.log (9 / 8) := (le_div_iff₀ (by positivity)).mp hρlog
    calc B * ρ ≤ (B + 1) * ρ := by nlinarith
      _ = ρ * (B + 1) := by ring
      _ ≤ Real.log (9 / 8) := h'
  have hExp : Real.exp (B * ρ) ≤ 9 / 8 := by
    calc Real.exp (B * ρ) ≤ Real.exp (Real.log (9 / 8)) := Real.exp_le_exp.mpr hBρ
      _ = 9 / 8 := Real.exp_log (by norm_num)
  have hfactor : (1 + ρ) * Real.exp (B * ρ) < 8 / 7 := by
    calc (1 + ρ) * Real.exp (B * ρ) ≤ (1 + (1 / 64 : ℝ)) * (9 / 8) := by
          gcongr
      _ < 8 / 7 := by norm_num
  refine ⟨K₀ * M_b / ρ ^ word.length, by positivity, ?_⟩
  intro p y hOrd hAmp hState hParam hSlots hFloor hGeom
  let U := fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p
  let V := {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S) |
    q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
      ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2),
        fastCoefficientPoint (fastChartData A) q.1.2 + q.2.2) ∈ U}
  have hU : IsOpen U :=
    fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p
  have hF : AnalyticOnNhd ℂ
      (fun q => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p q.1 q.2) U := by
    simpa [U] using fastBaseValueAt_analytic_joint g Φ κ ν true p
  have hshift := analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p hU hF
  have hV : IsOpen V ∧ AnalyticOnNhd ℂ
      (fun q => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p q.1 q.2) V := by
    simpa [V, U] using hshift
  let Q := fastPoleRatio g (fastExtension D)
  have hslot2 : ∀ t, ‖y.1 t‖ ≤ 2 * κ.slot := fun t => by
    have ht := hSlots t
    nlinarith [κ.slot_pos]
  let f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ :=
    fun v => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p y v
  have hShiftFacts : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ,
      (y, v) ∈ V ∧ ‖f v‖ ≤ M_b := by
    intro v hv
    have hvnorm : ‖v‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hvclock : ∀ c : Fin 2, ‖fastClockShift v.1 c‖ ≤ ρ := by
      intro c
      unfold fastClockShift
      split_ifs with hc
      · exact (norm_fst_le v.1).trans ((norm_fst_le v).trans hvnorm.le)
      · exact (norm_snd_le v.1).trans ((norm_fst_le v).trans hvnorm.le)
    let z' := fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1
    let pt := fastCoefficientPoint (fastChartData A) y.2
    let pt' := pt + v.2
    have hSlots' : ∀ t, ‖z' t‖ < 2 * κ.slot := by
      intro t
      simpa [z'] using fast_slotShift_norm_lt_two g κ ν ρ B hρ.le
        (by simp [B]) (by simp [B]) hfactor y.1 hSlots v.1 hvclock t
    have hAmpPert : ‖fastAmplitudes pt'‖ ≤ ‖fastAmplitudes pt‖ + ρ := by
      calc ‖fastAmplitudes pt'‖ = ‖fastAmplitudes pt + fastAmplitudes v.2‖ := by
            simp only [pt', fast_amplitudes_add]
        _ ≤ ‖fastAmplitudes pt‖ + ‖fastAmplitudes v.2‖ := norm_add_le _ _
        _ ≤ ‖fastAmplitudes pt‖ + ‖v.2‖ := add_le_add_right (fast_amplitudes_norm_le _) _
        _ ≤ ‖fastAmplitudes pt‖ + ρ := add_le_add_right (norm_snd_le v |>.trans hvnorm.le) _
    have hAmp' : ‖fastAmplitudes pt'‖ < 2 * κ.amplitude := by
      calc ‖fastAmplitudes pt'‖ ≤ 7 / 4 * κ.amplitude + ρ := hAmpPert.trans (add_le_add_left hAmp ρ)
        _ ≤ 7 / 4 * κ.amplitude + κ.amplitude / 8 := add_le_add_right hρamp _
        _ < 2 * κ.amplitude := by nlinarith [κ.amplitude_pos]
    have hstatePert : ‖v.2.2.2.1‖ ≤ ρ := by
      calc ‖v.2.2.2.1‖ ≤ ‖v.2.2.2‖ := norm_fst_le _
        _ ≤ ‖v.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2‖ := norm_snd_le _
        _ ≤ ‖v‖ := norm_snd_le v
        _ ≤ ρ := hvnorm.le
    have hstate' : ‖pt'.2.2.1‖ < 2 * κ.state := by
      have hstateTriangle : ‖pt'.2.2.1‖ ≤ ‖pt.2.2.1‖ + ‖v.2.2.2.1‖ := by
        simpa [pt'] using (norm_add_le pt.2.2.1 v.2.2.2.1)
      calc ‖pt'.2.2.1‖ ≤ ‖pt.2.2.1‖ + ‖v.2.2.2.1‖ := hstateTriangle
        _ < 7 / 4 * κ.state + ρ := add_lt_add_of_lt_of_le hState hstatePert
        _ ≤ 2 * κ.state := by nlinarith [hρstate]
    have hparamPert : ‖v.2.2.2.2‖ ≤ ρ := by
      calc ‖v.2.2.2.2‖ ≤ ‖v.2.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2‖ := norm_snd_le _
        _ ≤ ‖v‖ := norm_snd_le v
        _ ≤ ρ := hvnorm.le
    have hparam' : ‖pt'.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter := by
      have hsplit : pt'.2.2.2 - complexify S.parameterCenter =
          (pt.2.2.2 - complexify S.parameterCenter) + (v.2).2.2.2 := by
        change (pt.2.2.2 + (v.2).2.2.2) - complexify S.parameterCenter = _
        abel
      rw [hsplit]
      calc ‖(pt.2.2.2 - complexify S.parameterCenter) + v.2.2.2.2‖ ≤
            ‖pt.2.2.2 - complexify S.parameterCenter‖ + ‖v.2.2.2.2‖ := norm_add_le _ _
        _ < 7 / 4 * κ.parameter + ρ := add_lt_add_of_lt_of_le hParam hparamPert
        _ ≤ 2 * κ.parameter := by nlinarith [hρparam]
    have hratio : (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate *
        ‖(Q.value (z', y.2))⁻¹‖ ≤ 1 / 2 := by
      let N₀ := ∑ t, Q.numerator t y.2 * y.1 t
      let D₀ := ∑ t, Q.denominator t y.2 * y.1 t
      let N₁ := ∑ t, Q.numerator t y.2 * z' t
      let D₁ := ∑ t, Q.denominator t y.2 * z' t
      have hNclose : ‖N₁ - N₀‖ ≤ ρ / 4 := by
        simpa [N₁, N₀, Q, fastPoleRatio] using
          fast_correction_shift_close g κ ν ρ hρ.le 1 v.1 y.1 hSlots hvclock
      have hDclose : ‖D₁ - D₀‖ ≤ ρ / 4 := by
        simpa [D₁, D₀, Q, fastPoleRatio, otherMixedClock] using
          fast_correction_shift_close g κ ν ρ hρ.le 0 v.1 y.1 hSlots hvclock
      obtain ⟨hN₀small, hD₀small⟩ := fastPoleRatio_corrections_small g Φ κ
        (fastExtension D) y.1 hslot2 y.2
      obtain ⟨hN₁small, hD₁small⟩ := fastPoleRatio_corrections_small g Φ κ
        (fastExtension D) z' (fun t => (hSlots' t).le) y.2
      have hN₀low : 3 / 4 ≤ ‖(1 : ℂ) + N₀‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (-N₀)
        rw [norm_one, norm_neg, sub_neg_eq_add] at h
        linarith [hN₀small]
      have hN₁low : 3 / 4 ≤ ‖(1 : ℂ) + N₁‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (-N₁)
        rw [norm_one, norm_neg, sub_neg_eq_add] at h
        linarith [hN₁small]
      have hD₀low : 3 / 4 ≤ ‖(1 : ℂ) + D₀‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (-D₀)
        rw [norm_one, norm_neg, sub_neg_eq_add] at h
        linarith [hD₀small]
      have hNstep : ‖(1 : ℂ) + N₀‖ ≤ ‖(1 : ℂ) + N₁‖ + ρ / 4 := by
        have heq : (1 : ℂ) + N₀ = (1 + N₁) + (N₀ - N₁) := by abel
        rw [heq]
        calc ‖(1 : ℂ) + N₁ + (N₀ - N₁)‖ ≤ ‖(1 : ℂ) + N₁‖ + ‖N₀ - N₁‖ := norm_add_le _ _
          _ = ‖(1 : ℂ) + N₁‖ + ‖N₁ - N₀‖ := by rw [show N₀ - N₁ = -(N₁ - N₀) by abel, norm_neg]
          _ ≤ ‖(1 : ℂ) + N₁‖ + ρ / 4 := add_le_add_right hNclose _
      have hDstep : ‖(1 : ℂ) + D₁‖ ≤ ‖(1 : ℂ) + D₀‖ + ρ / 4 := by
        have heq : (1 : ℂ) + D₁ = (1 + D₀) + (D₁ - D₀) := by abel
        rw [heq]
        calc ‖(1 : ℂ) + D₀ + (D₁ - D₀)‖ ≤ ‖(1 : ℂ) + D₀‖ + ‖D₁ - D₀‖ := norm_add_le _ _
          _ ≤ ‖(1 : ℂ) + D₀‖ + ρ / 4 := add_le_add_right hDclose _
      have hNratio : ‖(1 : ℂ) + N₀‖ ≤ (1 + ρ / 3) * ‖(1 : ℂ) + N₁‖ := by
        have hmul := mul_le_mul_of_nonneg_left hN₁low (by positivity : 0 ≤ ρ / 3)
        calc ‖(1 : ℂ) + N₀‖ ≤ ‖(1 : ℂ) + N₁‖ + ρ / 4 := hNstep
          _ ≤ ‖(1 : ℂ) + N₁‖ + ρ / 3 * ‖(1 : ℂ) + N₁‖ := by linarith
          _ = (1 + ρ / 3) * ‖(1 : ℂ) + N₁‖ := by ring
      have hDratio : ‖(1 : ℂ) + D₁‖ ≤ (1 + ρ / 3) * ‖(1 : ℂ) + D₀‖ := by
        have hmul := mul_le_mul_of_nonneg_left hD₀low (by positivity : 0 ≤ ρ / 3)
        calc ‖(1 : ℂ) + D₁‖ ≤ ‖(1 : ℂ) + D₀‖ + ρ / 4 := hDstep
          _ ≤ ‖(1 : ℂ) + D₀‖ + ρ / 3 * ‖(1 : ℂ) + D₀‖ := by linarith
          _ = (1 + ρ / 3) * ‖(1 : ℂ) + D₀‖ := by ring
      have hunit : 0 < ‖Q.unit y.2‖ := by
        have hcut : 0 < 2048 * κ.cutoff := mul_pos (by norm_num) κ.cutoff_pos
        have hFloor' : 2048 * κ.cutoff < ‖Q.unit y.2‖ := by
          simpa [Q, fastPoleRatio] using hFloor
        exact lt_trans hcut hFloor'
      have hden₀ : 0 < ‖Q.unit y.2‖ * ‖(1 : ℂ) + N₀‖ :=
        mul_pos hunit (lt_of_lt_of_le (by norm_num) hN₀low)
      have hden₁ : 0 < ‖Q.unit y.2‖ * ‖(1 : ℂ) + N₁‖ :=
        mul_pos hunit (lt_of_lt_of_le (by norm_num) hN₁low)
      have hdenratio : ‖Q.unit y.2‖ * ‖(1 : ℂ) + N₀‖ ≤
          (1 + ρ / 3) * (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₁‖) := by
        calc ‖Q.unit y.2‖ * ‖(1 : ℂ) + N₀‖ ≤
              ‖Q.unit y.2‖ * ((1 + ρ / 3) * ‖(1 : ℂ) + N₁‖) :=
                mul_le_mul_of_nonneg_left hNratio (norm_nonneg _)
          _ = (1 + ρ / 3) * (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₁‖) := by ring
      have hnumratio : ‖z' Q.inverseSlot * ((1 : ℂ) + D₁)‖ ≤
          (1 + ρ / 3) * ‖y.1 Q.inverseSlot * ((1 : ℂ) + D₀)‖ := by
        have hinvslot : z' Q.inverseSlot = y.1 Q.inverseSlot := by
          let inv : FastSlotIndex g := ⟨FastSlot.inverse, by trivial⟩
          change fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1 (fastSlotEquiv g inv) =
            y.1 (fastSlotEquiv g inv)
          unfold fastSlotShift
          rw [Equiv.symm_apply_apply]
        rw [norm_mul, norm_mul, hinvslot]
        calc ‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₁‖ ≤
              ‖y.1 Q.inverseSlot‖ * ((1 + ρ / 3) * ‖(1 : ℂ) + D₀‖) :=
                mul_le_mul_of_nonneg_left hDratio (norm_nonneg _)
          _ = (1 + ρ / 3) * (‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖) := by ring
      have hval₀ : ((Q.value (y.1, y.2))⁻¹) =
          y.1 Q.inverseSlot * ((1 : ℂ) + D₀) /
            (Q.unit y.2 * ((1 : ℂ) + N₀)) := by
        simp only [RationalPoleRatio.value]
        rw [inv_div]
      have hval₁ : ((Q.value (z', y.2))⁻¹) =
          z' Q.inverseSlot * ((1 : ℂ) + D₁) /
            (Q.unit y.2 * ((1 : ℂ) + N₁)) := by
        simp only [RationalPoleRatio.value]
        rw [inv_div]
      have hnorm₀ : ‖(Q.value (y.1, y.2))⁻¹‖ =
          ‖y.1 Q.inverseSlot * ((1 : ℂ) + D₀)‖ /
            ‖Q.unit y.2 * ((1 : ℂ) + N₀)‖ := by rw [hval₀, norm_div]
      have hnorm₁ : ‖(Q.value (z', y.2))⁻¹‖ =
          ‖z' Q.inverseSlot * ((1 : ℂ) + D₁)‖ /
            ‖Q.unit y.2 * ((1 : ℂ) + N₁)‖ := by rw [hval₁, norm_div]
      have hrel : ‖(Q.value (z', y.2))⁻¹‖ ≤
          (1 + ρ / 3) ^ 2 * ‖(Q.value (y.1, y.2))⁻¹‖ := by
        rw [hnorm₁, hnorm₀, norm_mul, norm_mul, norm_mul, norm_mul]
        have hnumratio' : ‖z' Q.inverseSlot‖ * ‖(1 : ℂ) + D₁‖ ≤
            (1 + ρ / 3) * (‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖) := by
          simpa only [norm_mul] using hnumratio
        calc ‖z' Q.inverseSlot‖ * ‖(1 : ℂ) + D₁‖ /
              (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₁‖) ≤
              ((1 + ρ / 3) * (‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖)) /
                (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₁‖) :=
                  div_le_div_of_nonneg_right hnumratio' hden₁.le
          _ ≤ (1 + ρ / 3) ^ 2 *
                ((‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖) /
                  (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₀‖)) := by
            have hcpos : 0 ≤ 1 + ρ / 3 := by positivity
            have hnum0 : 0 ≤ ‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖ := by positivity
            have hscale : ‖Q.unit y.2‖ * ‖(1 : ℂ) + N₀‖ ≤
                (1 + ρ / 3) * (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₁‖) := hdenratio
            have heq : (1 + ρ / 3) ^ 2 *
                ((‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖) /
                  (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₀‖)) =
                ((1 + ρ / 3) ^ 2 * (‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖)) /
                  (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₀‖) := by ring
            rw [heq, div_le_div_iff₀ hden₁ hden₀]
            calc ((1 + ρ / 3) * (‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖)) *
                  (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₀‖) ≤
                ((1 + ρ / 3) * (‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖)) *
                  ((1 + ρ / 3) * (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₁‖)) :=
                    mul_le_mul_of_nonneg_left hscale (by positivity)
              _ = (1 + ρ / 3) ^ 2 * (‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + D₀‖) *
                    (‖Q.unit y.2‖ * ‖(1 : ℂ) + N₁‖) := by ring
      have hcfac : (1 + ρ / 3) ^ 2 ≤ 6 / 5 := by
        have hlin : 1 + ρ / 3 ≤ 31 / 30 := by nlinarith
        calc (1 + ρ / 3) ^ 2 ≤ (31 / 30 : ℝ) ^ 2 := by nlinarith
          _ ≤ 6 / 5 := by norm_num
      have hrel' : ‖(Q.value (z', y.2))⁻¹‖ ≤
          (6 / 5) * ‖(Q.value (y.1, y.2))⁻¹‖ := by
        calc _ ≤ (1 + ρ / 3) ^ 2 * ‖(Q.value (y.1, y.2))⁻¹‖ := hrel
          _ ≤ (6 / 5) * ‖(Q.value (y.1, y.2))⁻¹‖ :=
            mul_le_mul_of_nonneg_right hcfac (norm_nonneg _)
      have hcoef : 0 ≤ (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate :=
        mul_nonneg (Nat.cast_nonneg _) κ.gevreyRate_pos.le
      calc (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate *
            ‖(Q.value (z', y.2))⁻¹‖ ≤
          (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate *
            ((6 / 5) * ‖(Q.value (y.1, y.2))⁻¹‖) := mul_le_mul_of_nonneg_left hrel' hcoef
        _ = (6 / 5) * ((fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate *
            ‖(Q.value (y.1, y.2))⁻¹‖) := by ring
        _ ≤ (6 / 5) * (5 / 12) := by gcongr
        _ = 1 / 2 := by norm_num
    have hN' : ‖∑ t, Q.numerator t y.2 * z' t‖ ≤ 1 / 4 := by
      exact (fastPoleRatio_corrections_small g Φ κ (fastExtension D) z'
        (fun t => (hSlots' t).le) y.2).1
    have hunit : Q.unit y.2 ≠ 0 := by
      have hFloor' : 2048 * κ.cutoff < ‖Q.unit y.2‖ := by
        simpa [Q, fastPoleRatio] using hFloor
      intro hzero
      rw [hzero, norm_zero] at hFloor'
      have := κ.cutoff_pos
      nlinarith
    have hfactorNonzero : (1 : ℂ) + ∑ t, Q.numerator t y.2 * z' t ≠ 0 := by
      intro hzero
      have hsum : ∑ t, Q.numerator t y.2 * z' t = -1 := by
        linear_combination hzero
      have hnorm := hN'
      rw [hsum, norm_neg, norm_one] at hnorm
      norm_num at hnorm
    have hjoint : ((z', y.2), pt') ∈ U := by
      refine ⟨hOrd, hAmp', hstate', hparam', hSlots', ?_, ?_, hFloor⟩
      · simpa [Q, fastPoleRatio] using mul_ne_zero hunit hfactorNonzero
      · intro hfalse
        cases hfalse
    have hqmem : (y, v) ∈ V := by
      exact ⟨hOrd, by simpa [z', pt', U] using hjoint⟩
    refine ⟨hqmem, ?_⟩
    have hbase' := hbase p (z', y.2) pt' hAmp'.le hstate' hparam'
      (fun t ht => (hSlots' t).le) hratio
    have hval : f v = fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p
        (z', y.2) pt' := rfl
    rw [hval]
    exact hbase'
  have hAnalytic : AnalyticOnNhd ℂ f (Metric.ball 0 ρ) := by
    intro v hv
    have hanalytic := (hV.2 (y, v) (hShiftFacts v hv).1).comp
      (analyticAt_const.prod analyticAt_id)
    simpa [f, Function.comp_def] using hanalytic
  have hBound : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ,
      ‖f v‖ ≤ M_b := fun v hv => (hShiftFacts v hv).2
  have hjetBound := hjet f ρ M_b hρ hAnalytic hBound
  have hvalue : fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p y =
      mixedOutputJet C
        (fun v => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p y v)
        word 0 := rfl
  rw [hvalue]
  exact hjetBound

end Hilbert16.MixedLayers


noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

open scoped Topology

/-- The inverse-ratio slot is first extracted at the retirement node. -/
private theorem fast_inverse_slot_firstIndex {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν) :
    flagFirstIndex
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
          (fastPoleRatio g (fastExtension D)).inverseSlot) =
      g.retirementNode.val := by
  have hex : ∃ l : ℕ, ∃ hl : l < m, (F.coefficient g.ratioNode) ⟨l, hl⟩ ≠ 0 :=
    ⟨g.retirementNode.val, g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩
  have hfind : Nat.find hex = g.retirementNode.val := by
    rw [Nat.find_eq_iff hex]
    refine ⟨⟨g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩, ?_⟩
    intro l hl h
    obtain ⟨hlm, hne⟩ := h
    have hlt : (⟨l, hlm⟩ : Fin m) < g.retirementNode := by
      rw [Fin.lt_def]
      exact hl
    exact hne (g.retirement_before ⟨l, hlm⟩ hlt)
  have hfirst : flagFirstIndex (F.coefficient g.ratioNode) = Nat.find hex := by
    unfold flagFirstIndex
    rw [dif_pos hex]
  let inverse : FastSlotIndex g := ⟨FastSlot.inverse, by trivial⟩
  have hinverseSlot :
      (fastPoleRatio g (fastExtension D)).inverseSlot = fastSlotEquiv g inverse := rfl
  have hslot :
      ((fastSlotEquiv g).symm (fastPoleRatio g (fastExtension D)).inverseSlot).val =
        FastSlot.inverse := by
    rw [hinverseSlot, Equiv.symm_apply_apply]
  have hinverse :
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
        (fastPoleRatio g (fastExtension D)).inverseSlot = F.coefficient g.ratioNode := by
    change fastSlotExponent g (fastOmega S : ℝ) ν
      ((fastSlotEquiv g).symm (fastPoleRatio g (fastExtension D)).inverseSlot).val = _
    rw [hslot]
    rfl
  rw [hinverse, hfirst]
  exact hfind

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

/-- On twice the slot polydisc the reciprocal of the retained ratio is controlled by the inverse slot. -/
private theorem fastPoleRatio_inv_le_of_slots {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hslots : ∀ t, ‖y.1 t‖ ≤ 2 * κ.slot)
    (hunit : g.ratioUnit (fastExtension D) y.2 ≠ 0)
    (hinv : y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0) :
    ‖((fastPoleRatio g (fastExtension D)).value y)⁻¹‖ ≤
      ‖y.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ * (5 / 3) /
        ‖g.ratioUnit (fastExtension D) y.2‖ := by
  let Q := fastPoleRatio g (fastExtension D)
  let num : ℂ := ∑ t, Q.numerator t y.2 * y.1 t
  let den : ℂ := ∑ t, Q.denominator t y.2 * y.1 t
  have hcorr := fastPoleRatio_corrections_small g Φ κ (fastExtension D) y.1 hslots y.2
  have hnum_le : ‖num‖ ≤ 1 / 4 := by simpa [num, Q] using hcorr.1
  have hden_le : ‖den‖ ≤ 1 / 4 := by simpa [den, Q] using hcorr.2
  have hnum_ge : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) + num‖ := by
    have hsub := norm_sub_norm_le (1 : ℂ) (-num)
    have hsum : (1 : ℝ) - ‖num‖ ≤ ‖(1 : ℂ) + num‖ := by simpa [sub_neg_eq_add] using hsub
    linarith
  have hden_ge : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) + den‖ := by
    have hsub := norm_sub_norm_le (1 : ℂ) (-den)
    have hsum : (1 : ℝ) - ‖den‖ ≤ ‖(1 : ℂ) + den‖ := by simpa [sub_neg_eq_add] using hsub
    linarith
  have hnum_ne : (1 : ℂ) + num ≠ 0 := by
    intro h0
    have : ‖(1 : ℂ) + num‖ = 0 := by simp [h0]
    linarith
  have hden_ne : (1 : ℂ) + den ≠ 0 := by
    intro h0
    have : ‖(1 : ℂ) + den‖ = 0 := by simp [h0]
    linarith
  have hunitQ : Q.unit y.2 ≠ 0 := by simpa [Q, fastPoleRatio] using hunit
  have hval : Q.value y =
      Q.unit y.2 * (1 + num) / (y.1 Q.inverseSlot * (1 + den)) := by
    simp [Q, RationalPoleRatio.value, num, den]
  rw [hval, inv_div, norm_div, norm_mul, norm_mul]
  have hden_up : ‖(1 : ℂ) + den‖ ≤ 5 / 4 := by
    calc ‖(1 : ℂ) + den‖ ≤ ‖(1 : ℂ)‖ + ‖den‖ := norm_add_le _ _
      _ = 1 + ‖den‖ := by rw [norm_one]
      _ ≤ 1 + 1 / 4 := by linarith
      _ = 5 / 4 := by norm_num
  have hnum_pos : 0 < ‖(1 : ℂ) + num‖ := by linarith
  have hden_pos : 0 < ‖(1 : ℂ) + den‖ := by linarith
  have hunit_pos : 0 < ‖Q.unit y.2‖ := norm_pos_iff.mpr hunitQ
  have hinv_nn : 0 ≤ ‖y.1 Q.inverseSlot‖ := norm_nonneg _
  have hstep1 : ‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + den‖ / (‖Q.unit y.2‖ * ‖(1 : ℂ) + num‖) ≤
      ‖y.1 Q.inverseSlot‖ * (5 / 4) / (‖Q.unit y.2‖ * ‖(1 : ℂ) + num‖) := by
    apply div_le_div_of_nonneg_right _ (mul_pos hunit_pos hnum_pos).le
    exact mul_le_mul_of_nonneg_left hden_up hinv_nn
  have hden_le' : ‖Q.unit y.2‖ * (3 / 4) ≤ ‖Q.unit y.2‖ * ‖(1 : ℂ) + num‖ :=
    mul_le_mul_of_nonneg_left hnum_ge hunit_pos.le
  have hden_pos' : 0 < ‖Q.unit y.2‖ * (3 / 4) := mul_pos hunit_pos (by norm_num)
  have hstep2 : ‖y.1 Q.inverseSlot‖ * (5 / 4) / (‖Q.unit y.2‖ * ‖(1 : ℂ) + num‖) ≤
      ‖y.1 Q.inverseSlot‖ * (5 / 4) / (‖Q.unit y.2‖ * (3 / 4)) := by
    apply div_le_div_of_nonneg_left _ hden_pos' hden_le'
    exact mul_nonneg hinv_nn (by norm_num)
  have heq : ‖y.1 Q.inverseSlot‖ * (5 / 4) / (‖Q.unit y.2‖ * (3 / 4)) =
      ‖y.1 Q.inverseSlot‖ * (5 / 3) / ‖Q.unit y.2‖ := by
    field_simp
  have hgoal : ‖y.1 Q.inverseSlot‖ * ‖(1 : ℂ) + den‖ / (‖Q.unit y.2‖ * ‖(1 : ℂ) + num‖) ≤
      ‖y.1 Q.inverseSlot‖ * (5 / 3) / ‖Q.unit y.2‖ := by
    exact hstep1.trans (hstep2.trans_eq heq)
  simpa [Q, fastPoleRatio] using hgoal

/-- In a modulus bin the inverse-slot argument is at most `2^(2-p)`. -/
private theorem fast_inverse_argument_bin_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ)
    (x : ComplexSpace (n + k))
    (hbin : binModulus (fastExtension D) g.ratioNode x ∈ binRange p) :
    ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot x‖ ≤ (2 : ℝ) ^ (2 - p) := by
  let B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  have hZ := fastPoleInverse_mul_scale g ν hν x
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

/-- With the inverse slot frozen at a bin value, the truncated series stays inside the `5/12` ratio. -/
private theorem fast_frozen_inverse_gevrey {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (p : ℤ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hslots : ∀ t, ‖y.1 t‖ ≤ 2 * κ.slot)
    (hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖)
    (hinv_le : ‖y.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ ≤ (2 : ℝ) ^ (2 - p))
    (hinv_ne : y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0) :
    (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate *
      ‖((fastPoleRatio g (fastExtension D)).value y)⁻¹‖ ≤ 5 / 12 := by
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  set u : ℝ := ‖g.ratioUnit (fastExtension D) y.2‖
  set h : ℝ := ‖y.1 i0‖
  have hu_pos : 0 < u := by
    have hcut : 0 < 2048 * κ.cutoff := mul_pos (by norm_num) κ.cutoff_pos
    exact hcut.trans hfloor
  have hunit_ne : g.ratioUnit (fastExtension D) y.2 ≠ 0 := by
    intro h0
    have : u = 0 := by simp [u, h0]
    exact hu_pos.ne' this
  have hrec := fastPoleRatio_inv_le_of_slots g Φ κ y hslots hunit_ne hinv_ne
  have hrec' : ‖((fastPoleRatio g (fastExtension D)).value y)⁻¹‖ ≤ h * (5 / 3) / u := by
    simpa [i0, h, u] using hrec
  have hQ : (fastGevreyDegree κ.gevrey p : ℝ) ≤ κ.gevrey * (2 : ℝ) ^ p := by
    have hnn : 0 ≤ κ.gevrey * (2 : ℝ) ^ p :=
      mul_nonneg κ.gevrey_pos.le (zpow_nonneg (by norm_num) p)
    simpa [fastGevreyDegree] using Nat.floor_le hnn
  set Q : ℝ := (fastGevreyDegree κ.gevrey p : ℝ)
  set rate : ℝ := κ.gevreyRate
  have hQnn : 0 ≤ Q := Nat.cast_nonneg _
  have hrate : 0 ≤ rate := κ.gevreyRate_pos.le
  have hh : 0 ≤ h := norm_nonneg _
  have hden_nn : 0 ≤ h * (5 / 3) / u :=
    div_nonneg (mul_nonneg hh (by norm_num)) hu_pos.le
  have hstep : Q * rate * ‖((fastPoleRatio g (fastExtension D)).value y)⁻¹‖ ≤
      Q * rate * (h * (5 / 3) / u) :=
    mul_le_mul_of_nonneg_left hrec' (mul_nonneg hQnn hrate)
  have hQr : Q * rate ≤ κ.gevrey * (2 : ℝ) ^ p * rate :=
    mul_le_mul_of_nonneg_right hQ hrate
  have hstepQ : Q * rate * (h * (5 / 3) / u) ≤
      (κ.gevrey * (2 : ℝ) ^ p * rate) * (h * (5 / 3) / u) :=
    mul_le_mul_of_nonneg_right hQr hden_nn
  have hfrac : h * (5 / 3) / u ≤ (2 : ℝ) ^ (2 - p) * (5 / 3) / u := by
    apply div_le_div_of_nonneg_right _ hu_pos.le
    exact mul_le_mul_of_nonneg_right hinv_le (by norm_num)
  have hbase_nn : 0 ≤ κ.gevrey * (2 : ℝ) ^ p * rate :=
    mul_nonneg (mul_nonneg κ.gevrey_pos.le (by positivity)) hrate
  have hstepH : (κ.gevrey * (2 : ℝ) ^ p * rate) * (h * (5 / 3) / u) ≤
      (κ.gevrey * (2 : ℝ) ^ p * rate) * ((2 : ℝ) ^ (2 - p) * (5 / 3) / u) :=
    mul_le_mul_of_nonneg_left hfrac hbase_nn
  have hpow : (2 : ℝ) ^ p * (2 : ℝ) ^ (2 - p) = 4 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have heq4 : κ.gevrey * (2 : ℝ) ^ p * rate * ((2 : ℝ) ^ (2 - p) * (5 / 3) / u) =
      κ.gevrey * rate * 4 * (5 / 3) / u := by
    calc κ.gevrey * (2 : ℝ) ^ p * rate * ((2 : ℝ) ^ (2 - p) * (5 / 3) / u)
        = κ.gevrey * rate * ((2 : ℝ) ^ p * (2 : ℝ) ^ (2 - p)) * (5 / 3) / u := by
          field_simp
      _ = κ.gevrey * rate * 4 * (5 / 3) / u := by rw [hpow]
  have hgs : κ.gevrey * rate * 4 * (5 / 3) / u ≤ 64 * κ.cutoff * 4 * (5 / 3) / u := by
    have hnum : κ.gevrey * rate * 4 * (5 / 3) ≤ 64 * κ.cutoff * 4 * (5 / 3) := by
      calc κ.gevrey * rate * 4 * (5 / 3)
          = (κ.gevrey * rate) * (4 * (5 / 3)) := by ring
        _ ≤ (64 * κ.cutoff) * (4 * (5 / 3)) :=
            mul_le_mul_of_nonneg_right κ.gevrey_small (by norm_num)
        _ = 64 * κ.cutoff * 4 * (5 / 3) := by ring
    exact div_le_div_of_nonneg_right hnum hu_pos.le
  have hnum_pos : 0 < 64 * κ.cutoff * 4 * (5 / 3) :=
    mul_pos (mul_pos (mul_pos (by norm_num) κ.cutoff_pos) (by norm_num)) (by norm_num)
  have hden_pos : 0 < 2048 * κ.cutoff := mul_pos (by norm_num) κ.cutoff_pos
  have hstrict : 64 * κ.cutoff * 4 * (5 / 3) / u <
      64 * κ.cutoff * 4 * (5 / 3) / (2048 * κ.cutoff) :=
    div_lt_div_of_pos_left hnum_pos hden_pos hfloor
  have heq24 : 64 * κ.cutoff * 4 * (5 / 3) / (2048 * κ.cutoff) = 5 / 24 := by
    have hc : κ.cutoff ≠ 0 := κ.cutoff_pos.ne'
    field_simp [hc]
    norm_num
  have hchain : Q * rate * ‖((fastPoleRatio g (fastExtension D)).value y)⁻¹‖ < 5 / 24 := by
    calc Q * rate * ‖((fastPoleRatio g (fastExtension D)).value y)⁻¹‖
        ≤ Q * rate * (h * (5 / 3) / u) := hstep
      _ ≤ (κ.gevrey * (2 : ℝ) ^ p * rate) * (h * (5 / 3) / u) := hstepQ
      _ ≤ (κ.gevrey * (2 : ℝ) ^ p * rate) * ((2 : ℝ) ^ (2 - p) * (5 / 3) / u) := hstepH
      _ = κ.gevrey * rate * 4 * (5 / 3) / u := heq4
      _ ≤ 64 * κ.cutoff * 4 * (5 / 3) / u := hgs
      _ < 64 * κ.cutoff * 4 * (5 / 3) / (2048 * κ.cutoff) := hstrict
      _ = 5 / 24 := heq24
  exact hchain.le.trans (by norm_num : (5 / 24 : ℝ) ≤ 5 / 12)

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

/-- `i ! ≤ i · (i - 1) ^ (i - 1)` for a positive integer. -/
private theorem nat_factorial_le_mul_pred_pow (i : ℕ) (hi : 1 ≤ i) :
    i.factorial ≤ i * (i - 1) ^ (i - 1) := by
  cases i with
  | zero => omega
  | succ k =>
    have hk : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
    simpa [Nat.factorial_succ, Nat.succ_eq_add_one, Nat.add_sub_cancel] using
      Nat.mul_le_mul_left (k + 1) hk

/-- The weighted geometric sum `∑ (i + 1) / 2 ^ i` is `4` minus a positive remainder. -/
private theorem sum_id_half_eq (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) * (1 / 2) ^ i =
      4 - ((2 * n + 4 : ℕ) : ℝ) * (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

/-- One Gevrey monomial is at most linear in the ratio, once the ratio times the cutoff is at most `1 / 2`. -/
private theorem gevrey_pow_factorial_le {η : ℝ} {Q i : ℕ} (hη : 0 ≤ η)
    (hhalf : η * (Q : ℝ) ≤ 1 / 2) (hi : 1 ≤ i) (hiQ : i < Q) :
    η ^ i * (i.factorial : ℝ) ≤ η * (i : ℝ) * (1 / 2) ^ (i - 1) := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.zero_lt_of_lt hiQ
  have hηle : η ≤ (1 / 2) / (Q : ℝ) := (le_div_iff₀ hQ).mpr hhalf
  have hηle' : η ≤ 1 / (2 * (Q : ℝ)) := by
    have hdiv : (1 / 2) / (Q : ℝ) = 1 / (2 * (Q : ℝ)) := by field_simp
    linarith
  have hpred_le : ((i - 1 : ℕ) : ℝ) / (2 * (Q : ℝ)) ≤ 1 / 2 := by
    have hiQ' : i - 1 ≤ Q := by omega
    have hnum : ((i - 1 : ℕ) : ℝ) ≤ Q := by exact_mod_cast hiQ'
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * (Q : ℝ))
    have hQeq : (Q : ℝ) / (2 * (Q : ℝ)) = 1 / 2 := by field_simp
    linarith
  have hfac : (i.factorial : ℝ) ≤ (i : ℝ) * ((i - 1 : ℕ) : ℝ) ^ (i - 1) := by
    exact_mod_cast nat_factorial_le_mul_pred_pow i hi
  have hpowη : η ^ (i - 1) ≤ (1 / (2 * (Q : ℝ))) ^ (i - 1) :=
    pow_le_pow_left₀ hη hηle' _
  have hone : η ^ i = η * η ^ (i - 1) := by
    cases i with
    | zero => omega
    | succ k =>
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ, mul_comm]
  have hjoin : (1 / (2 * (Q : ℝ))) ^ (i - 1) * ((i - 1 : ℕ) : ℝ) ^ (i - 1) =
      (((i - 1 : ℕ) : ℝ) / (2 * (Q : ℝ))) ^ (i - 1) := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hhalfPow : (((i - 1 : ℕ) : ℝ) / (2 * (Q : ℝ))) ^ (i - 1) ≤ (1 / 2) ^ (i - 1) :=
    pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by positivity)) hpred_le _
  have hmove : (1 / (2 * (Q : ℝ))) ^ (i - 1) *
        ((i : ℝ) * ((i - 1 : ℕ) : ℝ) ^ (i - 1)) =
      (i : ℝ) * ((((i - 1 : ℕ) : ℝ) / (2 * (Q : ℝ))) ^ (i - 1)) := by
    calc
      (1 / (2 * (Q : ℝ))) ^ (i - 1) * ((i : ℝ) * ((i - 1 : ℕ) : ℝ) ^ (i - 1))
          = (i : ℝ) * ((1 / (2 * (Q : ℝ))) ^ (i - 1) * ((i - 1 : ℕ) : ℝ) ^ (i - 1)) := by
            ring
      _ = (i : ℝ) * ((((i - 1 : ℕ) : ℝ) / (2 * (Q : ℝ))) ^ (i - 1)) := by
            rw [hjoin]
  calc
    η ^ i * (i.factorial : ℝ) = η * (η ^ (i - 1) * (i.factorial : ℝ)) := by
      rw [hone, mul_assoc]
    _ ≤ η * ((1 / (2 * (Q : ℝ))) ^ (i - 1) * (i.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpowη (Nat.cast_nonneg _)) hη
    _ ≤ η * ((1 / (2 * (Q : ℝ))) ^ (i - 1) *
          ((i : ℝ) * ((i - 1 : ℕ) : ℝ) ^ (i - 1))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hfac (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (Q : ℝ))) _))
        hη
    _ = η * ((i : ℝ) * ((((i - 1 : ℕ) : ℝ) / (2 * (Q : ℝ))) ^ (i - 1))) := by
      rw [hmove]
    _ = η * (i : ℝ) * ((((i - 1 : ℕ) : ℝ) / (2 * (Q : ℝ))) ^ (i - 1)) := by ring
    _ ≤ η * (i : ℝ) * (1 / 2) ^ (i - 1) :=
      mul_le_mul_of_nonneg_left hhalfPow (mul_nonneg hη (Nat.cast_nonneg _))

/-- The truncated Gevrey series is at most `1` plus four times the ratio. -/
private theorem gevrey_series_factorial_sum_le {η : ℝ} {Q : ℕ} (hη : 0 ≤ η)
    (hhalf : η * (Q : ℝ) ≤ 1 / 2) :
    ∑ i ∈ Finset.range Q, η ^ i * (i.factorial : ℝ) ≤ 1 + 4 * η := by
  by_cases hQ : Q = 0
  · simp [hQ]
    linarith
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hQ
    rw [Finset.sum_range_succ']
    have h0 : η ^ 0 * ((0 : ℕ).factorial : ℝ) = 1 := by simp
    rw [h0]
    have hterm : ∀ i ∈ Finset.range n,
        η ^ (i + 1) * ((i + 1).factorial : ℝ) ≤
          η * ((i + 1 : ℕ) : ℝ) * (1 / 2) ^ i := by
      intro i hi
      have hiQ : i + 1 < n + 1 := Nat.add_lt_add_right (Finset.mem_range.mp hi) 1
      simpa [Nat.add_sub_cancel] using
        gevrey_pow_factorial_le hη hhalf (Nat.succ_le_succ (Nat.zero_le i)) hiQ
    have hsum : ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) * (1 / 2) ^ i ≤ 4 := by
      rw [sum_id_half_eq]
      have hpos : 0 ≤ ((2 * n + 4 : ℕ) : ℝ) * (1 / 2) ^ n := by positivity
      linarith
    have htail : ∑ i ∈ Finset.range n, η ^ (i + 1) * ((i + 1).factorial : ℝ) ≤ 4 * η := by
      calc
        ∑ i ∈ Finset.range n, η ^ (i + 1) * ((i + 1).factorial : ℝ)
            ≤ ∑ i ∈ Finset.range n, η * ((i + 1 : ℕ) : ℝ) * (1 / 2) ^ i :=
              Finset.sum_le_sum hterm
        _ = η * ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) * (1 / 2) ^ i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
        _ ≤ η * 4 := mul_le_mul_of_nonneg_left hsum hη
        _ = 4 * η := by ring
    linarith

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

/-- A charge term kept only through a fixed inverse-ratio degree is bounded on the slot room.
The degree is fixed before the bin, so the factorial growth is a constant and the reciprocal of the
retained ratio is controlled by the slot radius and the unit floor. -/
private theorem fastFullChargeTerm_bounded_degree {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (Ndeg : ℕ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (Q : ℕ)
      (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
      (pt : MixedCoefficientPoint S),
      Q ≤ Ndeg + 1 →
      ‖fastAmplitudes pt‖ ≤ 2 * κ.amplitude →
      ‖pt.2.2.1‖ < 2 * κ.state →
      ‖pt.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 2 * κ.slot) →
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ →
      (hν : ∃ j : ℕ, (j : ℝ) = ν) →
      ‖fastFullChargeTerm S Q hν.choose (fastSlotAt g y.1 .shift trivial) (fastLDValue g y.1)
          (fastSlotAt g y.1 .charge trivial)
          (((fastPoleRatio g (fastExtension D)).value y)⁻¹) pt‖ ≤ M₀ := by
  classical
  by_cases hν0 : ∃ j : ℕ, (j : ℝ) = ν
  · set Rr : ℝ := (Fintype.card (FastSlotIndex g) : ℝ) + 1 with hRr
    have hRr1 : 1 ≤ Rr := by
      have := (Nat.cast_nonneg (α := ℝ) (Fintype.card (FastSlotIndex g))); linarith
    obtain ⟨maj, hmaj0, hsum, hbd⟩ := κ.endpoint_gevrey hν0.choose Rr hRr1
    set G : (MixedFastIndex S × MixedFastIndex S) × ℕ → ℝ := fun z =>
      maj z.1 z.2 * (2 * κ.amplitude) ^ (additiveFastDegree z.1.1 + additiveFastDegree z.1.2) *
        Rr ^ z.2 with hGdef
    have hamp := κ.amplitude_pos
    have hG0 : ∀ z, 0 ≤ G z := fun z => by
      have := hmaj0 z.1 z.2
      simp only [hGdef]; positivity
    set Sm : ℝ := ∑' z, G z with hSm
    have hSm0 : 0 ≤ Sm := tsum_nonneg hG0
    set H : ℝ := (2 * κ.slot) * (5 / 3) / (2048 * κ.cutoff) with hHdef
    have hHpos : 0 < H := by
      rw [hHdef]
      exact div_pos (mul_pos (mul_pos (by norm_num) κ.slot_pos) (by norm_num))
        (mul_pos (by norm_num) κ.cutoff_pos)
    set Rpow : ℝ := max (H * κ.gevreyRate) 1 with hRdef
    have hR1 : 1 ≤ Rpow := le_max_right _ _
    have hR0 : 0 ≤ Rpow := zero_le_one.trans hR1
    have hHrate : H * κ.gevreyRate ≤ Rpow := le_max_left _ _
    refine ⟨(Ndeg + 1 : ℝ) * Rpow ^ Ndeg * (Ndeg.factorial : ℝ) * Sm, by positivity, ?_⟩
    intro Q y pt hQle ha hs hpar hslot hfloor hν
    have hsl := κ.slot_le
    have hsl0 := κ.slot_pos
    have hsmall : ∀ s : FastSlotIndex g, s.1 ≠ .inverse → ‖y.1 (fastSlotEquiv g s)‖ ≤ 1 / 8 := by
      intro s _
      have := hslot (fastSlotEquiv g s)
      linarith
    have hq : ‖fastSlotAt g y.1 .charge trivial‖ ≤ 1 := by
      have := hsmall ⟨.charge, trivial⟩ (by simp)
      simp only [fastSlotAt]; linarith
    have hDv : ‖fastSlotAt g y.1 .shift trivial‖ ≤ 1 := by
      have := hsmall ⟨.shift, trivial⟩ (by simp)
      simp only [fastSlotAt]; linarith
    have hLD : ‖fastLDValue g y.1‖ ≤ Rr := by
      unfold fastLDValue
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ s : FastSlotIndex g, ‖(match s.1 with
          | .shiftNode _ => 1
          | .shiftOrdinary => 1
          | _ => 0 : ℂ) * y.1 (fastSlotEquiv g s)‖ ≤ 1 := by
        intro s
        rcases s with ⟨s1, hs1⟩
        cases s1 with
        | shiftNode l =>
          have := hsmall ⟨.shiftNode l, hs1⟩ (by simp)
          simp only [one_mul]; linarith
        | shiftOrdinary =>
          have := hsmall ⟨.shiftOrdinary, hs1⟩ (by simp)
          simp only [one_mul]; linarith
        | _ => simp
      calc ∑ s : FastSlotIndex g, _ ≤ ∑ _s : FastSlotIndex g, (1 : ℝ) :=
          Finset.sum_le_sum fun s _ => hterm s
        _ = (Fintype.card (FastSlotIndex g) : ℝ) := by simp
        _ ≤ Rr := by linarith
    have hsameChoose : hν.choose = hν0.choose := by
      exact Nat.cast_injective (hν.choose_spec.trans hν0.choose_spec.symm)
    have hroom : ∀ (ell q : ℕ) (μ : MixedFastIndex S × MixedFastIndex S),
        ‖fastEndpointInfinityCoefficient S hν.choose ell q μ (pt.2.2.1, pt.2.2.2)‖ ≤
          κ.gevreyRate ^ q * (q.factorial : ℝ) * maj μ ell := by
      intro ell q μ
      simpa [hsameChoose] using hbd ell q μ _ _ hs hpar
    have hmono : ∀ μ : MixedFastIndex S × MixedFastIndex S,
        ‖fastMonomial (fastAmplitudes pt) (fun t => μ.1 t + μ.2 t)‖ ≤
          (2 * κ.amplitude) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) := by
      intro μ
      have h1 := norm_fastMonomial_le_of_le (fastAmplitudes pt)
        (fun t => μ.1 t + μ.2 t) (A := 2 * κ.amplitude) (fun i => (norm_le_pi_norm _ i).trans ha)
      have h2 : additiveFastDegree (fun t => μ.1 t + μ.2 t) =
          additiveFastDegree μ.1 + additiveFastDegree μ.2 := by
        simp [additiveFastDegree, Finset.sum_add_distrib]
      rwa [h2] at h1
    set Dv := fastSlotAt g y.1 .shift trivial with hDvdef
    set LDv := fastLDValue g y.1 with hLDdef
    have hinner : ∀ i : ℕ, ‖∑' (μ : MixedFastIndex S × MixedFastIndex S) (ell : ℕ),
        iteratedDeriv i (fastInfinityExtension
            (fastEndpointFactor S hν.choose ell μ.1 μ.2 pt.2.2.2 pt.2.2.1)) 0 / (i.factorial : ℂ) *
          fastMonomial (fastAmplitudes pt) (fun t => μ.1 t + μ.2 t) *
          Dv ^ (fastPairSteps S μ - ell) * LDv ^ ell‖ ≤
        κ.gevreyRate ^ i * (i.factorial : ℝ) * Sm := by
      intro i
      have hK0 : 0 ≤ κ.gevreyRate ^ i * (i.factorial : ℝ) := by
        have := κ.gevreyRate_pos; positivity
      rw [hSm, ← tsum_mul_left]
      refine norm_tsum_tsum_le_of_bound (hsum.mul_left _) (fun μ ell => ?_)
      have hc := hroom ell i μ
      have hc' : ‖iteratedDeriv i (fastInfinityExtension
            (fastEndpointFactor S hν.choose ell μ.1 μ.2 pt.2.2.2 pt.2.2.1)) 0 / (i.factorial : ℂ)‖ ≤
          κ.gevreyRate ^ i * (i.factorial : ℝ) * maj μ ell := hc
      have hD1 : ‖Dv ^ (fastPairSteps S μ - ell)‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hDv
      have hL1 : ‖LDv ^ ell‖ ≤ Rr ^ ell := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hLD ell
      rw [norm_mul, norm_mul, norm_mul]
      have hm0 := hmaj0 μ ell
      calc _ ≤ (κ.gevreyRate ^ i * (i.factorial : ℝ) * maj μ ell) *
            (2 * κ.amplitude) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) * 1 * Rr ^ ell := by
            gcongr
            · exact hmono μ
        _ = κ.gevreyRate ^ i * (i.factorial : ℝ) * G (μ, ell) := by simp only [hGdef]; ring
    set hh := ((fastPoleRatio g (fastExtension D)).value y)⁻¹ with hhh
    set i0 := (fastPoleRatio g (fastExtension D)).inverseSlot with hi0
    have hh_le : ‖hh‖ ≤ H := by
      by_cases hzero : y.1 i0 = 0
      · have hval0 : (fastPoleRatio g (fastExtension D)).value y = 0 := by
          rw [RationalPoleRatio.value, hzero, zero_mul, div_zero]
        have hh0 : hh = 0 := by rw [hhh, hval0, inv_zero]
        rw [hh0, norm_zero]
        exact hHpos.le
      · set u : ℝ := ‖g.ratioUnit (fastExtension D) y.2‖
        have hu_pos : 0 < u := by
          have hcut : 0 < 2048 * κ.cutoff := mul_pos (by norm_num) κ.cutoff_pos
          exact hcut.trans hfloor
        have hunit_ne : g.ratioUnit (fastExtension D) y.2 ≠ 0 := by
          intro h0
          have : u = 0 := by simp [u, h0]
          exact hu_pos.ne' this
        have hrec := fastPoleRatio_inv_le_of_slots g Φ κ y hslot hunit_ne hzero
        have hrec' : ‖hh‖ ≤ ‖y.1 i0‖ * (5 / 3) / u := by
          simpa [hhh, i0, u] using hrec
        have hinv_le : ‖y.1 i0‖ ≤ 2 * κ.slot := hslot i0
        have hnum0 : 0 ≤ (2 * κ.slot) * (5 / 3) := by positivity
        calc ‖hh‖
            ≤ ‖y.1 i0‖ * (5 / 3) / u := hrec'
          _ ≤ (2 * κ.slot) * (5 / 3) / u := by
              apply div_le_div_of_nonneg_right _ hu_pos.le
              exact mul_le_mul_of_nonneg_right hinv_le (by norm_num)
          _ ≤ (2 * κ.slot) * (5 / 3) / (2048 * κ.cutoff) :=
              div_le_div_of_nonneg_left hnum0 (mul_pos (by norm_num) κ.cutoff_pos) hfloor.le
          _ = H := by rw [hHdef]
    have hrate0 : 0 ≤ κ.gevreyRate := κ.gevreyRate_pos.le
    have hH0 : 0 ≤ H := hHpos.le
    have hpref : ‖(if hν.choose = 0 then (1 : ℂ) else fastSlotAt g y.1 .charge trivial)‖ ≤ 1 := by
      split_ifs
      · simp
      · exact hq
    have hterm : ∀ i ∈ Finset.range Q,
        ‖hh‖ ^ i * (κ.gevreyRate ^ i * (i.factorial : ℝ) * Sm) ≤
          Rpow ^ Ndeg * (Ndeg.factorial : ℝ) * Sm := by
      intro i hi
      have hiQ : i < Q := Finset.mem_range.mp hi
      have hiN : i ≤ Ndeg := Nat.lt_succ_iff.mp (hiQ.trans_le hQle)
      have hfac : (i.factorial : ℝ) ≤ (Ndeg.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hiN
      have hpowH : (H * κ.gevreyRate) ^ i ≤ Rpow ^ i :=
        pow_le_pow_left₀ (mul_nonneg hH0 hrate0) hHrate i
      have hpowR : Rpow ^ i ≤ Rpow ^ Ndeg := pow_le_pow_right₀ hR1 hiN
      have hnn_fac : 0 ≤ (i.factorial : ℝ) * Sm := by positivity
      have hnn_right : 0 ≤ κ.gevreyRate ^ i * (i.factorial : ℝ) * Sm := by positivity
      calc ‖hh‖ ^ i * (κ.gevreyRate ^ i * (i.factorial : ℝ) * Sm)
          ≤ H ^ i * (κ.gevreyRate ^ i * (i.factorial : ℝ) * Sm) := by
            refine mul_le_mul_of_nonneg_right ?_ hnn_right
            exact pow_le_pow_left₀ (norm_nonneg _) hh_le i
        _ = (H * κ.gevreyRate) ^ i * ((i.factorial : ℝ) * Sm) := by ring
        _ ≤ Rpow ^ i * ((Ndeg.factorial : ℝ) * Sm) := by
            apply mul_le_mul hpowH ?_ hnn_fac (pow_nonneg hR0 i)
            exact mul_le_mul_of_nonneg_right hfac hSm0
        _ ≤ Rpow ^ Ndeg * ((Ndeg.factorial : ℝ) * Sm) := by
            apply mul_le_mul_of_nonneg_right hpowR
            positivity
        _ = Rpow ^ Ndeg * (Ndeg.factorial : ℝ) * Sm := by ring
    unfold fastFullChargeTerm
    rw [norm_mul]
    calc _ ≤ 1 * ∑ i ∈ Finset.range Q,
          Rpow ^ Ndeg * (Ndeg.factorial : ℝ) * Sm := by
          refine mul_le_mul hpref ?_ (norm_nonneg _) zero_le_one
          refine (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow]
          exact (mul_le_mul_of_nonneg_left (hinner i) (pow_nonneg (norm_nonneg _) i)).trans (hterm i hi)
      _ = ((Finset.range Q).card : ℝ) * (Rpow ^ Ndeg * (Ndeg.factorial : ℝ) * Sm) := by
          rw [one_mul, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Ndeg + 1 : ℝ) * (Rpow ^ Ndeg * (Ndeg.factorial : ℝ) * Sm) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          simpa [Finset.card_range] using (Nat.cast_le (α := ℝ)).mpr hQle
      _ = (Ndeg + 1 : ℝ) * Rpow ^ Ndeg * (Ndeg.factorial : ℝ) * Sm := by ring
  · refine ⟨0, le_rfl, fun Q y pt _ _ _ _ _ _ hν => ?_⟩
    exact (hν0 hν).elim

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

/-- A constant factor passes through a jet in the clock and coefficient directions. -/
private theorem mixedOutputJet_const_mul (word : List (Fin a))
    (f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ) (c : ℂ) :
    ∀ z, mixedOutputJet C (fun z => c * f z) word z = c * mixedOutputJet C f word z := by
  induction word with
  | nil => intro z; rfl
  | cons j word ih =>
      intro z
      simp only [mixedOutputJet]
      rw [show mixedOutputJet C (fun z => c * f z) word =
          fun z => c * mixedOutputJet C f word z from funext ih]
      have hfun : (fun z => c * mixedOutputJet C f word z) =
          c • mixedOutputJet C f word := by
        funext z
        simp [smul_eq_mul]
      rw [hfun, fderiv_const_smul_field]
      simp [smul_eq_mul]

/-- The reciprocal of the retained ratio is the inverse slot times the correction quotient. -/
private theorem fastPoleRatio_inv_eq_slot_mul {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    ((fastPoleRatio g (fastExtension D)).value y)⁻¹ =
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot *
        ((1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t) /
          (g.ratioUnit (fastExtension D) y.2 *
            (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t))) := by
  let Q := fastPoleRatio g (fastExtension D)
  have hval : Q.value y =
      Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
        (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t)) := by
    simp [Q, RationalPoleRatio.value, fastPoleRatio]
  rw [hval, inv_div]
  have hunit : Q.unit y.2 = g.ratioUnit (fastExtension D) y.2 := by simp [Q, fastPoleRatio]
  rw [hunit]
  rw [mul_div_assoc]

/-- The shift does not move the inverse slot. -/
private theorem fastSlotShift_inverse {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotShift g ω ν v z ((fastPoleRatio g (fastExtension D)).inverseSlot) =
      z ((fastPoleRatio g (fastExtension D)).inverseSlot) := by
  let inverse : FastSlotIndex g := ⟨FastSlot.inverse, by trivial⟩
  have hslot : (fastPoleRatio g (fastExtension D)).inverseSlot = fastSlotEquiv g inverse := rfl
  rw [hslot]
  unfold fastSlotShift
  rw [Equiv.symm_apply_apply]

/-- One summand of the full-chart charge term, before the inverse-ratio power. -/
private def fastChargeInner (S : MixedSpec) (m i : ℕ) (Dv LDv : ℂ) (pt : MixedCoefficientPoint S) : ℂ :=
  ∑' (μ : MixedFastIndex S × MixedFastIndex S) (ell : ℕ),
    iteratedDeriv i (fastInfinityExtension
        (fastEndpointFactor S m ell μ.1 μ.2 pt.2.2.2 pt.2.2.1)) 0 / (i.factorial : ℂ) *
      fastMonomial (fastAmplitudes pt) (fun t => μ.1 t + μ.2 t) *
      Dv ^ (fastPairSteps S μ - ell) * LDv ^ ell

/-- The charge term is the prefactor times the power series in the inverse ratio. -/
private theorem fastFullChargeTerm_eq_sum (Q m : ℕ) (Dv LDv q h : ℂ) (pt : MixedCoefficientPoint S) :
    fastFullChargeTerm S Q m Dv LDv q h pt =
      (if m = 0 then 1 else q) * ∑ i ∈ Finset.range Q, h ^ i * fastChargeInner S m i Dv LDv pt := by
  simp [fastFullChargeTerm, fastChargeInner]

/-- Splitting the charge series at a fixed degree. -/
private theorem fastFullChargeTerm_split (Q K : ℕ) (hK : K ≤ Q) (m : ℕ) (Dv LDv q h : ℂ)
    (pt : MixedCoefficientPoint S) :
    fastFullChargeTerm S Q m Dv LDv q h pt =
      fastFullChargeTerm S K m Dv LDv q h pt +
        (if m = 0 then 1 else q) *
          ∑ i ∈ Finset.Ico K Q, h ^ i * fastChargeInner S m i Dv LDv pt := by
  rw [fastFullChargeTerm_eq_sum, fastFullChargeTerm_eq_sum]
  have hsum := Finset.sum_range_add_sum_Ico
    (fun i => h ^ i * fastChargeInner S m i Dv LDv pt) hK
  rw [← hsum, mul_add]

/-- Powers at or above a fixed degree factor through that degree. -/
private theorem fastCharge_tail_factor (D : ℕ) (s H : ℂ) (i : ℕ) (hi : D + 1 ≤ i) :
    (s * H) ^ i = s ^ (D + 1) * (s ^ (i - (D + 1)) * H ^ i) := by
  have hdecomp : (D + 1) + (i - (D + 1)) = i := Nat.add_sub_of_le hi
  calc (s * H) ^ i
      = (s * H) ^ ((D + 1) + (i - (D + 1))) := by
        exact congrArg (fun n : ℕ => (s * H) ^ n) hdecomp.symm
    _ = (s * H) ^ (D + 1) * (s * H) ^ (i - (D + 1)) := pow_add _ _ _
    _ = (s ^ (D + 1) * H ^ (D + 1)) *
          (s ^ (i - (D + 1)) * H ^ (i - (D + 1))) := by simp [mul_pow]
    _ = s ^ (D + 1) * (s ^ (i - (D + 1)) *
          (H ^ (D + 1) * H ^ (i - (D + 1)))) := by ring
    _ = s ^ (D + 1) * (s ^ (i - (D + 1)) *
          H ^ ((D + 1) + (i - (D + 1)))) := by rw [← pow_add]
    _ = s ^ (D + 1) * (s ^ (i - (D + 1)) * H ^ i) := by rw [hdecomp]

/-- The high powers of a product factor out the fixed degree. -/
private theorem fastCharge_tail_eq_pow (D Q : ℕ) (m : ℕ)
    (Dv LDv q s H : ℂ) (pt : MixedCoefficientPoint S) :
    (if m = 0 then (1 : ℂ) else q) *
        ∑ i ∈ Finset.Ico (D + 1) Q, (s * H) ^ i * fastChargeInner S m i Dv LDv pt =
      s ^ (D + 1) *
        ((if m = 0 then (1 : ℂ) else q) *
          ∑ i ∈ Finset.Ico (D + 1) Q,
            (s ^ (i - (D + 1)) * H ^ i) * fastChargeInner S m i Dv LDv pt) := by
  let pref : ℂ := if m = 0 then 1 else q
  let inner : ℕ → ℂ := fun i => fastChargeInner S m i Dv LDv pt
  change pref * ∑ i ∈ Finset.Ico (D + 1) Q, (s * H) ^ i * inner i =
    s ^ (D + 1) * (pref * ∑ i ∈ Finset.Ico (D + 1) Q,
      (s ^ (i - (D + 1)) * H ^ i) * inner i)
  calc pref * ∑ i ∈ Finset.Ico (D + 1) Q, (s * H) ^ i * inner i
      = ∑ i ∈ Finset.Ico (D + 1) Q, pref * ((s * H) ^ i * inner i) := by
        rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.Ico (D + 1) Q,
          s ^ (D + 1) * (pref * ((s ^ (i - (D + 1)) * H ^ i) * inner i)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : D + 1 ≤ i := (Finset.mem_Ico.mp hi).1
        rw [fastCharge_tail_factor D s H i hi']
        ring
    _ = s ^ (D + 1) * ∑ i ∈ Finset.Ico (D + 1) Q,
          pref * ((s ^ (i - (D + 1)) * H ^ i) * inner i) := by
        rw [← Finset.mul_sum]
    _ = s ^ (D + 1) * (pref * ∑ i ∈ Finset.Ico (D + 1) Q,
          (s ^ (i - (D + 1)) * H ^ i) * inner i) := by
        rw [← Finset.mul_sum]

/-- Above a fixed degree the charge term is that degree times a series in the product. -/
private theorem fastFullChargeTerm_high_eq_pow (D Q : ℕ) (m : ℕ) (Dv LDv q s H : ℂ)
    (pt : MixedCoefficientPoint S) :
    fastFullChargeTerm S Q m Dv LDv q (s * H) pt =
      fastFullChargeTerm S (min Q (D + 1)) m Dv LDv q (s * H) pt +
        s ^ (D + 1) *
          ((if m = 0 then (1 : ℂ) else q) *
            ∑ i ∈ Finset.Ico (D + 1) Q,
              (s ^ (i - (D + 1)) * H ^ i) * fastChargeInner S m i Dv LDv pt) := by
  by_cases hQ : D + 1 ≤ Q
  · have hmin : min Q (D + 1) = D + 1 := by omega
    rw [hmin, fastFullChargeTerm_split Q (D + 1) hQ, fastCharge_tail_eq_pow]
  · have hlt : Q ≤ D := by omega
    have hmin : min Q (D + 1) = Q := by omega
    have hempty : Finset.Ico (D + 1) Q = ∅ := by
      rw [Finset.Ico_eq_empty_iff]
      omega
    rw [hmin, hempty]
    simp only [Finset.sum_empty, mul_zero, add_zero]

/-- On stage `true`, at a natural charge, the base value is the full charge term at the reciprocal ratio. -/
private theorem fastBaseValueAt_true_eq {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (ε ε' ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (pt : MixedCoefficientPoint S)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) :
    fastBaseValueAt g (fastExtension D) Φ ε ε' ν true p y pt =
      fastFullChargeTerm S (fastGevreyDegree ε' p) hν.choose
        (fastSlotAt g y.1 .shift trivial) (fastLDValue g y.1)
        (fastSlotAt g y.1 .charge trivial)
        (((fastPoleRatio g (fastExtension D)).value y)⁻¹) pt := by
  simp only [fastBaseValueAt, dite_eq_left hν, if_true]

/-- Off the natural charges the stage-`true` base value is zero. -/
private theorem fastBaseValueAt_true_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (ε ε' ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (pt : MixedCoefficientPoint S)
    (hν : ¬ ∃ j : ℕ, (j : ℝ) = ν) :
    fastBaseValueAt g (fastExtension D) Φ ε ε' ν true p y pt = 0 := by
  simp only [fastBaseValueAt, dite_eq_right hν]

/-- The correction quotient in the reciprocal of the retained ratio. -/
private def fastPoleQuotient {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n) : ℂ :=
  (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t w * z t) /
    (g.ratioUnit (fastExtension D) w *
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t w * z t))

/-- The reciprocal of the retained ratio is the inverse slot times the correction quotient. -/
private theorem fastPoleRatio_inv_eq_slot_quotient {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    ((fastPoleRatio g (fastExtension D)).value y)⁻¹ =
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot *
        fastPoleQuotient g y.1 y.2 := by
  simp only [fastPoleQuotient]
  exact fastPoleRatio_inv_eq_slot_mul g y

/-- The series that remains after a fixed power of the inverse slot is removed. -/
private def fastChargeTailSeries (Ddeg Q degree : ℕ) (Dv LDv q s H : ℂ)
    (pt : MixedCoefficientPoint S) : ℂ :=
  (if degree = 0 then (1 : ℂ) else q) *
    ∑ i ∈ Finset.Ico (Ddeg + 1) Q,
      (s ^ (i - (Ddeg + 1)) * H ^ i) * fastChargeInner S degree i Dv LDv pt

/-- Above a fixed degree the charge term is the truncated head plus that degree times the tail series. -/
private theorem fastFullChargeTerm_high_eq_tail (Ddeg Q degree : ℕ) (Dv LDv q s H : ℂ)
    (pt : MixedCoefficientPoint S) :
    fastFullChargeTerm S Q degree Dv LDv q (s * H) pt =
      fastFullChargeTerm S (min Q (Ddeg + 1)) degree Dv LDv q (s * H) pt +
        s ^ (Ddeg + 1) * fastChargeTailSeries Ddeg Q degree Dv LDv q s H pt := by
  rw [fastFullChargeTerm_high_eq_pow Ddeg Q degree Dv LDv q s H pt]
  simp [fastChargeTailSeries]

/-- A jet of the zero function is zero. -/
private theorem mixedOutputJet_zero (word : List (Fin a))
    (z : (ℂ × ℂ) × MixedCoefficientPoint S) :
    mixedOutputJet C (fun _ => (0 : ℂ)) word z = 0 := by
  induction word generalizing z with
  | nil => rfl
  | cons _j word ih =>
      simp only [mixedOutputJet]
      have hfun : mixedOutputJet C (fun _ => (0 : ℂ)) word = fun _ => (0 : ℂ) := by
        funext x
        exact ih x
      rw [hfun]
      simp

/-- Jets along a word stay holomorphic on an open set. -/
private theorem analyticOnNhd_mixedOutputJet_on
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} (hU : IsOpen U)
    (f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (word : List (Fin a)) :
    AnalyticOnNhd ℂ (mixedOutputJet C f word) U := by
  induction word with
  | nil => exact hf
  | cons j rest ih =>
      have hderiv := ih.fderiv_of_isOpen hU
      let e := mixedDirection (C.layout (Pi.single j 1))
      have happly := (ContinuousLinearMap.apply ℂ ℂ e).comp_analyticOnNhd hderiv
      have heq : (ContinuousLinearMap.apply ℂ ℂ e) ∘ (fderiv ℂ (mixedOutputJet C f rest)) =
          (fun x => fderiv ℂ (mixedOutputJet C f rest) x e) := rfl
      rw [heq] at happly
      simpa [mixedOutputJet, e] using happly

/-- Jets along a word are additive for functions holomorphic on an open set. -/
private theorem mixedOutputJet_add_on
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} (hU : IsOpen U)
    (f g : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (word : List (Fin a)) :
    ∀ x ∈ U, mixedOutputJet C (fun y => f y + g y) word x =
      mixedOutputJet C f word x + mixedOutputJet C g word x := by
  induction word with
  | nil => intro x _hx; rfl
  | cons j rest ih =>
      have hF : AnalyticOnNhd ℂ (mixedOutputJet C (fun y => f y + g y) rest) U :=
        analyticOnNhd_mixedOutputJet_on hU _ (hf.add hg) rest
      have hG : AnalyticOnNhd ℂ (mixedOutputJet C f rest) U :=
        analyticOnNhd_mixedOutputJet_on hU f hf rest
      have hH : AnalyticOnNhd ℂ (mixedOutputJet C g rest) U :=
        analyticOnNhd_mixedOutputJet_on hU g hg rest
      intro x hx
      let F := mixedOutputJet C (fun y => f y + g y) rest
      let G := mixedOutputJet C f rest
      let H := mixedOutputJet C g rest
      have hnear : F =ᶠ[nhds x] (fun y => G y + H y) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      have hright : HasFDerivAt (fun y => G y + H y)
          (fderiv ℂ G x + fderiv ℂ H x) x :=
        ((hG x hx).differentiableAt.hasFDerivAt).add (hH x hx).differentiableAt.hasFDerivAt
      have hleft := hright.congr_of_eventuallyEq hnear
      have hderiv : fderiv ℂ F x = fderiv ℂ G x + fderiv ℂ H x := hleft.fderiv
      let e := mixedDirection (C.layout (Pi.single j 1))
      change fderiv ℂ F x e = fderiv ℂ G x e + fderiv ℂ H x e
      rw [hderiv]
      simp

/-- Off the natural charges the stage-`true` word jet is zero. -/
private theorem fastValue_true_zero_of_not_nat {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (word : List (Fin a)) (ε ε' ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hν : ¬ ∃ j : ℕ, (j : ℝ) = ν) :
    fastValue g (fastChartData A) Φ word ε ε' ν true p y = 0 := by
  have hfun : fastValueShift g (fastChartData A) Φ ε ε' ν true p y = fun _ => 0 := by
    funext v
    unfold fastValueShift
    exact fastBaseValueAt_true_zero g Φ ε ε' ν p
      (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1, y.2)
      (fastCoefficientPoint (fastChartData A) y.2 + v.2) hν
  unfold fastValue
  rw [hfun]
  exact mixedOutputJet_zero word 0

/-- On stage `true` the shifted value splits into a fixed-degree head and an inverse-slot power. -/
private theorem fastValueShift_true_high_split {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1)
    (Y : MixedChartData A (fastExtension D))
    (Φ : MixedFastChartLibrary S) (ε ε' ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (Ddeg : ℕ) :
    fastValueShift g Y Φ ε ε' ν true p y v =
      fastFullChargeTerm S (min (fastGevreyDegree ε' p) (Ddeg + 1)) hν.choose
        (fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1) .shift trivial)
        (fastLDValue g (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1))
        (fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1) .charge trivial)
        (((fastPoleRatio g (fastExtension D)).value
            (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1, y.2))⁻¹)
        (fastCoefficientPoint Y y.2 + v.2) +
        (y.1 (fastPoleRatio g (fastExtension D)).inverseSlot) ^ (Ddeg + 1) *
          fastChargeTailSeries Ddeg (fastGevreyDegree ε' p) hν.choose
            (fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1) .shift trivial)
            (fastLDValue g (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1))
            (fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1) .charge trivial)
            (y.1 (fastPoleRatio g (fastExtension D)).inverseSlot)
            (fastPoleQuotient g (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1) y.2)
            (fastCoefficientPoint Y y.2 + v.2) := by
  set z := fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1 with hz
  set s := y.1 (fastPoleRatio g (fastExtension D)).inverseSlot with hsdef
  set H := fastPoleQuotient g z y.2 with hH
  set Q := fastGevreyDegree ε' p with hQ
  set pt := fastCoefficientPoint Y y.2 + v.2 with hpt
  unfold fastValueShift
  rw [fastBaseValueAt_true_eq g Φ ε ε' ν p (z, y.2) pt hν]
  have hshift : z (fastPoleRatio g (fastExtension D)).inverseSlot = s := by
    rw [hz, hsdef]
    exact fastSlotShift_inverse g (fastOmega S : ℝ) ν v.1 y.1
  have hinv :
      ((fastPoleRatio g (fastExtension D)).value (z, y.2))⁻¹ = s * H := by
    have hquot := fastPoleRatio_inv_eq_slot_quotient g (z, y.2)
    have hfst : (z, y.2).1 = z := rfl
    have hsnd : (z, y.2).2 = y.2 := rfl
    rw [hfst, hsnd] at hquot
    rw [hshift, ← hH] at hquot
    exact hquot
  rw [hinv]
  exact fastFullChargeTerm_high_eq_tail Ddeg Q hν.choose
    (fastSlotAt g z .shift trivial) (fastLDValue g z)
    (fastSlotAt g z .charge trivial) s H pt

/-- The fixed-degree head of a shifted stage-`true` value. -/
private def fastRetirementHead {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (_Φ : MixedFastChartLibrary S)
    (ε' ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (Ddeg : ℕ) :
    (ℂ × ℂ) × MixedCoefficientPoint S → ℂ :=
  fun v =>
    let z := fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1
    fastFullChargeTerm S (min (fastGevreyDegree ε' p) (Ddeg + 1)) hν.choose
      (fastSlotAt g z .shift trivial) (fastLDValue g z)
      (fastSlotAt g z .charge trivial)
      (((fastPoleRatio g (fastExtension D)).value (z, y.2))⁻¹)
      (fastCoefficientPoint (fastChartData A) y.2 + v.2)

/-- The series carried by one fixed power of the inverse slot. -/
private def fastRetirementTail {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (_Φ : MixedFastChartLibrary S)
    (ε' ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (Ddeg : ℕ) :
    (ℂ × ℂ) × MixedCoefficientPoint S → ℂ :=
  fun v =>
    let z := fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1
    fastChargeTailSeries Ddeg (fastGevreyDegree ε' p) hν.choose
      (fastSlotAt g z .shift trivial) (fastLDValue g z)
      (fastSlotAt g z .charge trivial)
      (y.1 (fastPoleRatio g (fastExtension D)).inverseSlot)
      (fastPoleQuotient g z y.2)
      (fastCoefficientPoint (fastChartData A) y.2 + v.2)

/-- The shifted stage-`true` value is the head plus one power of the inverse slot times the tail. -/
private theorem fastValueShift_eq_retirement {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (ε ε' ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (Ddeg : ℕ) :
    fastValueShift g (fastChartData A) Φ ε ε' ν true p y v =
      fastRetirementHead g Φ ε' ν p y hν Ddeg v +
        (y.1 (fastPoleRatio g (fastExtension D)).inverseSlot) ^ (Ddeg + 1) *
          fastRetirementTail g Φ ε' ν p y hν Ddeg v := by
  simpa [fastRetirementHead, fastRetirementTail] using
    fastValueShift_true_high_split g (fastChartData A) Φ ε ε' ν p y v hν Ddeg

/-- Jets along a word agree when the functions agree on an open set. -/
private theorem mixedOutputJet_congr_on
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} (hU : IsOpen U)
    (f g : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (heq : ∀ x ∈ U, f x = g x) (word : List (Fin a)) :
    ∀ x ∈ U, mixedOutputJet C f word x = mixedOutputJet C g word x := by
  induction word with
  | nil =>
      intro x hx
      exact heq x hx
  | cons j rest ih =>
      have hF : AnalyticOnNhd ℂ (mixedOutputJet C f rest) U :=
        analyticOnNhd_mixedOutputJet_on hU f hf rest
      have hG : AnalyticOnNhd ℂ (mixedOutputJet C g rest) U :=
        analyticOnNhd_mixedOutputJet_on hU g hg rest
      intro x hx
      let F := mixedOutputJet C f rest
      let G := mixedOutputJet C g rest
      have hnear : G =ᶠ[nhds x] F := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact (ih y hy).symm
      have hderiv : fderiv ℂ G x = fderiv ℂ F x :=
        ((hF x hx).differentiableAt.hasFDerivAt.congr_of_eventuallyEq hnear).fderiv
      let e := mixedDirection (C.layout (Pi.single j 1))
      change fderiv ℂ F x e = fderiv ℂ G x e
      rw [hderiv]

/-- On a natural charge the stage-`true` word jet splits into the head jet and an inverse-slot power. -/
private theorem fastValue_true_high_split {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (word : List (Fin a)) (ε ε' ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (Ddeg : ℕ)
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} (hU : IsOpen U)
    (h0 : (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ∈ U)
    (hhead : AnalyticOnNhd ℂ (fastRetirementHead g Φ ε' ν p y hν Ddeg) U)
    (htail : AnalyticOnNhd ℂ (fastRetirementTail g Φ ε' ν p y hν Ddeg) U) :
    fastValue g (fastChartData A) Φ word ε ε' ν true p y =
      mixedOutputJet C (fastRetirementHead g Φ ε' ν p y hν Ddeg) word 0 +
        (y.1 (fastPoleRatio g (fastExtension D)).inverseSlot) ^ (Ddeg + 1) *
          mixedOutputJet C (fastRetirementTail g Φ ε' ν p y hν Ddeg) word 0 := by
  let c : ℂ := (y.1 (fastPoleRatio g (fastExtension D)).inverseSlot) ^ (Ddeg + 1)
  let head := fastRetirementHead g Φ ε' ν p y hν Ddeg
  let tail := fastRetirementTail g Φ ε' ν p y hν Ddeg
  have hscale : AnalyticOnNhd ℂ (fun v => c * tail v) U := by
    have hconst : AnalyticOnNhd ℂ (fun _ : (ℂ × ℂ) × MixedCoefficientPoint S => c) U :=
      analyticOnNhd_const
    have hmul := hconst.mul htail
    refine hmul.congr hU ?_
    intro v _
    rfl
  have hsum : AnalyticOnNhd ℂ (fun v => head v + c * tail v) U := by
    have hadd := hhead.add hscale
    refine hadd.congr hU ?_
    intro v _
    rfl
  have hagree : ∀ v ∈ U,
      fastValueShift g (fastChartData A) Φ ε ε' ν true p y v = head v + c * tail v := by
    intro v _
    simpa [head, tail, c] using
      fastValueShift_eq_retirement g Φ ε ε' ν p y v hν Ddeg
  have hshift : AnalyticOnNhd ℂ
      (fastValueShift g (fastChartData A) Φ ε ε' ν true p y) U := by
    refine hsum.congr hU ?_
    intro v hv
    exact (hagree v hv).symm
  have hjet :
      mixedOutputJet C (fastValueShift g (fastChartData A) Φ ε ε' ν true p y) word 0 =
        mixedOutputJet C (fun v => head v + c * tail v) word 0 :=
    mixedOutputJet_congr_on hU
      (fastValueShift g (fastChartData A) Φ ε ε' ν true p y)
      (fun v => head v + c * tail v) hshift hsum hagree word 0 h0
  have hadd :
      mixedOutputJet C (fun v => head v + c * tail v) word 0 =
        mixedOutputJet C head word 0 + mixedOutputJet C (fun v => c * tail v) word 0 :=
    mixedOutputJet_add_on hU head (fun v => c * tail v) hhead hscale word 0 h0
  have hconst :
      mixedOutputJet C (fun v => c * tail v) word 0 =
        c * mixedOutputJet C tail word 0 :=
    mixedOutputJet_const_mul word tail c 0
  calc fastValue g (fastChartData A) Φ word ε ε' ν true p y
      = mixedOutputJet C (fun v => head v + c * tail v) word 0 := by
          unfold fastValue
          exact hjet
    _ = mixedOutputJet C head word 0 + mixedOutputJet C (fun v => c * tail v) word 0 := hadd
    _ = mixedOutputJet C head word 0 + c * mixedOutputJet C tail word 0 := by
          rw [hconst]
    _ = mixedOutputJet C (fastRetirementHead g Φ ε' ν p y hν Ddeg) word 0 +
          (y.1 (fastPoleRatio g (fastExtension D)).inverseSlot) ^ (Ddeg + 1) *
            mixedOutputJet C (fastRetirementTail g Φ ε' ν p y hν Ddeg) word 0 := by
          rfl

/-- A named slot other than the inverse slot is a different index. -/
private theorem fast_named_slot_ne_inverse {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (s : FastSlot m) (hs : s.Valid g)
    (hnot : s ≠ FastSlot.inverse) :
    fastSlotEquiv g ⟨s, hs⟩ ≠ (fastPoleRatio g (fastExtension D)).inverseSlot := by
  intro h
  let inverse : FastSlotIndex g := ⟨FastSlot.inverse, by trivial⟩
  have hi0 : (fastPoleRatio g (fastExtension D)).inverseSlot = fastSlotEquiv g inverse := rfl
  rw [hi0] at h
  have hidx := Equiv.injective (fastSlotEquiv g) h
  have hval : s = FastSlot.inverse := congrArg Subtype.val hidx
  exact hnot hval

/-- Updating the inverse slot does not change any other slot. -/
private theorem fastSlotAt_update_inverse {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (t0 : ℂ)
    (s : FastSlot m) (hs : s.Valid g) (hnot : s ≠ FastSlot.inverse) :
    fastSlotAt g (Function.update z (fastPoleRatio g (fastExtension D)).inverseSlot t0) s hs =
      fastSlotAt g z s hs := by
  simp [fastSlotAt, Function.update_of_ne (fast_named_slot_ne_inverse g s hs hnot)]

/-- The sum `L·D` does not read the inverse slot. -/
private theorem fastLDValue_update_inverse {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (t0 : ℂ) :
    fastLDValue g (Function.update z (fastPoleRatio g (fastExtension D)).inverseSlot t0) =
      fastLDValue g z := by
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  unfold fastLDValue
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases s with ⟨s, hs⟩
  cases s with
  | shiftNode l =>
      have hne := fast_named_slot_ne_inverse g (.shiftNode l) hs (by intro h; cases h)
      simp [Function.update_of_ne hne]
  | shiftOrdinary =>
      have hne := fast_named_slot_ne_inverse g .shiftOrdinary hs (by intro h; cases h)
      simp [Function.update_of_ne hne]
  | _ => simp

/-- The shift commutes with replacing the inverse slot. -/
private theorem fastSlotShift_update_inverse {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (t0 : ℂ) :
    fastSlotShift g ω ν v
        (Function.update z (fastPoleRatio g (fastExtension D)).inverseSlot t0) =
      Function.update (fastSlotShift g ω ν v z)
        (fastPoleRatio g (fastExtension D)).inverseSlot t0 := by
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  have hi0 : i0 = (fastPoleRatio g (fastExtension D)).inverseSlot := rfl
  have hshift_ne : fastSlotEquiv g ⟨FastSlot.shift, by trivial⟩ ≠ i0 :=
    fast_named_slot_ne_inverse g .shift (by trivial) (by intro h; cases h)
  have hlead_ne (c : Fin 2) : fastSlotEquiv g ⟨FastSlot.leadInverse c, by trivial⟩ ≠ i0 :=
    fast_named_slot_ne_inverse g (.leadInverse c) (by trivial) (by intro h; cases h)
  funext s
  rw [← hi0]
  by_cases hs : s = i0
  · subst hs
    have hleft := fastSlotShift_inverse g ω ν v (Function.update z i0 t0)
    rw [← hi0] at hleft
    rw [hleft, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hs]
    cases hslot : ((fastSlotEquiv g).symm s).1 with
    | charge =>
        simp only [fastSlotShift, hslot]
        rw [Function.update_of_ne hs]
    | shift =>
        simp only [fastSlotShift, hslot]
        rw [Function.update_of_ne hs]
    | shiftNode _ =>
        simp only [fastSlotShift, hslot]
        rw [Function.update_of_ne hs]
    | shiftOrdinary =>
        simp only [fastSlotShift, hslot, fastSlotAt]
        rw [Function.update_of_ne hs, Function.update_of_ne hshift_ne]
    | inverse =>
        exfalso
        apply hs
        let inverse : FastSlotIndex g := ⟨FastSlot.inverse, by trivial⟩
        have hidx : (fastSlotEquiv g).symm s = inverse :=
          Subtype.ext (by rw [hslot])
        have happly : i0 = fastSlotEquiv g inverse := rfl
        rw [← Equiv.apply_symm_apply (fastSlotEquiv g) s, hidx, happly]
    | thetaNode _ _ =>
        simp only [fastSlotShift, hslot]
        rw [Function.update_of_ne hs]
    | thetaOrdinary c =>
        simp only [fastSlotShift, hslot, fastSlotAt]
        rw [Function.update_of_ne hs, Function.update_of_ne (hlead_ne c)]
    | leadInverse _ =>
        simp only [fastSlotShift, hslot]
        rw [Function.update_of_ne hs]

/-- The correction quotient does not read the inverse slot. -/
private theorem fastPoleQuotient_update_inverse {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n) (t0 : ℂ) :
    fastPoleQuotient g
        (Function.update z (fastPoleRatio g (fastExtension D)).inverseSlot t0) w =
      fastPoleQuotient g z w := by
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  let Qratio := fastPoleRatio g (fastExtension D)
  let inverse : FastSlotIndex g := ⟨FastSlot.inverse, by trivial⟩
  have hslot : ((fastSlotEquiv g).symm i0).1 = FastSlot.inverse := by
    have hi0 : i0 = fastSlotEquiv g inverse := rfl
    rw [hi0, Equiv.symm_apply_apply]
  have hnum0 : Qratio.numerator i0 w = 0 := by
    simp [Qratio, fastPoleRatio, hslot, fastThetaCoeff]
  have hden0 : Qratio.denominator i0 w = 0 := by
    simp [Qratio, fastPoleRatio, hslot, fastThetaCoeff]
  have hsum (coeff : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hzero : coeff i0 = 0) :
      (∑ t, coeff t * Function.update z i0 t0 t) = ∑ t, coeff t * z t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t = i0
    · simp [ht, hzero]
    · rw [Function.update_of_ne ht]
  simp only [fastPoleQuotient, Qratio]
  rw [hsum (fun t => Qratio.numerator t w) hnum0,
    hsum (fun t => Qratio.denominator t w) hden0]

/-- Derivatives at zero of the charge polynomial in one scalar factor. -/
private theorem fastFullChargeTerm_iteratedDeriv
    (Q degree n : ℕ) (Dv LDv q H : ℂ) (pt : MixedCoefficientPoint S) :
    iteratedDeriv n (fun t : ℂ =>
        fastFullChargeTerm S Q degree Dv LDv q (t * H) pt) (0 : ℂ) =
      if n < Q then
        (n.factorial : ℂ) *
          ((if degree = 0 then (1 : ℂ) else q) *
            (H ^ n * fastChargeInner S degree n Dv LDv pt))
      else 0 := by
  classical
  let pref : ℂ := if degree = 0 then 1 else q
  let inner : ℕ → ℂ := fun i => fastChargeInner S degree i Dv LDv pt
  have hfun : (fun t : ℂ => fastFullChargeTerm S Q degree Dv LDv q (t * H) pt) =
      fun t : ℂ => pref * ∑ i ∈ Finset.range Q, (t * H) ^ i * inner i := by
    funext t
    rw [fastFullChargeTerm_eq_sum]
  rw [hfun]
  rw [iteratedDeriv_const_mul_field pref (fun t => ∑ i ∈ Finset.range Q, (t * H) ^ i * inner i)]
  have hterm (i : ℕ) : ContDiffAt ℂ n (fun t : ℂ => (t * H) ^ i * inner i) 0 := by
    refine ContDiffAt.mul ?_ contDiffAt_const
    apply ContDiff.contDiffAt
    exact ((contDiff_id.mul (contDiff_const : ContDiff ℂ n fun _ : ℂ => H)).pow i)
  rw [iteratedDeriv_fun_sum (f := fun i t => (t * H) ^ i * inner i) (fun i _ => hterm i)]
  have hone (i : ℕ) :
      iteratedDeriv n (fun t : ℂ => (t * H) ^ i * inner i) 0 =
        iteratedDeriv n (fun t : ℂ => (t * H) ^ i) 0 * inner i :=
    iteratedDeriv_mul_const_field (fun t : ℂ => (t * H) ^ i) (inner i)
  simp only [hone]
  have hpow (i : ℕ) :
      iteratedDeriv n (fun t : ℂ => (t * H) ^ i) 0 =
        iteratedDeriv n (fun t : ℂ => t ^ i) 0 * H ^ i := by
    have hmul : (fun t : ℂ => (t * H) ^ i) = fun t : ℂ => t ^ i * H ^ i := by
      funext t
      rw [mul_pow]
    rw [hmul]
    exact iteratedDeriv_mul_const_field (fun t : ℂ => t ^ i) (H ^ i)
  simp only [hpow, iteratedDeriv_fun_pow_zero]
  by_cases hn : n < Q
  · have hmem : n ∈ Finset.range Q := Finset.mem_range.mpr hn
    rw [Finset.sum_eq_single n]
    · rw [if_pos hn, if_pos (Eq.refl n)]
      have hpref : pref = (if degree = 0 then (1 : ℂ) else q) := rfl
      rw [← hpref]
      ring
    · intro i _hi hne
      simp [hne.symm]
    · intro hnot
      exact absurd hmem hnot
  · have hzero : ∑ x ∈ Finset.range Q,
        ↑(if n = x then x.factorial else 0) * H ^ x * inner x = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hlt : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) (not_lt.mp hn)
        simp [ne_of_gt hlt]
    rw [hzero]
    simp [hn]

/-- The partial sum of the charge polynomial is its Taylor polynomial at zero. -/
private theorem fastFullChargeTerm_eq_taylor
    (Ddeg Q degree : ℕ) (Dv LDv q s H : ℂ) (pt : MixedCoefficientPoint S) :
    fastFullChargeTerm S (min Q (Ddeg + 1)) degree Dv LDv q (s * H) pt =
      ∑ n ∈ Finset.range (min Q (Ddeg + 1)),
        iteratedDeriv n (fun t : ℂ =>
            fastFullChargeTerm S Q degree Dv LDv q (t * H) pt) 0 /
          (n.factorial : ℂ) * s ^ n := by
  classical
  set K := min Q (Ddeg + 1) with hKdef
  have hK : K ≤ Q := min_le_left _ _
  rw [fastFullChargeTerm_eq_sum]
  let pref : ℂ := if degree = 0 then 1 else q
  let inner : ℕ → ℂ := fun i => fastChargeInner S degree i Dv LDv pt
  change pref * ∑ i ∈ Finset.range K, (s * H) ^ i * inner i = _
  have hfac (n : ℕ) : (n.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnQ : n < Q := lt_of_lt_of_le (Finset.mem_range.mp hn) hK
  rw [fastFullChargeTerm_iteratedDeriv]
  have hpref : pref = (if degree = 0 then (1 : ℂ) else q) := rfl
  simp only [hnQ, ← hpref]
  have hpow : (s * H) ^ n = s ^ n * H ^ n := mul_pow s H n
  calc pref * ((s * H) ^ n * inner n)
      = pref * (s ^ n * H ^ n * inner n) := by
        rw [hpow]
    _ = (n.factorial : ℂ) * (pref * (H ^ n * inner n)) / (n.factorial : ℂ) * s ^ n := by
        field_simp [hfac n]

/-- Differentiating only in the first factor preserves joint holomorphy. -/
private theorem analyticOnNhd_param_iteratedDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set (ℂ × E)} (hU : IsOpen U) {F : ℂ × E → ℂ}
    (hF : AnalyticOnNhd ℂ F U) (n : ℕ) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × E => iteratedDeriv n (fun t : ℂ => F (t, p.2)) p.1) U := by
  induction n with
  | zero =>
      simpa [iteratedDeriv_zero] using hF
  | succ n ih =>
      let G : ℂ × E → ℂ := fun p => iteratedDeriv n (fun t : ℂ => F (t, p.2)) p.1
      have hG : AnalyticOnNhd ℂ G U := ih
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ G) U := hG.fderiv_of_isOpen hU
      let e : ℂ × E := (1, 0)
      have happly : AnalyticOnNhd ℂ ((ContinuousLinearMap.apply ℂ ℂ e) ∘ fderiv ℂ G) U :=
        (ContinuousLinearMap.apply ℂ ℂ e).comp_analyticOnNhd hderiv
      refine happly.congr hU ?_
      intro p hp
      change fderiv ℂ G p e = iteratedDeriv (n + 1) (fun t : ℂ => F (t, p.2)) p.1
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv n (fun t : ℂ => F (t, p.2)) = fun t : ℂ => G (t, p.2) := by
        funext t
        rfl
      rw [hfun]
      let slice : ℂ → ℂ × E := fun t => (t, p.2)
      have hmap : HasFDerivAt slice (ContinuousLinearMap.inl ℂ ℂ E) p.1 :=
        hasFDerivAt_prodMk_left p.1 p.2
      have hGdiff : DifferentiableAt ℂ G p := (hG p hp).differentiableAt
      have hGat : HasFDerivAt G (fderiv ℂ G p) (slice p.1) := by
        change HasFDerivAt G (fderiv ℂ G p) p
        exact hGdiff.hasFDerivAt
      have hcomp := HasFDerivAt.comp p.1 hGat hmap
      have hfderiv : fderiv ℂ (G ∘ slice) p.1 =
          (fderiv ℂ G p).comp (ContinuousLinearMap.inl ℂ ℂ E) := hcomp.fderiv
      have hslice_eq : (fun t : ℂ => G (t, p.2)) = G ∘ slice := by
        funext t
        rfl
      rw [hslice_eq]
      have hinl : (ContinuousLinearMap.inl ℂ ℂ E) (1 : ℂ) = e := by
        simp [e, ContinuousLinearMap.inl_apply]
      calc fderiv ℂ G p e
          = fderiv ℂ G p ((ContinuousLinearMap.inl ℂ ℂ E) 1) := by rw [hinl]
        _ = ((fderiv ℂ G p).comp (ContinuousLinearMap.inl ℂ ℂ E)) 1 := by
            simp [ContinuousLinearMap.comp_apply]
        _ = fderiv ℂ (G ∘ slice) p.1 1 := by rw [← hfderiv]
        _ = deriv (G ∘ slice) p.1 := rfl

/-- The fixed-degree head is the Taylor polynomial in the inverse slot. -/
private theorem fastRetirementHead_eq_taylor {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (ε ε' ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (Ddeg : ℕ) :
    fastRetirementHead g Φ ε' ν p y hν Ddeg v =
      ∑ n ∈ Finset.range (min (fastGevreyDegree ε' p) (Ddeg + 1)),
        iteratedDeriv n (fun t : ℂ =>
          fastValueShift g (fastChartData A) Φ ε ε' ν true p
            (Function.update y.1 (fastPoleRatio g (fastExtension D)).inverseSlot t, y.2) v) 0 /
          (n.factorial : ℂ) *
            (y.1 (fastPoleRatio g (fastExtension D)).inverseSlot) ^ n := by
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  let z := fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1
  let s := y.1 i0
  let H := fastPoleQuotient g z y.2
  let Q := fastGevreyDegree ε' p
  let pt := fastCoefficientPoint (fastChartData A) y.2 + v.2
  let Dv := fastSlotAt g z .shift trivial
  let LDv := fastLDValue g z
  let q := fastSlotAt g z .charge trivial
  have hhead : fastRetirementHead g Φ ε' ν p y hν Ddeg v =
      fastFullChargeTerm S (min Q (Ddeg + 1)) hν.choose Dv LDv q
        (((fastPoleRatio g (fastExtension D)).value (z, y.2))⁻¹) pt := by
    simp [fastRetirementHead, i0, z, s, H, Q, pt, Dv, LDv, q]
  have hinv : ((fastPoleRatio g (fastExtension D)).value (z, y.2))⁻¹ = s * H := by
    have hquot := fastPoleRatio_inv_eq_slot_quotient g (z, y.2)
    have hfst : (z, y.2).1 = z := rfl
    have hsnd : (z, y.2).2 = y.2 := rfl
    rw [hfst, hsnd] at hquot
    have hslot : z i0 = s := fastSlotShift_inverse g (fastOmega S : ℝ) ν v.1 y.1
    have hH : H = fastPoleQuotient g z y.2 := rfl
    rw [hslot, ← hH] at hquot
    exact hquot
  rw [hhead, hinv, fastFullChargeTerm_eq_taylor Ddeg Q hν.choose Dv LDv q s H pt]
  refine Finset.sum_congr rfl fun n _hn => ?_
  apply congrArg (fun w : ℂ => w / (n.factorial : ℂ) * s ^ n)
  apply congrArg (fun f : ℂ → ℂ => iteratedDeriv n f 0)
  funext t
  let zt := fastSlotShift g (fastOmega S : ℝ) ν v.1 (Function.update y.1 i0 t)
  have hzt : zt = Function.update z i0 t :=
    fastSlotShift_update_inverse g (fastOmega S : ℝ) ν v.1 y.1 t
  have hDv : fastSlotAt g zt .shift trivial = Dv := by
    rw [hzt]
    exact fastSlotAt_update_inverse g z t .shift (by trivial) (by intro h; cases h)
  have hq : fastSlotAt g zt .charge trivial = q := by
    rw [hzt]
    exact fastSlotAt_update_inverse g z t .charge (by trivial) (by intro h; cases h)
  have hLD : fastLDValue g zt = LDv := by
    rw [hzt]
    exact fastLDValue_update_inverse g z t
  have hH : fastPoleQuotient g zt y.2 = H := by
    rw [hzt]
    exact fastPoleQuotient_update_inverse g z y.2 t
  have hbase := fastBaseValueAt_true_eq g Φ ε ε' ν p (zt, y.2) pt hν
  unfold fastValueShift
  rw [hbase]
  have hquot := fastPoleRatio_inv_eq_slot_quotient g (zt, y.2)
  have hfst : (zt, y.2).1 = zt := rfl
  have hsnd : (zt, y.2).2 = y.2 := rfl
  rw [hfst, hsnd] at hquot
  have ht0 : zt i0 = t := by
    rw [hzt]
    exact Function.update_self i0 t z
  rw [ht0, hH] at hquot
  rw [hquot, hDv, hLD, hq]

/-- Replacing the inverse slot by zero keeps a stage-true room point in the joint wide room. -/
private theorem fast_zeroInverse_mem_jointWideRoom {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ)
    {y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n}
    (hy : y ∈ fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
      κ.parameter ν true p) :
    ((Function.update y.1 (fastPoleRatio g (fastExtension D)).inverseSlot 0, y.2),
      fastCoefficientPoint (fastChartData A) y.2) ∈
      fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
        κ.parameter ν true p := by
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  have hi0 : i0 = (fastPoleRatio g (fastExtension D)).inverseSlot := rfl
  rw [← hi0]
  obtain ⟨hord, hamp, hstate, hparam, hslots, hnonzero, -, hfloor⟩ := hy
  have hnum0 : (fastPoleRatio g (fastExtension D)).numerator i0 y.2 = 0 := by
    let inverse : FastSlotIndex g := ⟨FastSlot.inverse, by trivial⟩
    have hslot : ((fastSlotEquiv g).symm i0).1 = FastSlot.inverse := by
      have happly : i0 = fastSlotEquiv g inverse := rfl
      rw [happly, Equiv.symm_apply_apply]
    simp [fastPoleRatio, hslot, fastThetaCoeff]
  have hsum : (∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 *
      Function.update y.1 i0 0 t) =
      ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t = i0
    · simp [ht, hnum0, Function.update_self]
    · rw [Function.update_of_ne ht]
  have hne : g.ratioUnit (fastExtension D) y.2 *
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 *
        Function.update y.1 i0 0 t) ≠ 0 := by
    rw [hsum]
    exact hnonzero
  have hslots2 : ∀ t, ‖Function.update y.1 i0 (0 : ℂ) t‖ < 2 * κ.slot := by
    intro t
    by_cases ht : t = i0
    · rw [ht, Function.update_self, norm_zero]
      exact mul_pos (by norm_num) κ.slot_pos
    · rw [Function.update_of_ne ht]
      exact (hslots t).trans (by nlinarith [κ.slot_pos])
  exact ⟨hord, by linarith [hamp, κ.amplitude_pos], by linarith [hstate, κ.state_pos],
    by linarith [hparam, κ.parameter_pos], hslots2, hne, (fun h => by cases h), hfloor⟩

set_option maxHeartbeats 8000000 in
/-- The fixed-degree head is holomorphic on a ball of shifts about zero.
Source: `08-mixed.tex:1130–1135`. -/
private theorem fastRetirementHead_analytic {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (Ddeg : ℕ)
    (hy : y ∈ fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
      κ.parameter ν true p) :
    ∃ ρ : ℝ, 0 < ρ ∧
      AnalyticOnNhd ℂ (fastRetirementHead g Φ κ.gevrey ν p y hν Ddeg) (Metric.ball 0 ρ) := by
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  have hi0 : i0 = (fastPoleRatio g (fastExtension D)).inverseSlot := rfl
  let Shift := (ℂ × ℂ) × MixedCoefficientPoint S
  let Dom := ℂ × Shift
  let Q := ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × Shift
  let W := fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
    κ.parameter ν true p
  let emb : Dom → Q := fun r => ((Function.update y.1 i0 r.1, y.2), r.2)
  have hemb : AnalyticOnNhd ℂ emb Set.univ := by
    intro r _
    have hupd : AnalyticAt ℂ (fun s : Dom => Function.update y.1 i0 s.1) r := by
      rw [analyticAt_pi_iff]
      intro t
      by_cases ht : t = i0
      · have hfun : (fun s : Dom => Function.update y.1 i0 s.1 t) = fun s => s.1 := by
          funext s
          rw [ht]
          exact Function.update_self i0 s.1 y.1
        rw [hfun]
        exact analyticAt_fst
      · have hfun : (fun s : Dom => Function.update y.1 i0 s.1 t) = fun _ => y.1 t := by
          funext s
          exact Function.update_of_ne ht s.1 y.1
        rw [hfun]
        exact analyticAt_const
    exact (hupd.prod (analyticAt_const (v := y.2))).prod analyticAt_snd
  let V : Set Q := {q | q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
    ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2),
      fastCoefficientPoint (fastChartData A) q.1.2 + q.2.2) ∈ W}
  have hjoint := analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
    (fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
      κ.parameter ν true p)
    (fastBaseValueAt_true_analytic_joint g Φ κ ν p (fastConstants_endpoint_analytic κ))
  have hVopen : IsOpen V := by
    simpa [V, W, Shift] using hjoint.1
  have hshift : AnalyticOnNhd ℂ
      (fun q : Q => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p q.1 q.2) V := by
    simpa [V, W, Shift] using hjoint.2
  let U0 : Set Dom := emb ⁻¹' V
  have hU0 : IsOpen U0 := hVopen.preimage hemb.continuous
  let F : Dom → ℂ := fun r =>
    fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p (emb r).1 (emb r).2
  have hF : AnalyticOnNhd ℂ F U0 := by
    have hcomp := hshift.comp (hemb.mono (Set.subset_univ U0)) (fun _ hp => hp)
    refine hcomp.congr hU0 ?_
    intro r _
    rfl
  have hzero : ((0 : ℂ), (0 : Shift)) ∈ U0 := by
    change emb (0, (0 : Shift)) ∈ V
    simp only [V, Set.mem_setOf_eq]
    have hy0 := hy
    obtain ⟨hord, -, -, -, -, -, -, -⟩ := hy0
    refine ⟨?_, ?_⟩
    · simpa [emb] using hord
    · have hmem := fast_zeroInverse_mem_jointWideRoom g Φ κ ν p hy
      rw [← hi0] at hmem
      have hclock : ((0 : Shift)).1 = (0 : ℂ × ℂ) := rfl
      have hrest : ((0 : Shift)).2 = (0 : MixedCoefficientPoint S) := rfl
      have hsh := fastSlotShift_zero g (fastOmega S : ℝ) ν (Function.update y.1 i0 (0 : ℂ))
      dsimp only [emb]
      rw [hclock, hrest, hsh, add_zero]
      exact hmem
  let S0 : Set Shift := {v | ((0 : ℂ), v) ∈ U0}
  have hS0 : IsOpen S0 :=
    hU0.preimage (continuous_const.prodMk continuous_id)
  have h0S : (0 : Shift) ∈ S0 := hzero
  have hderiv (n : ℕ) : AnalyticOnNhd ℂ
      (fun v : Shift => iteratedDeriv n (fun t : ℂ => F (t, v)) (0 : ℂ)) S0 := by
    have hincl : AnalyticOnNhd ℂ (fun v : Shift => ((0 : ℂ), v)) S0 :=
      fun _ _ => (analyticAt_const (v := (0 : ℂ))).prod analyticAt_id
    have hcomp :=
      (analyticOnNhd_param_iteratedDeriv hU0 hF n).comp hincl (fun _ hv => hv)
    refine hcomp.congr hS0 ?_
    intro v _
    rfl
  have hpoly : AnalyticOnNhd ℂ (fun v : Shift =>
      ∑ n ∈ Finset.range (min (fastGevreyDegree κ.gevrey p) (Ddeg + 1)),
        iteratedDeriv n (fun t : ℂ => F (t, v)) (0 : ℂ) / (n.factorial : ℂ) *
          (y.1 i0) ^ n) S0 := by
    let K := min (fastGevreyDegree κ.gevrey p) (Ddeg + 1)
    let term : ℕ → Shift → ℂ := fun n v =>
      iteratedDeriv n (fun t : ℂ => F (t, v)) (0 : ℂ) / (n.factorial : ℂ) * (y.1 i0) ^ n
    have hsumFun : AnalyticOnNhd ℂ (∑ n ∈ Finset.range K, term n) S0 := by
      refine Finset.analyticOnNhd_sum (Finset.range K) ?_
      intro n _
      have hmul :=
        (analyticOnNhd_const (v := (y.1 i0) ^ n / (n.factorial : ℂ)) :
          AnalyticOnNhd ℂ (fun _ : Shift => (y.1 i0) ^ n / (n.factorial : ℂ)) S0).mul
          (hderiv n)
      refine hmul.congr hS0 ?_
      intro v _
      simp only [term]
      have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp [hfac]
    refine hsumFun.congr hS0 ?_
    intro v _
    rw [Finset.sum_apply]
  have hhead : AnalyticOnNhd ℂ (fastRetirementHead g Φ κ.gevrey ν p y hν Ddeg) S0 := by
    refine hpoly.congr hS0 ?_
    intro v _
    have hEq := (fastRetirementHead_eq_taylor g Φ κ.cutoff κ.gevrey ν p y v hν Ddeg).symm
    rw [← hi0] at hEq
    have hfun : (fun t : ℂ => F (t, v)) =
        fun t : ℂ => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
          (Function.update y.1 i0 t, y.2) v := by
      funext t
      rfl
    change ∑ n ∈ Finset.range (min (fastGevreyDegree κ.gevrey p) (Ddeg + 1)),
        iteratedDeriv n (fun t : ℂ => F (t, v)) (0 : ℂ) / (n.factorial : ℂ) *
          (y.1 i0) ^ n =
      fastRetirementHead g Φ κ.gevrey ν p y hν Ddeg v
    rw [hfun]
    exact hEq
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hS0 0 h0S
  exact ⟨ρ, hρ, hhead.mono hball⟩

/-- The tail series is the high Taylor coefficients of the charge polynomial. -/
private theorem fastChargeTailSeries_eq_deriv
    (Ddeg Q degree : ℕ) (Dv LDv q s H : ℂ) (pt : MixedCoefficientPoint S) :
    fastChargeTailSeries Ddeg Q degree Dv LDv q s H pt =
      ∑ k ∈ Finset.range (Q - (Ddeg + 1)),
        iteratedDeriv (k + (Ddeg + 1))
          (fun t : ℂ => fastFullChargeTerm S Q degree Dv LDv q (t * H) pt) 0 /
          ((k + (Ddeg + 1)).factorial : ℂ) * s ^ k := by
  let pref : ℂ := if degree = 0 then 1 else q
  let inner : ℕ → ℂ := fun i => fastChargeInner S degree i Dv LDv pt
  have htail : fastChargeTailSeries Ddeg Q degree Dv LDv q s H pt =
      pref * ∑ i ∈ Finset.Ico (Ddeg + 1) Q,
        (s ^ (i - (Ddeg + 1)) * H ^ i) * inner i := by
    simp [fastChargeTailSeries, pref, inner]
  rw [htail, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hsub : (Ddeg + 1) + k - (Ddeg + 1) = k := Nat.add_sub_cancel_left (Ddeg + 1) k
  rw [hsub]
  have hadd : (Ddeg + 1) + k = k + (Ddeg + 1) := Nat.add_comm (Ddeg + 1) k
  rw [hadd]
  have hn : k + (Ddeg + 1) < Q := by
    have hklt : k < Q - (Ddeg + 1) := Finset.mem_range.mp hk
    omega
  rw [fastFullChargeTerm_iteratedDeriv, if_pos hn]
  have hpref : pref = (if degree = 0 then (1 : ℂ) else q) := rfl
  have hinner : fastChargeInner S degree (k + (Ddeg + 1)) Dv LDv pt =
      inner (k + (Ddeg + 1)) := rfl
  rw [← hpref, hinner]
  have hfac : ((k + (Ddeg + 1)).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (k + (Ddeg + 1))
  calc
      pref * (s ^ k * H ^ (k + (Ddeg + 1)) * inner (k + (Ddeg + 1)))
        = ((k + (Ddeg + 1)).factorial : ℂ) *
            (pref * (H ^ (k + (Ddeg + 1)) * inner (k + (Ddeg + 1)))) /
            ((k + (Ddeg + 1)).factorial : ℂ) * s ^ k := by
          field_simp [hfac]

/-- The retirement tail is the high Taylor jet in the inverse slot. -/
private theorem fastRetirementTail_eq_deriv {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (ε ε' ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (Ddeg : ℕ) :
    fastRetirementTail g Φ ε' ν p y hν Ddeg v =
      ∑ k ∈ Finset.range (fastGevreyDegree ε' p - (Ddeg + 1)),
        iteratedDeriv (k + (Ddeg + 1)) (fun t : ℂ =>
          fastValueShift g (fastChartData A) Φ ε ε' ν true p
            (Function.update y.1 (fastPoleRatio g (fastExtension D)).inverseSlot t, y.2) v) 0 /
          ((k + (Ddeg + 1)).factorial : ℂ) *
            (y.1 (fastPoleRatio g (fastExtension D)).inverseSlot) ^ k := by
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  let z := fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1
  let s := y.1 i0
  let H := fastPoleQuotient g z y.2
  let Q := fastGevreyDegree ε' p
  let pt := fastCoefficientPoint (fastChartData A) y.2 + v.2
  let Dv := fastSlotAt g z .shift trivial
  let LDv := fastLDValue g z
  let q := fastSlotAt g z .charge trivial
  have htail : fastRetirementTail g Φ ε' ν p y hν Ddeg v =
      fastChargeTailSeries Ddeg Q hν.choose Dv LDv q s H pt := by
    simp [fastRetirementTail, i0, z, s, H, Q, pt, Dv, LDv, q]
  rw [htail, fastChargeTailSeries_eq_deriv]
  refine Finset.sum_congr rfl fun k _hk => ?_
  apply congrArg (fun w : ℂ => w / ((k + (Ddeg + 1)).factorial : ℂ) * s ^ k)
  apply congrArg (fun f : ℂ → ℂ => iteratedDeriv (k + (Ddeg + 1)) f 0)
  funext t
  let zt := fastSlotShift g (fastOmega S : ℝ) ν v.1 (Function.update y.1 i0 t)
  have hzt : zt = Function.update z i0 t :=
    fastSlotShift_update_inverse g (fastOmega S : ℝ) ν v.1 y.1 t
  have hDv : fastSlotAt g zt .shift trivial = Dv := by
    rw [hzt]
    exact fastSlotAt_update_inverse g z t .shift (by trivial) (by intro h; cases h)
  have hq : fastSlotAt g zt .charge trivial = q := by
    rw [hzt]
    exact fastSlotAt_update_inverse g z t .charge (by trivial) (by intro h; cases h)
  have hLD : fastLDValue g zt = LDv := by
    rw [hzt]
    exact fastLDValue_update_inverse g z t
  have hH : fastPoleQuotient g zt y.2 = H := by
    rw [hzt]
    exact fastPoleQuotient_update_inverse g z y.2 t
  have hbase := fastBaseValueAt_true_eq g Φ ε ε' ν p (zt, y.2) pt hν
  unfold fastValueShift
  rw [hbase]
  have hquot := fastPoleRatio_inv_eq_slot_quotient g (zt, y.2)
  have hfst : (zt, y.2).1 = zt := rfl
  have hsnd : (zt, y.2).2 = y.2 := rfl
  rw [hfst, hsnd] at hquot
  have ht0 : zt i0 = t := by
    rw [hzt]
    exact Function.update_self i0 t z
  rw [ht0, hH] at hquot
  rw [hquot, hDv, hLD, hq]

set_option maxHeartbeats 8000000 in
/-- Derivatives in the inverse slot, at zero, are holomorphic in the shift on one ball. -/
private theorem fast_inverse_slice_deriv_ball {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hy : y ∈ fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
      κ.parameter ν true p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ n : ℕ,
      AnalyticOnNhd ℂ
        (fun v : (ℂ × ℂ) × MixedCoefficientPoint S =>
          iteratedDeriv n (fun t : ℂ =>
            fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
              (Function.update y.1 (fastPoleRatio g (fastExtension D)).inverseSlot t, y.2)
              v) 0)
        (Metric.ball 0 ρ) := by
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  have hi0 : i0 = (fastPoleRatio g (fastExtension D)).inverseSlot := rfl
  let Shift := (ℂ × ℂ) × MixedCoefficientPoint S
  let Dom := ℂ × Shift
  let Q := ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × Shift
  let W := fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
    κ.parameter ν true p
  let emb : Dom → Q := fun r => ((Function.update y.1 i0 r.1, y.2), r.2)
  have hemb : AnalyticOnNhd ℂ emb Set.univ := by
    intro r _
    have hupd : AnalyticAt ℂ (fun s : Dom => Function.update y.1 i0 s.1) r := by
      rw [analyticAt_pi_iff]
      intro t
      by_cases ht : t = i0
      · have hfun : (fun s : Dom => Function.update y.1 i0 s.1 t) = fun s => s.1 := by
          funext s
          rw [ht]
          exact Function.update_self i0 s.1 y.1
        rw [hfun]
        exact analyticAt_fst
      · have hfun : (fun s : Dom => Function.update y.1 i0 s.1 t) = fun _ => y.1 t := by
          funext s
          exact Function.update_of_ne ht s.1 y.1
        rw [hfun]
        exact analyticAt_const
    exact (hupd.prod (analyticAt_const (v := y.2))).prod analyticAt_snd
  let V : Set Q := {q | q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
    ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2),
      fastCoefficientPoint (fastChartData A) q.1.2 + q.2.2) ∈ W}
  have hjoint := analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
    (fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
      κ.parameter ν true p)
    (fastBaseValueAt_true_analytic_joint g Φ κ ν p (fastConstants_endpoint_analytic κ))
  have hVopen : IsOpen V := by
    simpa [V, W, Shift] using hjoint.1
  have hshift : AnalyticOnNhd ℂ
      (fun q : Q => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p q.1 q.2) V := by
    simpa [V, W, Shift] using hjoint.2
  let U0 : Set Dom := emb ⁻¹' V
  have hU0 : IsOpen U0 := hVopen.preimage hemb.continuous
  let F : Dom → ℂ := fun r =>
    fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p (emb r).1 (emb r).2
  have hF : AnalyticOnNhd ℂ F U0 := by
    have hcomp := hshift.comp (hemb.mono (Set.subset_univ U0)) (fun _ hp => hp)
    refine hcomp.congr hU0 ?_
    intro r _
    rfl
  have hzero : ((0 : ℂ), (0 : Shift)) ∈ U0 := by
    change emb (0, (0 : Shift)) ∈ V
    simp only [V, Set.mem_setOf_eq]
    have hy0 := hy
    obtain ⟨hord, -, -, -, -, -, -, -⟩ := hy0
    refine ⟨?_, ?_⟩
    · simpa [emb] using hord
    · have hmem := fast_zeroInverse_mem_jointWideRoom g Φ κ ν p hy
      rw [← hi0] at hmem
      have hclock : ((0 : Shift)).1 = (0 : ℂ × ℂ) := rfl
      have hrest : ((0 : Shift)).2 = (0 : MixedCoefficientPoint S) := rfl
      have hsh := fastSlotShift_zero g (fastOmega S : ℝ) ν (Function.update y.1 i0 (0 : ℂ))
      dsimp only [emb]
      rw [hclock, hrest, hsh, add_zero]
      exact hmem
  let S0 : Set Shift := {v | ((0 : ℂ), v) ∈ U0}
  have hS0 : IsOpen S0 :=
    hU0.preimage (continuous_const.prodMk continuous_id)
  have h0S : (0 : Shift) ∈ S0 := hzero
  have hderiv (n : ℕ) : AnalyticOnNhd ℂ
      (fun v : Shift => iteratedDeriv n (fun t : ℂ => F (t, v)) (0 : ℂ)) S0 := by
    have hincl : AnalyticOnNhd ℂ (fun v : Shift => ((0 : ℂ), v)) S0 :=
      fun _ _ => (analyticAt_const (v := (0 : ℂ))).prod analyticAt_id
    have hcomp :=
      (analyticOnNhd_param_iteratedDeriv hU0 hF n).comp hincl (fun _ hv => hv)
    refine hcomp.congr hS0 ?_
    intro v _
    rfl
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hS0 0 h0S
  refine ⟨ρ, hρ, fun n => ?_⟩
  have hA := (hderiv n).mono hball
  have hfun : (fun v : Shift => iteratedDeriv n (fun t : ℂ => F (t, v)) (0 : ℂ)) =
      fun v : Shift => iteratedDeriv n (fun t : ℂ =>
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
          (Function.update y.1 i0 t, y.2) v) 0 := by
    funext v
    have hslice : (fun t : ℂ => F (t, v)) =
        fun t : ℂ => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
          (Function.update y.1 i0 t, y.2) v := by
      funext t
      rfl
    rw [hslice]
  rw [hfun] at hA
  rw [hi0] at hA
  exact hA

/-- The fixed-degree tail is holomorphic on a ball of shifts about zero.
Source: `08-mixed.tex:1130–1135`. -/
private theorem fastRetirementTail_analytic {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (Ddeg : ℕ)
    (hy : y ∈ fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
      κ.parameter ν true p) :
    ∃ ρ : ℝ, 0 < ρ ∧
      AnalyticOnNhd ℂ (fastRetirementTail g Φ κ.gevrey ν p y hν Ddeg) (Metric.ball 0 ρ) := by
  obtain ⟨ρ, hρ, hderiv⟩ := fast_inverse_slice_deriv_ball g Φ κ ν p y hy
  let slot := (fastPoleRatio g (fastExtension D)).inverseSlot
  have hslot : slot = (fastPoleRatio g (fastExtension D)).inverseSlot := rfl
  have hpoly : AnalyticOnNhd ℂ (fun v : (ℂ × ℂ) × MixedCoefficientPoint S =>
      ∑ k ∈ Finset.range (fastGevreyDegree κ.gevrey p - (Ddeg + 1)),
        iteratedDeriv (k + (Ddeg + 1)) (fun t : ℂ =>
          fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
            (Function.update y.1 slot t, y.2) v) 0 /
          ((k + (Ddeg + 1)).factorial : ℂ) * (y.1 slot) ^ k) (Metric.ball 0 ρ) := by
    let term : ℕ → ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ := fun k v =>
      iteratedDeriv (k + (Ddeg + 1)) (fun t : ℂ =>
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
          (Function.update y.1 slot t, y.2) v) 0 /
        ((k + (Ddeg + 1)).factorial : ℂ) * (y.1 slot) ^ k
    have hsumFun : AnalyticOnNhd ℂ
        (∑ k ∈ Finset.range (fastGevreyDegree κ.gevrey p - (Ddeg + 1)), term k)
        (Metric.ball 0 ρ) := by
      refine Finset.analyticOnNhd_sum
        (Finset.range (fastGevreyDegree κ.gevrey p - (Ddeg + 1))) ?_
      intro k _
      have hslice := hderiv (k + (Ddeg + 1))
      rw [← hslot] at hslice
      have hmul :=
        (analyticOnNhd_const
          (v := (y.1 slot) ^ k / ((k + (Ddeg + 1)).factorial : ℂ)) :
          AnalyticOnNhd ℂ
            (fun _ : (ℂ × ℂ) × MixedCoefficientPoint S =>
              (y.1 slot) ^ k / ((k + (Ddeg + 1)).factorial : ℂ)) (Metric.ball 0 ρ)).mul
          hslice
      refine hmul.congr Metric.isOpen_ball ?_
      intro v _
      simp only [term]
      have hfac : ((k + (Ddeg + 1)).factorial : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (k + (Ddeg + 1))
      field_simp [hfac]
    refine hsumFun.congr Metric.isOpen_ball ?_
    intro v _
    rw [Finset.sum_apply]
  have htail : AnalyticOnNhd ℂ (fastRetirementTail g Φ κ.gevrey ν p y hν Ddeg)
      (Metric.ball 0 ρ) := by
    refine hpoly.congr Metric.isOpen_ball ?_
    intro v _
    have hEq := (fastRetirementTail_eq_deriv g Φ κ.cutoff κ.gevrey ν p y v hν Ddeg).symm
    rw [← hslot] at hEq
    change ∑ k ∈ Finset.range (fastGevreyDegree κ.gevrey p - (Ddeg + 1)),
        iteratedDeriv (k + (Ddeg + 1)) (fun t : ℂ =>
          fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
            (Function.update y.1 slot t, y.2) v) 0 /
          ((k + (Ddeg + 1)).factorial : ℂ) * (y.1 slot) ^ k =
      fastRetirementTail g Φ κ.gevrey ν p y hν Ddeg v
    exact hEq
  exact ⟨ρ, hρ, htail⟩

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

set_option maxHeartbeats 8000000 in
/-- The word jet of the fixed-degree retirement head is bounded independently of the bin on the
`7/4` slot polydisc. A small clock shift stays inside the doubled rooms, and the truncated charge
term does not use the bin-dependent Gevrey ratio. Source: `08-mixed.tex:1073–1137,1130–1135`. -/
private theorem fastRetirementHead_jet_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (Ddeg : ℕ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (p : ℤ)
      (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n),
      y.2 ∈ (fastChartData A).ordinaryDomain →
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ ≤ 7 / 4 * κ.amplitude →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ < 7 / 4 * κ.state →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 - complexify S.parameterCenter‖ <
        7 / 4 * κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 7 / 4 * κ.slot) →
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ →
      ‖mixedOutputJet C (fastRetirementHead g Φ κ.gevrey ν p y hν Ddeg) word 0‖ ≤ M₀ := by
  obtain ⟨Mcharge, hMcharge, hcharge⟩ := fastFullChargeTerm_bounded_degree g Φ κ ν Ddeg
  obtain ⟨K₀, hK₀, hjet⟩ := norm_mixedOutputJet_le C word
  let B : ℝ := max |fastChargeWeight ν| |(fastOmega S : ℝ)|
  let ρs : ℝ := min (1 / 64) (Real.log (9 / 8) / (B + 1))
  let ρ : ℝ := min ρs (min (κ.amplitude / 8) (min (κ.state / 4) (κ.parameter / 4)))
  have hlog : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
  have hρs : 0 < ρs := lt_min (by norm_num) (div_pos hlog (by positivity))
  have hρ : 0 < ρ := by
    change 0 < min ρs (min (κ.amplitude / 8) (min (κ.state / 4) (κ.parameter / 4)))
    exact lt_min hρs (lt_min (div_pos κ.amplitude_pos (by norm_num))
      (lt_min (div_pos κ.state_pos (by norm_num)) (div_pos κ.parameter_pos (by norm_num))))
  have hρs' : ρ ≤ ρs := min_le_left _ _
  have hρamp : ρ ≤ κ.amplitude / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hρstate : ρ ≤ κ.state / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρparam : ρ ≤ κ.parameter / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρsmall : ρ ≤ 1 / 64 := hρs'.trans (min_le_left _ _)
  have hρlog : ρ ≤ Real.log (9 / 8) / (B + 1) := hρs'.trans (min_le_right _ _)
  have hBρ : B * ρ ≤ Real.log (9 / 8) := by
    have h' : ρ * (B + 1) ≤ Real.log (9 / 8) := (le_div_iff₀ (by positivity)).mp hρlog
    calc B * ρ ≤ (B + 1) * ρ := by nlinarith
      _ = ρ * (B + 1) := by ring
      _ ≤ Real.log (9 / 8) := h'
  have hExp : Real.exp (B * ρ) ≤ 9 / 8 := by
    calc Real.exp (B * ρ) ≤ Real.exp (Real.log (9 / 8)) := Real.exp_le_exp.mpr hBρ
      _ = 9 / 8 := Real.exp_log (by norm_num)
  have hfactor : (1 + ρ) * Real.exp (B * ρ) < 8 / 7 := by
    calc (1 + ρ) * Real.exp (B * ρ) ≤ (1 + (1 / 64 : ℝ)) * (9 / 8) := by
          gcongr
      _ < 8 / 7 := by norm_num
  refine ⟨K₀ * Mcharge / ρ ^ word.length, by positivity, ?_⟩
  intro p y hOrd hAmp hState hParam hSlots hFloor
  let Shift := (ℂ × ℂ) × MixedCoefficientPoint S
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  let U := fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
    κ.parameter ν true p
  let V := {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × Shift |
    q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
      ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2),
        fastCoefficientPoint (fastChartData A) q.1.2 + q.2.2) ∈ U}
  have hU : IsOpen U :=
    fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
      κ.parameter ν true p
  have hF : AnalyticOnNhd ℂ
      (fun q => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p q.1 q.2) U := by
    simpa [U] using fastBaseValueAt_analytic_joint g Φ κ ν true p
  have hshift := analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p hU hF
  have hV : IsOpen V ∧ AnalyticOnNhd ℂ
      (fun q => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p q.1 q.2) V := by
    simpa [V, U] using hshift
  have hShiftBound (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
      (hz : ∀ t, ‖z t‖ ≤ 7 / 4 * κ.slot) (v : Shift) (hv : ‖v‖ < ρ) :
      (∀ t, ‖fastSlotShift g (fastOmega S : ℝ) ν v.1 z t‖ < 2 * κ.slot) ∧
        ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2 + v.2)‖ ≤ 2 * κ.amplitude ∧
        ‖(fastCoefficientPoint (fastChartData A) y.2 + v.2).2.2.1‖ < 2 * κ.state ∧
        ‖(fastCoefficientPoint (fastChartData A) y.2 + v.2).2.2.2 -
            complexify S.parameterCenter‖ < 2 * κ.parameter ∧
        ((fastSlotShift g (fastOmega S : ℝ) ν v.1 z, y.2),
          fastCoefficientPoint (fastChartData A) y.2 + v.2) ∈ U := by
    have hvclock : ∀ c : Fin 2, ‖fastClockShift v.1 c‖ ≤ ρ := by
      intro c
      unfold fastClockShift
      split_ifs with hc
      · exact (norm_fst_le v.1).trans ((norm_fst_le v).trans hv.le)
      · exact (norm_snd_le v.1).trans ((norm_fst_le v).trans hv.le)
    let z' := fastSlotShift g (fastOmega S : ℝ) ν v.1 z
    let pt := fastCoefficientPoint (fastChartData A) y.2
    let pt' := pt + v.2
    have hSlots' : ∀ t, ‖z' t‖ < 2 * κ.slot := by
      intro t
      simpa [z'] using fast_slotShift_norm_lt_two g κ ν ρ B hρ.le
        (by simp [B]) (by simp [B]) hfactor z hz v.1 hvclock t
    have hAmpPert : ‖fastAmplitudes pt'‖ ≤ ‖fastAmplitudes pt‖ + ρ := by
      calc ‖fastAmplitudes pt'‖ = ‖fastAmplitudes pt + fastAmplitudes v.2‖ := by
            simp only [pt', fast_amplitudes_add]
        _ ≤ ‖fastAmplitudes pt‖ + ‖fastAmplitudes v.2‖ := norm_add_le _ _
        _ ≤ ‖fastAmplitudes pt‖ + ‖v.2‖ := add_le_add_right (fast_amplitudes_norm_le _) _
        _ ≤ ‖fastAmplitudes pt‖ + ρ := add_le_add_right ((norm_snd_le v).trans hv.le) _
    have hAmp' : ‖fastAmplitudes pt'‖ < 2 * κ.amplitude := by
      calc ‖fastAmplitudes pt'‖ ≤ 7 / 4 * κ.amplitude + ρ := hAmpPert.trans (add_le_add_left hAmp ρ)
        _ ≤ 7 / 4 * κ.amplitude + κ.amplitude / 8 := add_le_add_right hρamp _
        _ < 2 * κ.amplitude := by nlinarith [κ.amplitude_pos]
    have hstatePert : ‖v.2.2.2.1‖ ≤ ρ := by
      calc ‖v.2.2.2.1‖ ≤ ‖v.2.2.2‖ := norm_fst_le _
        _ ≤ ‖v.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2‖ := norm_snd_le _
        _ ≤ ‖v‖ := norm_snd_le v
        _ ≤ ρ := hv.le
    have hstate' : ‖pt'.2.2.1‖ < 2 * κ.state := by
      have hstateTriangle : ‖pt'.2.2.1‖ ≤ ‖pt.2.2.1‖ + ‖v.2.2.2.1‖ := by
        simpa [pt'] using (norm_add_le pt.2.2.1 v.2.2.2.1)
      calc ‖pt'.2.2.1‖ ≤ ‖pt.2.2.1‖ + ‖v.2.2.2.1‖ := hstateTriangle
        _ < 7 / 4 * κ.state + ρ := add_lt_add_of_lt_of_le hState hstatePert
        _ ≤ 2 * κ.state := by nlinarith [hρstate]
    have hparamPert : ‖v.2.2.2.2‖ ≤ ρ := by
      calc ‖v.2.2.2.2‖ ≤ ‖v.2.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2‖ := norm_snd_le _
        _ ≤ ‖v‖ := norm_snd_le v
        _ ≤ ρ := hv.le
    have hparam' : ‖pt'.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter := by
      have hsplit : pt'.2.2.2 - complexify S.parameterCenter =
          (pt.2.2.2 - complexify S.parameterCenter) + (v.2).2.2.2 := by
        change (pt.2.2.2 + (v.2).2.2.2) - complexify S.parameterCenter = _
        abel
      rw [hsplit]
      calc ‖(pt.2.2.2 - complexify S.parameterCenter) + v.2.2.2.2‖ ≤
            ‖pt.2.2.2 - complexify S.parameterCenter‖ + ‖v.2.2.2.2‖ := norm_add_le _ _
        _ < 7 / 4 * κ.parameter + ρ := add_lt_add_of_lt_of_le hParam hparamPert
        _ ≤ 2 * κ.parameter := by nlinarith [hρparam]
    let Qratio := fastPoleRatio g (fastExtension D)
    have hN' : ‖∑ t, Qratio.numerator t y.2 * z' t‖ ≤ 1 / 4 := by
      exact (fastPoleRatio_corrections_small g Φ κ (fastExtension D) z'
        (fun t => (hSlots' t).le) y.2).1
    have hunit : Qratio.unit y.2 ≠ 0 := by
      have hFloor' : 2048 * κ.cutoff < ‖Qratio.unit y.2‖ := by
        simpa [Qratio, fastPoleRatio] using hFloor
      intro hzero
      rw [hzero, norm_zero] at hFloor'
      have := κ.cutoff_pos
      nlinarith
    have hfactorNonzero : (1 : ℂ) + ∑ t, Qratio.numerator t y.2 * z' t ≠ 0 := by
      intro hzero
      have hsum : ∑ t, Qratio.numerator t y.2 * z' t = -1 := by
        linear_combination hzero
      have hnorm := hN'
      rw [hsum, norm_neg, norm_one] at hnorm
      norm_num at hnorm
    have hjoint : ((z', y.2), pt') ∈ U := by
      refine ⟨hOrd, hAmp', hstate', hparam', hSlots', ?_, ?_, hFloor⟩
      · simpa [Qratio, fastPoleRatio] using mul_ne_zero hunit hfactorNonzero
      · intro hfalse
        cases hfalse
    exact ⟨hSlots', hAmp'.le, hstate', hparam', by simpa [z', pt'] using hjoint⟩
  let f : Shift → ℂ := fun v => fastRetirementHead g Φ κ.gevrey ν p y hν Ddeg v
  let Uslice : Set (ℂ × Shift) := {p | ‖p.1‖ < κ.slot ∧ p.2 ∈ Metric.ball 0 ρ}
  have hUslice : IsOpen Uslice := by
    have h1 : IsOpen {p : ℂ × Shift | p.1 ∈ Metric.ball (0 : ℂ) κ.slot} :=
      Metric.isOpen_ball.preimage continuous_fst
    have h2 : IsOpen {p : ℂ × Shift | p.2 ∈ Metric.ball (0 : Shift) ρ} :=
      Metric.isOpen_ball.preimage continuous_snd
    have hEq : Uslice = {p : ℂ × Shift | p.1 ∈ Metric.ball (0 : ℂ) κ.slot} ∩
        {p : ℂ × Shift | p.2 ∈ Metric.ball (0 : Shift) ρ} := by
      ext p
      simp [Uslice, Metric.mem_ball, dist_zero_right]
    rw [hEq]
    exact h1.inter h2
  have hSliceAn : AnalyticOnNhd ℂ
      (fun q : ℂ × Shift =>
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
          (Function.update y.1 i0 q.1, y.2) q.2) Uslice := by
    let emb : ℂ × Shift →
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × Shift :=
      fun r => ((Function.update y.1 i0 r.1, y.2), r.2)
    have hemb : AnalyticOnNhd ℂ emb Set.univ := by
      intro q _hq
      have hupd : AnalyticAt ℂ (fun r : ℂ × Shift => Function.update y.1 i0 r.1) q := by
        rw [analyticAt_pi_iff]
        intro s
        by_cases hs : s = i0
        · have hfun : (fun r : ℂ × Shift => Function.update y.1 i0 r.1 s) = fun r => r.1 := by
            funext r
            rw [hs]
            exact Function.update_self i0 r.1 y.1
          rw [hfun]
          exact analyticAt_fst
        · have hfun : (fun r : ℂ × Shift => Function.update y.1 i0 r.1 s) = fun _ => y.1 s := by
            funext r
            exact Function.update_of_ne hs r.1 y.1
          rw [hfun]
          exact analyticAt_const
      exact (hupd.prod (analyticAt_const (v := y.2))).prod analyticAt_snd
    have hmaps : Set.MapsTo emb Uslice V := by
      intro q hq
      have ht : ‖q.1‖ < κ.slot := hq.1
      have hv : q.2 ∈ Metric.ball (0 : Shift) ρ := hq.2
      have hvn : ‖q.2‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hv
      let zupd := Function.update y.1 i0 q.1
      have hzupd : ∀ s, ‖zupd s‖ ≤ 7 / 4 * κ.slot := by
        intro s
        by_cases hs : s = i0
        · have h74 : κ.slot ≤ 7 / 4 * κ.slot := by nlinarith [κ.slot_pos]
          have hle : ‖q.1‖ ≤ 7 / 4 * κ.slot := le_trans ht.le h74
          simpa [zupd, hs, Function.update_self] using hle
        · simpa [zupd, Function.update_of_ne hs] using hSlots s
      have hbnd := hShiftBound zupd hzupd q.2 hvn
      refine ⟨hOrd, ?_⟩
      simpa [emb, zupd, V] using hbnd.2.2.2.2
    have hcomp := hV.2.comp (hemb.mono (Set.subset_univ Uslice)) hmaps
    refine hcomp.congr hUslice ?_
    intro q _
    rfl
  have hderiv (n : ℕ) : AnalyticOnNhd ℂ
      (fun v : Shift => iteratedDeriv n (fun t : ℂ =>
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
          (Function.update y.1 i0 t, y.2) v) 0) (Metric.ball 0 ρ) := by
    have hparam := analyticOnNhd_param_iteratedDeriv hUslice hSliceAn n
    have hincl : AnalyticOnNhd ℂ (fun v : Shift => ((0 : ℂ), v)) (Metric.ball 0 ρ) :=
      fun _ _ => (analyticAt_const (v := (0 : ℂ))).prod analyticAt_id
    have h0mem : ∀ v ∈ Metric.ball (0 : Shift) ρ, ((0 : ℂ), v) ∈ Uslice := by
      intro v hv
      refine ⟨?_, hv⟩
      simpa [Metric.mem_ball, dist_zero_right] using κ.slot_pos
    have hcomp := hparam.comp hincl h0mem
    refine hcomp.congr Metric.isOpen_ball ?_
    intro v _
    rfl
  have hpoly : AnalyticOnNhd ℂ (fun v : Shift =>
      ∑ n ∈ Finset.range (min (fastGevreyDegree κ.gevrey p) (Ddeg + 1)),
        iteratedDeriv n (fun t : ℂ =>
          fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
            (Function.update y.1 i0 t, y.2) v) 0 / (n.factorial : ℂ) *
          (y.1 i0) ^ n) (Metric.ball 0 ρ) := by
    let K := min (fastGevreyDegree κ.gevrey p) (Ddeg + 1)
    let term : ℕ → Shift → ℂ := fun n v =>
      iteratedDeriv n (fun t : ℂ =>
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
          (Function.update y.1 i0 t, y.2) v) 0 / (n.factorial : ℂ) * (y.1 i0) ^ n
    have hsumFun : AnalyticOnNhd ℂ (∑ n ∈ Finset.range K, term n) (Metric.ball 0 ρ) := by
      refine Finset.analyticOnNhd_sum (Finset.range K) ?_
      intro n _
      have hmul :=
        (analyticOnNhd_const (v := (y.1 i0) ^ n / (n.factorial : ℂ)) :
          AnalyticOnNhd ℂ (fun _ : Shift => (y.1 i0) ^ n / (n.factorial : ℂ))
            (Metric.ball 0 ρ)).mul (hderiv n)
      refine hmul.congr Metric.isOpen_ball ?_
      intro v _
      simp only [term]
      have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp [hfac]
    refine hsumFun.congr Metric.isOpen_ball ?_
    intro v _
    rw [Finset.sum_apply]
  have hheadAn : AnalyticOnNhd ℂ f (Metric.ball 0 ρ) := by
    refine hpoly.congr Metric.isOpen_ball ?_
    intro v _
    have hEq := (fastRetirementHead_eq_taylor g Φ κ.cutoff κ.gevrey ν p y v hν Ddeg).symm
    change ∑ n ∈ Finset.range (min (fastGevreyDegree κ.gevrey p) (Ddeg + 1)),
        iteratedDeriv n (fun t : ℂ =>
          fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
            (Function.update y.1 i0 t, y.2) v) 0 / (n.factorial : ℂ) *
          (y.1 i0) ^ n = f v
    simpa [f, i0] using hEq
  have hBound : ∀ v ∈ Metric.ball (0 : Shift) ρ, ‖f v‖ ≤ Mcharge := by
    intro v hv
    have hvn : ‖v‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    rcases hShiftBound y.1 hSlots v hvn with ⟨hslot', hamp', hstate', hparam', _hmem⟩
    have hfval : f v =
        fastFullChargeTerm S (min (fastGevreyDegree κ.gevrey p) (Ddeg + 1)) hν.choose
          (fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1) .shift trivial)
          (fastLDValue g (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1))
          (fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1) .charge trivial)
          (((fastPoleRatio g (fastExtension D)).value
            (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1, y.2))⁻¹)
          (fastCoefficientPoint (fastChartData A) y.2 + v.2) := by
      simp [f, fastRetirementHead]
    rw [hfval]
    exact hcharge (min (fastGevreyDegree κ.gevrey p) (Ddeg + 1))
      (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1, y.2)
      (fastCoefficientPoint (fastChartData A) y.2 + v.2)
      (min_le_right _ _) hamp' hstate' hparam' (fun t => (hslot' t).le) hFloor hν
  have hjetBound := hjet f ρ Mcharge hρ hheadAn hBound
  simpa [f] using hjetBound

set_option maxHeartbeats 8000000 in
/-- The word jet of the fixed-degree retirement head is holomorphic on the open seven-fourths
slot room. The head is the inverse-slot Taylor polynomial of the shifted value, and that
polynomial stays inside the doubled joint room. Source: `08-mixed.tex:1073–1137,1130–1135`. -/
private theorem fastRetirementHead_chart_analytic {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (p : ℤ) (Ddeg : ℕ) :
    AnalyticOnNhd ℂ
      (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        mixedOutputJet C (fastRetirementHead g Φ κ.gevrey ν p y hν Ddeg) word 0)
      (fastPresWideRoom g (fastChartData A) Φ κ.cutoff
        (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter)
        ν true p) := by
  let B : ℝ := max |fastChargeWeight ν| |(fastOmega S : ℝ)|
  let ρs : ℝ := min (1 / 64) (Real.log (9 / 8) / (B + 1))
  let ρ : ℝ := min ρs (min (κ.amplitude / 8) (min (κ.state / 4) (κ.parameter / 4)))
  have hlog : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
  have hρs : 0 < ρs := lt_min (by norm_num) (div_pos hlog (by positivity))
  have hρ : 0 < ρ := by
    change 0 < min ρs (min (κ.amplitude / 8) (min (κ.state / 4) (κ.parameter / 4)))
    exact lt_min hρs (lt_min (div_pos κ.amplitude_pos (by norm_num))
      (lt_min (div_pos κ.state_pos (by norm_num)) (div_pos κ.parameter_pos (by norm_num))))
  have hρs' : ρ ≤ ρs := min_le_left _ _
  have hρamp : ρ ≤ κ.amplitude / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hρstate : ρ ≤ κ.state / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρparam : ρ ≤ κ.parameter / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρsmall : ρ ≤ 1 / 64 := hρs'.trans (min_le_left _ _)
  have hρlog : ρ ≤ Real.log (9 / 8) / (B + 1) := hρs'.trans (min_le_right _ _)
  have hBρ : B * ρ ≤ Real.log (9 / 8) := by
    have h' : ρ * (B + 1) ≤ Real.log (9 / 8) := (le_div_iff₀ (by positivity)).mp hρlog
    calc B * ρ ≤ (B + 1) * ρ := by nlinarith
      _ = ρ * (B + 1) := by ring
      _ ≤ Real.log (9 / 8) := h'
  have hExp : Real.exp (B * ρ) ≤ 9 / 8 := by
    calc Real.exp (B * ρ) ≤ Real.exp (Real.log (9 / 8)) := Real.exp_le_exp.mpr hBρ
      _ = 9 / 8 := Real.exp_log (by norm_num)
  have hfactor : (1 + ρ) * Real.exp (B * ρ) < 8 / 7 := by
    calc (1 + ρ) * Real.exp (B * ρ) ≤ (1 + (1 / 64 : ℝ)) * (9 / 8) := by
          gcongr
      _ < 8 / 7 := by norm_num
  let Chart := (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n
  let Shift := (ℂ × ℂ) × MixedCoefficientPoint S
  let Param := Chart × Shift
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  let W74 := fastPresWideRoom g (fastChartData A) Φ κ.cutoff
    (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter)
    ν true p
  let U := fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
    κ.parameter ν true p
  let V := {q : Chart × Shift |
    q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
      ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2),
        fastCoefficientPoint (fastChartData A) q.1.2 + q.2.2) ∈ U}
  let Joint : Set Param := {q | q.1 ∈ W74 ∧ ‖q.2‖ < ρ}
  let Uslice : Set (ℂ × Param) := {r | ‖r.1‖ < κ.slot ∧ r.2.1 ∈ W74 ∧ ‖r.2.2‖ < ρ}
  have hW74 : IsOpen W74 :=
    fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff
      (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter)
      ν true p
  have hUopen : IsOpen U :=
    fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
      κ.parameter ν true p
  have hF : AnalyticOnNhd ℂ
      (fun q => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p q.1 q.2) U := by
    simpa [U] using fastBaseValueAt_analytic_joint g Φ κ ν true p
  have hshiftAn :=
    analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p hUopen hF
  have hV : IsOpen V ∧ AnalyticOnNhd ℂ
      (fun q => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p q.1 q.2) V := by
    simpa [V, U] using hshiftAn
  have hJoint : IsOpen Joint := by
    have h1 : IsOpen {q : Param | q.1 ∈ W74} := hW74.preimage continuous_fst
    have h2 : IsOpen {q : Param | q.2 ∈ Metric.ball (0 : Shift) ρ} :=
      Metric.isOpen_ball.preimage continuous_snd
    have hEq : Joint = {q : Param | q.1 ∈ W74} ∩ {q : Param | q.2 ∈ Metric.ball (0 : Shift) ρ} := by
      ext q
      simp [Joint, Metric.mem_ball, dist_zero_right]
    rw [hEq]
    exact h1.inter h2
  have hUslice : IsOpen Uslice := by
    have h1 : IsOpen {r : ℂ × Param | r.1 ∈ Metric.ball (0 : ℂ) κ.slot} :=
      Metric.isOpen_ball.preimage continuous_fst
    have h2 : IsOpen {r : ℂ × Param | r.2.1 ∈ W74} :=
      hW74.preimage (continuous_fst.comp continuous_snd)
    have h3 : IsOpen {r : ℂ × Param | r.2.2 ∈ Metric.ball (0 : Shift) ρ} :=
      Metric.isOpen_ball.preimage (continuous_snd.comp continuous_snd)
    have hEq : Uslice =
        {r : ℂ × Param | r.1 ∈ Metric.ball (0 : ℂ) κ.slot} ∩
          {r : ℂ × Param | r.2.1 ∈ W74} ∩
          {r : ℂ × Param | r.2.2 ∈ Metric.ball (0 : Shift) ρ} := by
      ext r
      simp only [Uslice, Metric.mem_ball, dist_zero_right]
      exact and_assoc.symm
    rw [hEq]
    exact (h1.inter h2).inter h3
  have hShift (y : Chart) (hy : y ∈ W74)
      (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
      (hz : ∀ t, ‖z t‖ ≤ 7 / 4 * κ.slot) (v : Shift) (hv : ‖v‖ < ρ) :
      ((fastSlotShift g (fastOmega S : ℝ) ν v.1 z, y.2),
        fastCoefficientPoint (fastChartData A) y.2 + v.2) ∈ U := by
    have hy0 := hy
    simp only [W74, fastPresWideRoom, Set.mem_setOf_eq] at hy0
    rcases hy0 with ⟨hOrd, hAmpLt, hStateLt, hParamLt, -, -, -, hFloor⟩
    have hAmp : ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ ≤
        7 / 4 * κ.amplitude := by
      have heq : 2 * (7 / 8 * κ.amplitude) = 7 / 4 * κ.amplitude := by ring
      exact hAmpLt.le.trans (le_of_eq heq)
    have hState : ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ < 7 / 4 * κ.state := by
      have heq : 2 * (7 / 8 * κ.state) = 7 / 4 * κ.state := by ring
      rw [heq] at hStateLt
      exact hStateLt
    have hParam : ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 -
        complexify S.parameterCenter‖ < 7 / 4 * κ.parameter := by
      have heq : 2 * (7 / 8 * κ.parameter) = 7 / 4 * κ.parameter := by ring
      rw [heq] at hParamLt
      exact hParamLt
    have hvclock : ∀ c : Fin 2, ‖fastClockShift v.1 c‖ ≤ ρ := by
      intro c
      unfold fastClockShift
      split_ifs with hc
      · exact (norm_fst_le v.1).trans ((norm_fst_le v).trans hv.le)
      · exact (norm_snd_le v.1).trans ((norm_fst_le v).trans hv.le)
    let z' := fastSlotShift g (fastOmega S : ℝ) ν v.1 z
    let pt := fastCoefficientPoint (fastChartData A) y.2
    let pt' := pt + v.2
    have hSlots' : ∀ t, ‖z' t‖ < 2 * κ.slot := by
      intro t
      simpa [z'] using fast_slotShift_norm_lt_two g κ ν ρ B hρ.le
        (by simp [B]) (by simp [B]) hfactor z hz v.1 hvclock t
    have hAmpPert : ‖fastAmplitudes pt'‖ ≤ ‖fastAmplitudes pt‖ + ρ := by
      calc ‖fastAmplitudes pt'‖ = ‖fastAmplitudes pt + fastAmplitudes v.2‖ := by
            simp only [pt', fast_amplitudes_add]
        _ ≤ ‖fastAmplitudes pt‖ + ‖fastAmplitudes v.2‖ := norm_add_le _ _
        _ ≤ ‖fastAmplitudes pt‖ + ‖v.2‖ := add_le_add_right (fast_amplitudes_norm_le _) _
        _ ≤ ‖fastAmplitudes pt‖ + ρ := add_le_add_right ((norm_snd_le v).trans hv.le) _
    have hAmp' : ‖fastAmplitudes pt'‖ < 2 * κ.amplitude := by
      calc ‖fastAmplitudes pt'‖ ≤ 7 / 4 * κ.amplitude + ρ := hAmpPert.trans (add_le_add_left hAmp ρ)
        _ ≤ 7 / 4 * κ.amplitude + κ.amplitude / 8 := add_le_add_right hρamp _
        _ < 2 * κ.amplitude := by nlinarith [κ.amplitude_pos]
    have hstatePert : ‖v.2.2.2.1‖ ≤ ρ := by
      calc ‖v.2.2.2.1‖ ≤ ‖v.2.2.2‖ := norm_fst_le _
        _ ≤ ‖v.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2‖ := norm_snd_le _
        _ ≤ ‖v‖ := norm_snd_le v
        _ ≤ ρ := hv.le
    have hstate' : ‖pt'.2.2.1‖ < 2 * κ.state := by
      have hstateTriangle : ‖pt'.2.2.1‖ ≤ ‖pt.2.2.1‖ + ‖v.2.2.2.1‖ := by
        simpa [pt'] using (norm_add_le pt.2.2.1 v.2.2.2.1)
      calc ‖pt'.2.2.1‖ ≤ ‖pt.2.2.1‖ + ‖v.2.2.2.1‖ := hstateTriangle
        _ < 7 / 4 * κ.state + ρ := add_lt_add_of_lt_of_le hState hstatePert
        _ ≤ 2 * κ.state := by nlinarith [hρstate]
    have hparamPert : ‖v.2.2.2.2‖ ≤ ρ := by
      calc ‖v.2.2.2.2‖ ≤ ‖v.2.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2‖ := norm_snd_le _
        _ ≤ ‖v‖ := norm_snd_le v
        _ ≤ ρ := hv.le
    have hparam' : ‖pt'.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter := by
      have hsplit : pt'.2.2.2 - complexify S.parameterCenter =
          (pt.2.2.2 - complexify S.parameterCenter) + (v.2).2.2.2 := by
        change (pt.2.2.2 + (v.2).2.2.2) - complexify S.parameterCenter = _
        abel
      rw [hsplit]
      calc ‖(pt.2.2.2 - complexify S.parameterCenter) + v.2.2.2.2‖ ≤
            ‖pt.2.2.2 - complexify S.parameterCenter‖ + ‖v.2.2.2.2‖ := norm_add_le _ _
        _ < 7 / 4 * κ.parameter + ρ := add_lt_add_of_lt_of_le hParam hparamPert
        _ ≤ 2 * κ.parameter := by nlinarith [hρparam]
    let Qratio := fastPoleRatio g (fastExtension D)
    have hN' : ‖∑ t, Qratio.numerator t y.2 * z' t‖ ≤ 1 / 4 := by
      exact (fastPoleRatio_corrections_small g Φ κ (fastExtension D) z'
        (fun t => (hSlots' t).le) y.2).1
    have hunit : Qratio.unit y.2 ≠ 0 := by
      have hFloor' : 2048 * κ.cutoff < ‖Qratio.unit y.2‖ := by
        simpa [Qratio, fastPoleRatio] using hFloor
      intro hzero
      rw [hzero, norm_zero] at hFloor'
      have := κ.cutoff_pos
      nlinarith
    have hfactorNonzero : (1 : ℂ) + ∑ t, Qratio.numerator t y.2 * z' t ≠ 0 := by
      intro hzero
      have hsum : ∑ t, Qratio.numerator t y.2 * z' t = -1 := by
        linear_combination hzero
      have hnorm := hN'
      rw [hsum, norm_neg, norm_one] at hnorm
      norm_num at hnorm
    refine ⟨hOrd, hAmp', hstate', hparam', hSlots', ?_, ?_, hFloor⟩
    · simpa [Qratio, fastPoleRatio] using mul_ne_zero hunit hfactorNonzero
    · intro hfalse
      cases hfalse
  have hSliceAn : AnalyticOnNhd ℂ
      (fun r : ℂ × Param =>
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
          (Function.update r.2.1.1 i0 r.1, r.2.1.2) r.2.2) Uslice := by
    let emb : ℂ × Param → Chart × Shift :=
      fun r => ((Function.update r.2.1.1 i0 r.1, r.2.1.2), r.2.2)
    have hemb : AnalyticOnNhd ℂ emb Set.univ := by
      intro q _hq
      have hupd : AnalyticAt ℂ (fun r : ℂ × Param => Function.update r.2.1.1 i0 r.1) q := by
        rw [analyticAt_pi_iff]
        intro s
        by_cases hs : s = i0
        · have hfun : (fun r : ℂ × Param => Function.update r.2.1.1 i0 r.1 s) = fun r => r.1 := by
            funext r
            rw [hs]
            exact Function.update_self i0 r.1 r.2.1.1
          rw [hfun]
          exact analyticAt_fst
        · have hfun : (fun r : ℂ × Param => Function.update r.2.1.1 i0 r.1 s) =
              fun r => r.2.1.1 s := by
            funext r
            exact Function.update_of_ne hs r.1 r.2.1.1
          rw [hfun]
          have hslots : AnalyticAt ℂ (fun r : ℂ × Param => r.2.1.1) q :=
            analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd)
          have hproj : AnalyticAt ℂ
              (fun z : Fin (Fintype.card (FastSlotIndex g)) → ℂ => z s) q.2.1.1 :=
            ((ContinuousLinearMap.proj s :
                (Fin (Fintype.card (FastSlotIndex g)) → ℂ) →L[ℂ] ℂ).analyticAt q.2.1.1)
          have hcomp := hproj.comp_of_eq hslots rfl
          refine hcomp.congr ?_
          refine Filter.Eventually.of_forall ?_
          intro r
          simp [Function.comp_apply, ContinuousLinearMap.proj_apply]
      have hord : AnalyticAt ℂ (fun r : ℂ × Param => r.2.1.2) q :=
        analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)
      have hsh : AnalyticAt ℂ (fun r : ℂ × Param => r.2.2) q :=
        analyticAt_snd.comp analyticAt_snd
      exact (hupd.prod hord).prod hsh
    have hmaps : Set.MapsTo emb Uslice V := by
      intro r hr
      have ht : ‖r.1‖ < κ.slot := hr.1
      have hy : r.2.1 ∈ W74 := hr.2.1
      have hvn : ‖r.2.2‖ < ρ := hr.2.2
      let zupd := Function.update r.2.1.1 i0 r.1
      have hzupd : ∀ s, ‖zupd s‖ ≤ 7 / 4 * κ.slot := by
        intro s
        by_cases hs : s = i0
        · have h74 : κ.slot ≤ 7 / 4 * κ.slot := by nlinarith [κ.slot_pos]
          have hle : ‖r.1‖ ≤ 7 / 4 * κ.slot := le_trans ht.le h74
          simpa [zupd, hs, Function.update_self] using hle
        · have hy0 := hy
          simp only [W74, fastPresWideRoom, Set.mem_setOf_eq] at hy0
          have hslotLt : ‖r.2.1.1 s‖ < 2 * (7 / 8 * κ.slot) := hy0.2.2.2.2.1 s
          have heq : 2 * (7 / 8 * κ.slot) = 7 / 4 * κ.slot := by ring
          have hle : ‖r.2.1.1 s‖ ≤ 7 / 4 * κ.slot := hslotLt.le.trans (le_of_eq heq)
          simpa [zupd, Function.update_of_ne hs] using hle
      have hmem := hShift r.2.1 hy zupd hzupd r.2.2 hvn
      have hOrd : r.2.1.2 ∈ (fastChartData A).ordinaryDomain := by
        have hy0 := hy
        simp only [W74, fastPresWideRoom, Set.mem_setOf_eq] at hy0
        exact hy0.1
      refine ⟨?_, ?_⟩
      · simpa [emb, zupd] using hOrd
      · simpa [emb, zupd, V] using hmem
    have hcomp := hV.2.comp (hemb.mono (Set.subset_univ Uslice)) hmaps
    refine hcomp.congr hUslice ?_
    intro r _
    rfl
  have hderiv (n : ℕ) : AnalyticOnNhd ℂ
      (fun q : Param => iteratedDeriv n (fun t : ℂ =>
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
          (Function.update q.1.1 i0 t, q.1.2) q.2) 0) Joint := by
    have hparam := analyticOnNhd_param_iteratedDeriv hUslice hSliceAn n
    have hincl : AnalyticOnNhd ℂ (fun q : Param => ((0 : ℂ), q)) Joint :=
      fun _ _ => (analyticAt_const (v := (0 : ℂ))).prod analyticAt_id
    have h0mem : ∀ q ∈ Joint, ((0 : ℂ), q) ∈ Uslice := by
      intro q hq
      refine ⟨?_, hq.1, hq.2⟩
      simpa [norm_zero] using κ.slot_pos
    have hcomp := hparam.comp hincl h0mem
    refine hcomp.congr hJoint ?_
    intro q _
    rfl
  have hpoly : AnalyticOnNhd ℂ (fun q : Param =>
      ∑ n ∈ Finset.range (min (fastGevreyDegree κ.gevrey p) (Ddeg + 1)),
        iteratedDeriv n (fun t : ℂ =>
          fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
            (Function.update q.1.1 i0 t, q.1.2) q.2) 0 / (n.factorial : ℂ) *
          (q.1.1 i0) ^ n) Joint := by
    let K := min (fastGevreyDegree κ.gevrey p) (Ddeg + 1)
    let term : ℕ → Param → ℂ := fun n q =>
      iteratedDeriv n (fun t : ℂ =>
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
          (Function.update q.1.1 i0 t, q.1.2) q.2) 0 / (n.factorial : ℂ) * (q.1.1 i0) ^ n
    have hsumFun : AnalyticOnNhd ℂ (∑ n ∈ Finset.range K, term n) Joint := by
      refine Finset.analyticOnNhd_sum (Finset.range K) ?_
      intro n _
      have hpow : AnalyticOnNhd ℂ
          (fun q : Param => (q.1.1 i0) ^ n / (n.factorial : ℂ)) Joint := by
        intro q _hq
        have hslots : AnalyticAt ℂ (fun r : Param => r.1.1) q :=
          analyticAt_fst.comp analyticAt_fst
        have hproj : AnalyticAt ℂ
            (fun z : Fin (Fintype.card (FastSlotIndex g)) → ℂ => z i0) q.1.1 :=
          ((ContinuousLinearMap.proj i0 :
              (Fin (Fintype.card (FastSlotIndex g)) → ℂ) →L[ℂ] ℂ).analyticAt q.1.1)
        have hcoord0 := hproj.comp_of_eq hslots rfl
        have hcoord : AnalyticAt ℂ (fun r : Param => r.1.1 i0) q := by
          refine hcoord0.congr ?_
          refine Filter.Eventually.of_forall ?_
          intro r
          simp [Function.comp_apply, ContinuousLinearMap.proj_apply]
        have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        exact (hcoord.pow n).div (analyticAt_const (v := (n.factorial : ℂ))) hfac
      have hmul := hpow.mul (hderiv n)
      refine hmul.congr hJoint ?_
      intro q _
      simp only [term]
      have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp [hfac]
    refine hsumFun.congr hJoint ?_
    intro q _
    rw [Finset.sum_apply]
  have hHead : AnalyticOnNhd ℂ
      (fun q : Param => fastRetirementHead g Φ κ.gevrey ν p q.1 hν Ddeg q.2) Joint := by
    refine hpoly.congr hJoint ?_
    intro q _
    have hEq := (fastRetirementHead_eq_taylor g Φ κ.cutoff κ.gevrey ν p q.1 q.2 hν Ddeg).symm
    have hi0 : i0 = (fastPoleRatio g (fastExtension D)).inverseSlot := rfl
    rw [← hi0] at hEq
    change ∑ n ∈ Finset.range (min (fastGevreyDegree κ.gevrey p) (Ddeg + 1)),
        iteratedDeriv n (fun t : ℂ =>
          fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
            (Function.update q.1.1 i0 t, q.1.2) q.2) 0 / (n.factorial : ℂ) *
          (q.1.1 i0) ^ n =
      fastRetirementHead g Φ κ.gevrey ν p q.1 hν Ddeg q.2
    exact hEq
  have hJet := analyticOnNhd_mixedOutputJet_param C word hJoint hHead
  have hEmbed : AnalyticOnNhd ℂ (fun y : Chart => (y, (0 : Shift))) W74 :=
    fun _ _ => analyticAt_id.prod (analyticAt_const (v := (0 : Shift)))
  have hMaps : Set.MapsTo (fun y : Chart => (y, (0 : Shift))) W74 Joint := by
    intro y hy
    refine ⟨hy, ?_⟩
    simpa [norm_zero] using hρ
  have hPull := hJet.comp hEmbed hMaps
  change AnalyticOnNhd ℂ
      (fun y : Chart => mixedOutputJet C (fastRetirementHead g Φ κ.gevrey ν p y hν Ddeg) word 0)
      W74 at hPull
  simpa [W74, Chart] using hPull

set_option maxHeartbeats 8000000 in
/-- The fixed-degree retirement head, read as a function of the chart point, has the transition bound
of a fixed polydisc. The degree truncation removes the bin-dependent Gevrey ratio, so the radius does
not shrink with the bin. Source: `08-mixed.tex:646–675,1073–1137`. -/
private theorem fastRetirementHead_extract_transition {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (hν0 : 0 ≤ ν)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (j : ℕ) (hj : j < m) (α : Space j) (cut : ℝ) (Ddeg : ℕ) :
    ∃ (Nw : ℕ) (Cst ρ M : ℝ), 0 ≤ Cst ∧ 0 ≤ M ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (p : ℤ) (terms : Finset ℝ),
        (∀ a ∈ terms, a < cut) →
        (∀ a, a < cut →
          (∃ β, (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).Matches (j + 1) hj
            (Fin.snoc α a) β) → a ∈ terms) →
        ∀ (x : ComplexSpace (n + k)) (W : ℝ), 1 ≤ W →
          (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).pointAt j x ∈
            fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
              ν true p →
          (∀ t, (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).Current j t →
            ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).argument t x‖ ≤ ρ / 4) →
          (∀ t, ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).shifted (j + 1) t x‖ ≤
            W) →
          ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).withRoomValue
              (fastPresWideRoom g (fastChartData A) Φ κ.cutoff
                (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter)
                ν true p)
              (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff
                (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter)
                ν true p)
              (fun y => mixedOutputJet C (fastRetirementHead g Φ κ.gevrey ν p y hν Ddeg) word 0)
              (fastRetirementHead_chart_analytic g Φ κ word ν hν p Ddeg)).extract j hj.le α x -
            ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).withRoomValue
                (fastPresWideRoom g (fastChartData A) Φ κ.cutoff
                  (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter)
                  ν true p)
                (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff
                  (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter)
                  ν true p)
                (fun y => mixedOutputJet C (fastRetirementHead g Φ κ.gevrey ν p y hν Ddeg) word 0)
                (fastRetirementHead_chart_analytic g Φ κ word ν hν p Ddeg)).extract (j + 1) hj
                  (Fin.snoc α a) x‖ ≤
            Cst * M * (W / ρ) ^ Nw *
              ∑ q ∈ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).droppedPairs j hj α cut
                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).transitionDegree j hj α cut),
                ‖Complex.exp (-((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).nodeExponent
                    j hj (q.1 + q.2) : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0
  obtain ⟨M₀, hM₀, hval⟩ := fastRetirementHead_jet_bound g Φ κ word ν hν Ddeg
  obtain ⟨Nw, Cst, hCst, hrooms⟩ :=
    (FlagPresentation.extract_transition_bound_deg_rooms P j hj α cut).2
  dsimp only [P] at hrooms
  let ρ : ℝ := min 1 ((3 / 4) * κ.slot)
  have hρpos : 0 < ρ := lt_min (by norm_num) (mul_pos (by norm_num) κ.slot_pos)
  have hρle : ρ ≤ 1 := min_le_left _ _
  have hρslot : ρ ≤ (3 / 4) * κ.slot := min_le_right _ _
  refine ⟨Nw, Cst, ρ, M₀, hCst, hM₀, hρpos, hρle, ?_⟩
  intro p terms htermsCut htermsCover x W hW hxRoom harg hshift
  let W74 := fastPresWideRoom g (fastChartData A) Φ κ.cutoff
    (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter) ν true p
  let head : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
    fun y => mixedOutputJet C (fastRetirementHead g Φ κ.gevrey ν p y hν Ddeg) word 0
  let narrow := fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
    κ.parameter ν true p
  have hpt := hxRoom
  simp only [narrow, fastPresRoom] at hpt
  rcases hpt with ⟨hOrd, hAmp, hState, hParam, hSlots, -, -, hFloor⟩
  have hy21 : (P.pointAt (j + 1) x).2 = (P.pointAt j x).2 := by
    simp [FlagPresentation.pointAt]
  have hcenter : ∀ t, ‖(P.pointAt (j + 1) x).1 t‖ < κ.slot := by
    intro t
    by_cases hE : P.Early (j + 1) t
    · have h0 : (P.pointAt (j + 1) x).1 t = 0 := by simp [FlagPresentation.pointAt, hE]
      simpa [h0] using κ.slot_pos
    · have hnotj : ¬ P.Early j t := fun h => hE ((P.early_succ_iff j t).mpr (Or.inl h))
      have hsame : (P.pointAt (j + 1) x).1 t = (P.pointAt j x).1 t := by
        simp [FlagPresentation.pointAt, hE, hnotj]
      simpa [hsame] using hSlots t
  have hpoly : ∀ y : (Fin P.count → ℂ) × ComplexSpace n,
      y.2 = (P.pointAt (j + 1) x).2 →
      (∀ t, ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ ≤ ρ) →
      y ∈ W74 ∧ ‖head y‖ ≤ M₀ := by
    intro y hy2 hdist
    have hsame : y.2 = (P.pointAt j x).2 := by rw [hy2, hy21]
    have hOrdY : y.2 ∈ (fastChartData A).ordinaryDomain := by simpa [hsame] using hOrd
    have hAmpY : ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ < κ.amplitude := by
      simpa [hsame] using hAmp
    have hStateY : ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ < κ.state := by
      simpa [hsame] using hState
    have hParamY : ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 -
        complexify S.parameterCenter‖ < κ.parameter := by
      simpa [hsame] using hParam
    have hFloorY : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ := by
      simpa [hsame] using hFloor
    have hslotLt : ∀ t, ‖y.1 t‖ < 7 / 4 * κ.slot := by
      intro t
      have hle : ‖y.1 t‖ ≤ ‖(P.pointAt (j + 1) x).1 t‖ + ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ := by
        have hsum : (P.pointAt (j + 1) x).1 t + (y.1 t - (P.pointAt (j + 1) x).1 t) = y.1 t := by
          ring
        have hnorm := norm_add_le ((P.pointAt (j + 1) x).1 t)
          (y.1 t - (P.pointAt (j + 1) x).1 t)
        rw [hsum] at hnorm
        exact hnorm
      calc ‖y.1 t‖ ≤ ‖(P.pointAt (j + 1) x).1 t‖ + ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ := hle
        _ < κ.slot + ρ := add_lt_add_of_lt_of_le (hcenter t) (hdist t)
        _ ≤ 7 / 4 * κ.slot := by linarith [hρslot]
    have hslot2 : ∀ t, ‖y.1 t‖ ≤ 2 * κ.slot := by
      intro t
      exact (hslotLt t).le.trans (by nlinarith [κ.slot_pos])
    have hnum : g.ratioUnit (fastExtension D) y.2 *
        (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t) ≠ 0 := by
      let Qratio := fastPoleRatio g (fastExtension D)
      have hcorr := fastPoleRatio_corrections_small g Φ κ (fastExtension D) y.1 hslot2 y.2
      have hN' : ‖∑ t, Qratio.numerator t y.2 * y.1 t‖ ≤ 1 / 4 := by
        simpa [Qratio] using hcorr.1
      have hfactor_ne : (1 : ℂ) + ∑ t, Qratio.numerator t y.2 * y.1 t ≠ 0 := by
        intro h0
        have hsum : ∑ t, Qratio.numerator t y.2 * y.1 t = -1 := by linear_combination h0
        have hnorm := hN'
        rw [hsum, norm_neg, norm_one] at hnorm
        norm_num at hnorm
      have hunit_ne : g.ratioUnit (fastExtension D) y.2 ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hFloorY
        nlinarith [κ.cutoff_pos]
      simpa [Qratio] using mul_ne_zero hunit_ne hfactor_ne
    have hyW : y ∈ W74 := by
      simp only [W74, fastPresWideRoom]
      refine ⟨hOrdY, ?_, ?_, ?_, ?_, hnum, ?_, hFloorY⟩
      · have heq : 2 * (7 / 8 * κ.amplitude) = 7 / 4 * κ.amplitude := by ring
        rw [heq]
        exact lt_trans hAmpY (by nlinarith [κ.amplitude_pos])
      · have heq : 2 * (7 / 8 * κ.state) = 7 / 4 * κ.state := by ring
        rw [heq]
        exact lt_trans hStateY (by nlinarith [κ.state_pos])
      · have heq : 2 * (7 / 8 * κ.parameter) = 7 / 4 * κ.parameter := by ring
        rw [heq]
        exact lt_trans hParamY (by nlinarith [κ.parameter_pos])
      · intro t
        have heq : 2 * (7 / 8 * κ.slot) = 7 / 4 * κ.slot := by ring
        rw [heq]
        exact hslotLt t
      · intro hs
        cases hs
    have hnorm : ‖head y‖ ≤ M₀ := by
      have hAmpLe : ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ ≤
          7 / 4 * κ.amplitude :=
        hAmpY.le.trans (by nlinarith [κ.amplitude_pos])
      have hState74 : ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ < 7 / 4 * κ.state :=
        lt_trans hStateY (by nlinarith [κ.state_pos])
      have hParam74 : ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 -
          complexify S.parameterCenter‖ < 7 / 4 * κ.parameter :=
        lt_trans hParamY (by nlinarith [κ.parameter_pos])
      exact hval p y hOrdY hAmpLe hState74 hParam74 (fun t => (hslotLt t).le) hFloorY
    exact ⟨hyW, hnorm⟩
  have hbound := hrooms W74
    (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff
      (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter) ν true p)
    head
    (fastRetirementHead_chart_analytic g Φ κ word ν hν p Ddeg)
    terms htermsCut htermsCover x M₀ ρ W
    hρpos hρle hW hpoly harg hshift
  exact hbound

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

set_option maxHeartbeats 8000000 in
/-- The word jet of the retirement tail is holomorphic on the open seven-fourths
slot room. The tail is the high inverse-slot Taylor remainder of the shifted value.
Source: `08-mixed.tex:1073–1137,1130–1135`. -/
private theorem fastRetirementTail_chart_analytic {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (p : ℤ) (Ddeg : ℕ) :
    AnalyticOnNhd ℂ
      (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        mixedOutputJet C (fastRetirementTail g Φ κ.gevrey ν p y hν Ddeg) word 0)
      (fastPresWideRoom g (fastChartData A) Φ κ.cutoff
        (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter)
        ν true p) := by
  let B : ℝ := max |fastChargeWeight ν| |(fastOmega S : ℝ)|
  let ρs : ℝ := min (1 / 64) (Real.log (9 / 8) / (B + 1))
  let ρ : ℝ := min ρs (min (κ.amplitude / 8) (min (κ.state / 4) (κ.parameter / 4)))
  have hlog : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
  have hρs : 0 < ρs := lt_min (by norm_num) (div_pos hlog (by positivity))
  have hρ : 0 < ρ := by
    change 0 < min ρs (min (κ.amplitude / 8) (min (κ.state / 4) (κ.parameter / 4)))
    exact lt_min hρs (lt_min (div_pos κ.amplitude_pos (by norm_num))
      (lt_min (div_pos κ.state_pos (by norm_num)) (div_pos κ.parameter_pos (by norm_num))))
  have hρs' : ρ ≤ ρs := min_le_left _ _
  have hρamp : ρ ≤ κ.amplitude / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hρstate : ρ ≤ κ.state / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρparam : ρ ≤ κ.parameter / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρsmall : ρ ≤ 1 / 64 := hρs'.trans (min_le_left _ _)
  have hρlog : ρ ≤ Real.log (9 / 8) / (B + 1) := hρs'.trans (min_le_right _ _)
  have hBρ : B * ρ ≤ Real.log (9 / 8) := by
    have h' : ρ * (B + 1) ≤ Real.log (9 / 8) := (le_div_iff₀ (by positivity)).mp hρlog
    calc B * ρ ≤ (B + 1) * ρ := by nlinarith
      _ = ρ * (B + 1) := by ring
      _ ≤ Real.log (9 / 8) := h'
  have hExp : Real.exp (B * ρ) ≤ 9 / 8 := by
    calc Real.exp (B * ρ) ≤ Real.exp (Real.log (9 / 8)) := Real.exp_le_exp.mpr hBρ
      _ = 9 / 8 := Real.exp_log (by norm_num)
  have hfactor : (1 + ρ) * Real.exp (B * ρ) < 8 / 7 := by
    calc (1 + ρ) * Real.exp (B * ρ) ≤ (1 + (1 / 64 : ℝ)) * (9 / 8) := by
          gcongr
      _ < 8 / 7 := by norm_num
  let Chart := (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n
  let Shift := (ℂ × ℂ) × MixedCoefficientPoint S
  let Param := Chart × Shift
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  let W74 := fastPresWideRoom g (fastChartData A) Φ κ.cutoff
    (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter)
    ν true p
  let U := fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
    κ.parameter ν true p
  let V := {q : Chart × Shift |
    q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
      ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2),
        fastCoefficientPoint (fastChartData A) q.1.2 + q.2.2) ∈ U}
  let Joint : Set Param := {q | q.1 ∈ W74 ∧ ‖q.2‖ < ρ}
  let Uslice : Set (ℂ × Param) := {r | ‖r.1‖ < κ.slot ∧ r.2.1 ∈ W74 ∧ ‖r.2.2‖ < ρ}
  have hW74 : IsOpen W74 :=
    fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff
      (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter)
      ν true p
  have hUopen : IsOpen U :=
    fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
      κ.parameter ν true p
  have hF : AnalyticOnNhd ℂ
      (fun q => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p q.1 q.2) U := by
    simpa [U] using fastBaseValueAt_analytic_joint g Φ κ ν true p
  have hshiftAn :=
    analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p hUopen hF
  have hV : IsOpen V ∧ AnalyticOnNhd ℂ
      (fun q => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p q.1 q.2) V := by
    simpa [V, U] using hshiftAn
  have hJoint : IsOpen Joint := by
    have h1 : IsOpen {q : Param | q.1 ∈ W74} := hW74.preimage continuous_fst
    have h2 : IsOpen {q : Param | q.2 ∈ Metric.ball (0 : Shift) ρ} :=
      Metric.isOpen_ball.preimage continuous_snd
    have hEq : Joint = {q : Param | q.1 ∈ W74} ∩ {q : Param | q.2 ∈ Metric.ball (0 : Shift) ρ} := by
      ext q
      simp [Joint, Metric.mem_ball, dist_zero_right]
    rw [hEq]
    exact h1.inter h2
  have hUslice : IsOpen Uslice := by
    have h1 : IsOpen {r : ℂ × Param | r.1 ∈ Metric.ball (0 : ℂ) κ.slot} :=
      Metric.isOpen_ball.preimage continuous_fst
    have h2 : IsOpen {r : ℂ × Param | r.2.1 ∈ W74} :=
      hW74.preimage (continuous_fst.comp continuous_snd)
    have h3 : IsOpen {r : ℂ × Param | r.2.2 ∈ Metric.ball (0 : Shift) ρ} :=
      Metric.isOpen_ball.preimage (continuous_snd.comp continuous_snd)
    have hEq : Uslice =
        {r : ℂ × Param | r.1 ∈ Metric.ball (0 : ℂ) κ.slot} ∩
          {r : ℂ × Param | r.2.1 ∈ W74} ∩
          {r : ℂ × Param | r.2.2 ∈ Metric.ball (0 : Shift) ρ} := by
      ext r
      simp only [Uslice, Metric.mem_ball, dist_zero_right]
      exact and_assoc.symm
    rw [hEq]
    exact (h1.inter h2).inter h3
  have hShift (y : Chart) (hy : y ∈ W74)
      (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
      (hz : ∀ t, ‖z t‖ ≤ 7 / 4 * κ.slot) (v : Shift) (hv : ‖v‖ < ρ) :
      ((fastSlotShift g (fastOmega S : ℝ) ν v.1 z, y.2),
        fastCoefficientPoint (fastChartData A) y.2 + v.2) ∈ U := by
    have hy0 := hy
    simp only [W74, fastPresWideRoom, Set.mem_setOf_eq] at hy0
    rcases hy0 with ⟨hOrd, hAmpLt, hStateLt, hParamLt, -, -, -, hFloor⟩
    have hAmp : ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ ≤
        7 / 4 * κ.amplitude := by
      have heq : 2 * (7 / 8 * κ.amplitude) = 7 / 4 * κ.amplitude := by ring
      exact hAmpLt.le.trans (le_of_eq heq)
    have hState : ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ < 7 / 4 * κ.state := by
      have heq : 2 * (7 / 8 * κ.state) = 7 / 4 * κ.state := by ring
      rw [heq] at hStateLt
      exact hStateLt
    have hParam : ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 -
        complexify S.parameterCenter‖ < 7 / 4 * κ.parameter := by
      have heq : 2 * (7 / 8 * κ.parameter) = 7 / 4 * κ.parameter := by ring
      rw [heq] at hParamLt
      exact hParamLt
    have hvclock : ∀ c : Fin 2, ‖fastClockShift v.1 c‖ ≤ ρ := by
      intro c
      unfold fastClockShift
      split_ifs with hc
      · exact (norm_fst_le v.1).trans ((norm_fst_le v).trans hv.le)
      · exact (norm_snd_le v.1).trans ((norm_fst_le v).trans hv.le)
    let z' := fastSlotShift g (fastOmega S : ℝ) ν v.1 z
    let pt := fastCoefficientPoint (fastChartData A) y.2
    let pt' := pt + v.2
    have hSlots' : ∀ t, ‖z' t‖ < 2 * κ.slot := by
      intro t
      simpa [z'] using fast_slotShift_norm_lt_two g κ ν ρ B hρ.le
        (by simp [B]) (by simp [B]) hfactor z hz v.1 hvclock t
    have hAmpPert : ‖fastAmplitudes pt'‖ ≤ ‖fastAmplitudes pt‖ + ρ := by
      calc ‖fastAmplitudes pt'‖ = ‖fastAmplitudes pt + fastAmplitudes v.2‖ := by
            simp only [pt', fast_amplitudes_add]
        _ ≤ ‖fastAmplitudes pt‖ + ‖fastAmplitudes v.2‖ := norm_add_le _ _
        _ ≤ ‖fastAmplitudes pt‖ + ‖v.2‖ := add_le_add_right (fast_amplitudes_norm_le _) _
        _ ≤ ‖fastAmplitudes pt‖ + ρ := add_le_add_right ((norm_snd_le v).trans hv.le) _
    have hAmp' : ‖fastAmplitudes pt'‖ < 2 * κ.amplitude := by
      calc ‖fastAmplitudes pt'‖ ≤ 7 / 4 * κ.amplitude + ρ := hAmpPert.trans (add_le_add_left hAmp ρ)
        _ ≤ 7 / 4 * κ.amplitude + κ.amplitude / 8 := add_le_add_right hρamp _
        _ < 2 * κ.amplitude := by nlinarith [κ.amplitude_pos]
    have hstatePert : ‖v.2.2.2.1‖ ≤ ρ := by
      calc ‖v.2.2.2.1‖ ≤ ‖v.2.2.2‖ := norm_fst_le _
        _ ≤ ‖v.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2‖ := norm_snd_le _
        _ ≤ ‖v‖ := norm_snd_le v
        _ ≤ ρ := hv.le
    have hstate' : ‖pt'.2.2.1‖ < 2 * κ.state := by
      have hstateTriangle : ‖pt'.2.2.1‖ ≤ ‖pt.2.2.1‖ + ‖v.2.2.2.1‖ := by
        simpa [pt'] using (norm_add_le pt.2.2.1 v.2.2.2.1)
      calc ‖pt'.2.2.1‖ ≤ ‖pt.2.2.1‖ + ‖v.2.2.2.1‖ := hstateTriangle
        _ < 7 / 4 * κ.state + ρ := add_lt_add_of_lt_of_le hState hstatePert
        _ ≤ 2 * κ.state := by nlinarith [hρstate]
    have hparamPert : ‖v.2.2.2.2‖ ≤ ρ := by
      calc ‖v.2.2.2.2‖ ≤ ‖v.2.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2‖ := norm_snd_le _
        _ ≤ ‖v‖ := norm_snd_le v
        _ ≤ ρ := hv.le
    have hparam' : ‖pt'.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter := by
      have hsplit : pt'.2.2.2 - complexify S.parameterCenter =
          (pt.2.2.2 - complexify S.parameterCenter) + (v.2).2.2.2 := by
        change (pt.2.2.2 + (v.2).2.2.2) - complexify S.parameterCenter = _
        abel
      rw [hsplit]
      calc ‖(pt.2.2.2 - complexify S.parameterCenter) + v.2.2.2.2‖ ≤
            ‖pt.2.2.2 - complexify S.parameterCenter‖ + ‖v.2.2.2.2‖ := norm_add_le _ _
        _ < 7 / 4 * κ.parameter + ρ := add_lt_add_of_lt_of_le hParam hparamPert
        _ ≤ 2 * κ.parameter := by nlinarith [hρparam]
    let Qratio := fastPoleRatio g (fastExtension D)
    have hN' : ‖∑ t, Qratio.numerator t y.2 * z' t‖ ≤ 1 / 4 := by
      exact (fastPoleRatio_corrections_small g Φ κ (fastExtension D) z'
        (fun t => (hSlots' t).le) y.2).1
    have hunit : Qratio.unit y.2 ≠ 0 := by
      have hFloor' : 2048 * κ.cutoff < ‖Qratio.unit y.2‖ := by
        simpa [Qratio, fastPoleRatio] using hFloor
      intro hzero
      rw [hzero, norm_zero] at hFloor'
      have := κ.cutoff_pos
      nlinarith
    have hfactorNonzero : (1 : ℂ) + ∑ t, Qratio.numerator t y.2 * z' t ≠ 0 := by
      intro hzero
      have hsum : ∑ t, Qratio.numerator t y.2 * z' t = -1 := by
        linear_combination hzero
      have hnorm := hN'
      rw [hsum, norm_neg, norm_one] at hnorm
      norm_num at hnorm
    refine ⟨hOrd, hAmp', hstate', hparam', hSlots', ?_, ?_, hFloor⟩
    · simpa [Qratio, fastPoleRatio] using mul_ne_zero hunit hfactorNonzero
    · intro hfalse
      cases hfalse
  have hSliceAn : AnalyticOnNhd ℂ
      (fun r : ℂ × Param =>
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
          (Function.update r.2.1.1 i0 r.1, r.2.1.2) r.2.2) Uslice := by
    let emb : ℂ × Param → Chart × Shift :=
      fun r => ((Function.update r.2.1.1 i0 r.1, r.2.1.2), r.2.2)
    have hemb : AnalyticOnNhd ℂ emb Set.univ := by
      intro q _hq
      have hupd : AnalyticAt ℂ (fun r : ℂ × Param => Function.update r.2.1.1 i0 r.1) q := by
        rw [analyticAt_pi_iff]
        intro s
        by_cases hs : s = i0
        · have hfun : (fun r : ℂ × Param => Function.update r.2.1.1 i0 r.1 s) = fun r => r.1 := by
            funext r
            rw [hs]
            exact Function.update_self i0 r.1 r.2.1.1
          rw [hfun]
          exact analyticAt_fst
        · have hfun : (fun r : ℂ × Param => Function.update r.2.1.1 i0 r.1 s) =
              fun r => r.2.1.1 s := by
            funext r
            exact Function.update_of_ne hs r.1 r.2.1.1
          rw [hfun]
          have hslots : AnalyticAt ℂ (fun r : ℂ × Param => r.2.1.1) q :=
            analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd)
          have hproj : AnalyticAt ℂ
              (fun z : Fin (Fintype.card (FastSlotIndex g)) → ℂ => z s) q.2.1.1 :=
            ((ContinuousLinearMap.proj s :
                (Fin (Fintype.card (FastSlotIndex g)) → ℂ) →L[ℂ] ℂ).analyticAt q.2.1.1)
          have hcomp := hproj.comp_of_eq hslots rfl
          refine hcomp.congr ?_
          refine Filter.Eventually.of_forall ?_
          intro r
          simp [Function.comp_apply, ContinuousLinearMap.proj_apply]
      have hord : AnalyticAt ℂ (fun r : ℂ × Param => r.2.1.2) q :=
        analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)
      have hsh : AnalyticAt ℂ (fun r : ℂ × Param => r.2.2) q :=
        analyticAt_snd.comp analyticAt_snd
      exact (hupd.prod hord).prod hsh
    have hmaps : Set.MapsTo emb Uslice V := by
      intro r hr
      have ht : ‖r.1‖ < κ.slot := hr.1
      have hy : r.2.1 ∈ W74 := hr.2.1
      have hvn : ‖r.2.2‖ < ρ := hr.2.2
      let zupd := Function.update r.2.1.1 i0 r.1
      have hzupd : ∀ s, ‖zupd s‖ ≤ 7 / 4 * κ.slot := by
        intro s
        by_cases hs : s = i0
        · have h74 : κ.slot ≤ 7 / 4 * κ.slot := by nlinarith [κ.slot_pos]
          have hle : ‖r.1‖ ≤ 7 / 4 * κ.slot := le_trans ht.le h74
          simpa [zupd, hs, Function.update_self] using hle
        · have hy0 := hy
          simp only [W74, fastPresWideRoom, Set.mem_setOf_eq] at hy0
          have hslotLt : ‖r.2.1.1 s‖ < 2 * (7 / 8 * κ.slot) := hy0.2.2.2.2.1 s
          have heq : 2 * (7 / 8 * κ.slot) = 7 / 4 * κ.slot := by ring
          have hle : ‖r.2.1.1 s‖ ≤ 7 / 4 * κ.slot := hslotLt.le.trans (le_of_eq heq)
          simpa [zupd, Function.update_of_ne hs] using hle
      have hmem := hShift r.2.1 hy zupd hzupd r.2.2 hvn
      have hOrd : r.2.1.2 ∈ (fastChartData A).ordinaryDomain := by
        have hy0 := hy
        simp only [W74, fastPresWideRoom, Set.mem_setOf_eq] at hy0
        exact hy0.1
      refine ⟨?_, ?_⟩
      · simpa [emb, zupd] using hOrd
      · simpa [emb, zupd, V] using hmem
    have hcomp := hV.2.comp (hemb.mono (Set.subset_univ Uslice)) hmaps
    refine hcomp.congr hUslice ?_
    intro r _
    rfl
  have hderiv (n : ℕ) : AnalyticOnNhd ℂ
      (fun q : Param => iteratedDeriv n (fun t : ℂ =>
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
          (Function.update q.1.1 i0 t, q.1.2) q.2) 0) Joint := by
    have hparam := analyticOnNhd_param_iteratedDeriv hUslice hSliceAn n
    have hincl : AnalyticOnNhd ℂ (fun q : Param => ((0 : ℂ), q)) Joint :=
      fun _ _ => (analyticAt_const (v := (0 : ℂ))).prod analyticAt_id
    have h0mem : ∀ q ∈ Joint, ((0 : ℂ), q) ∈ Uslice := by
      intro q hq
      refine ⟨?_, hq.1, hq.2⟩
      simpa [norm_zero] using κ.slot_pos
    have hcomp := hparam.comp hincl h0mem
    refine hcomp.congr hJoint ?_
    intro q _
    rfl
  have hpoly : AnalyticOnNhd ℂ (fun q : Param =>
      ∑ n ∈ Finset.range (fastGevreyDegree κ.gevrey p - (Ddeg + 1)),
        iteratedDeriv (n + (Ddeg + 1)) (fun t : ℂ =>
          fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
            (Function.update q.1.1 i0 t, q.1.2) q.2) 0 /
          ((n + (Ddeg + 1)).factorial : ℂ) * (q.1.1 i0) ^ n) Joint := by
    let K := fastGevreyDegree κ.gevrey p - (Ddeg + 1)
    let term : ℕ → Param → ℂ := fun n q =>
      iteratedDeriv (n + (Ddeg + 1)) (fun t : ℂ =>
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
          (Function.update q.1.1 i0 t, q.1.2) q.2) 0 /
        ((n + (Ddeg + 1)).factorial : ℂ) * (q.1.1 i0) ^ n
    have hsumFun : AnalyticOnNhd ℂ (∑ n ∈ Finset.range K, term n) Joint := by
      refine Finset.analyticOnNhd_sum (Finset.range K) ?_
      intro n _
      have hpow : AnalyticOnNhd ℂ
          (fun q : Param => (q.1.1 i0) ^ n / ((n + (Ddeg + 1)).factorial : ℂ)) Joint := by
        intro q _hq
        have hslots : AnalyticAt ℂ (fun r : Param => r.1.1) q :=
          analyticAt_fst.comp analyticAt_fst
        have hproj : AnalyticAt ℂ
            (fun z : Fin (Fintype.card (FastSlotIndex g)) → ℂ => z i0) q.1.1 :=
          ((ContinuousLinearMap.proj i0 :
              (Fin (Fintype.card (FastSlotIndex g)) → ℂ) →L[ℂ] ℂ).analyticAt q.1.1)
        have hcoord0 := hproj.comp_of_eq hslots rfl
        have hcoord : AnalyticAt ℂ (fun r : Param => r.1.1 i0) q := by
          refine hcoord0.congr ?_
          refine Filter.Eventually.of_forall ?_
          intro r
          simp [Function.comp_apply, ContinuousLinearMap.proj_apply]
        have hfac : ((n + (Ddeg + 1)).factorial : ℂ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero (n + (Ddeg + 1))
        exact (hcoord.pow n).div
          (analyticAt_const (v := ((n + (Ddeg + 1)).factorial : ℂ))) hfac
      have hmul := hpow.mul (hderiv (n + (Ddeg + 1)))
      refine hmul.congr hJoint ?_
      intro q _
      simp only [term]
      have hfac : ((n + (Ddeg + 1)).factorial : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (n + (Ddeg + 1))
      field_simp [hfac]
    refine hsumFun.congr hJoint ?_
    intro q _
    rw [Finset.sum_apply]
  have hTail : AnalyticOnNhd ℂ
      (fun q : Param => fastRetirementTail g Φ κ.gevrey ν p q.1 hν Ddeg q.2) Joint := by
    refine hpoly.congr hJoint ?_
    intro q _
    have hEq := (fastRetirementTail_eq_deriv g Φ κ.cutoff κ.gevrey ν p q.1 q.2 hν Ddeg).symm
    have hi0 : i0 = (fastPoleRatio g (fastExtension D)).inverseSlot := rfl
    rw [← hi0] at hEq
    change ∑ n ∈ Finset.range (fastGevreyDegree κ.gevrey p - (Ddeg + 1)),
        iteratedDeriv (n + (Ddeg + 1)) (fun t : ℂ =>
          fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
            (Function.update q.1.1 i0 t, q.1.2) q.2) 0 /
          ((n + (Ddeg + 1)).factorial : ℂ) * (q.1.1 i0) ^ n =
      fastRetirementTail g Φ κ.gevrey ν p q.1 hν Ddeg q.2
    exact hEq
  have hJet := analyticOnNhd_mixedOutputJet_param C word hJoint hTail
  have hEmbed : AnalyticOnNhd ℂ (fun y : Chart => (y, (0 : Shift))) W74 :=
    fun _ _ => analyticAt_id.prod (analyticAt_const (v := (0 : Shift)))
  have hMaps : Set.MapsTo (fun y : Chart => (y, (0 : Shift))) W74 Joint := by
    intro y hy
    refine ⟨hy, ?_⟩
    simpa [norm_zero] using hρ
  have hPull := hJet.comp hEmbed hMaps
  change AnalyticOnNhd ℂ
      (fun y : Chart => mixedOutputJet C (fastRetirementTail g Φ κ.gevrey ν p y hν Ddeg) word 0)
      W74 at hPull
  simpa [W74, Chart] using hPull

/-- On a natural charge, a stage-true room point splits into the head jet plus one power of the
inverse slot times the tail jet. -/
private theorem fastValue_true_room_split {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (Ddeg : ℕ)
    (hy : y ∈ fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
      κ.parameter ν true p) :
    fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p y =
      mixedOutputJet C (fastRetirementHead g Φ κ.gevrey ν p y hν Ddeg) word 0 +
        (y.1 (fastPoleRatio g (fastExtension D)).inverseSlot) ^ (Ddeg + 1) *
          mixedOutputJet C (fastRetirementTail g Φ κ.gevrey ν p y hν Ddeg) word 0 := by
  obtain ⟨ρh, hρh, hhead⟩ := fastRetirementHead_analytic g Φ κ ν p y hν Ddeg hy
  obtain ⟨ρt, hρt, htail⟩ := fastRetirementTail_analytic g Φ κ ν p y hν Ddeg hy
  let ρ : ℝ := min ρh ρt
  have hρ : 0 < ρ := lt_min hρh hρt
  let U : Set ((ℂ × ℂ) × MixedCoefficientPoint S) := Metric.ball 0 ρ
  have hU : IsOpen U := Metric.isOpen_ball
  have h0 : (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ∈ U := by
    simpa [U, Metric.mem_ball, dist_zero_right] using hρ
  have hheadU : AnalyticOnNhd ℂ (fastRetirementHead g Φ κ.gevrey ν p y hν Ddeg) U :=
    hhead.mono (Metric.ball_subset_ball (min_le_left _ _))
  have htailU : AnalyticOnNhd ℂ (fastRetirementTail g Φ κ.gevrey ν p y hν Ddeg) U :=
    htail.mono (Metric.ball_subset_ball (min_le_right _ _))
  exact fastValue_true_high_split g Φ word κ.cutoff κ.gevrey ν p y hν Ddeg hU h0 hheadU htailU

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

/-- The stage-true narrow room sits inside the seven-fourths chart room. -/
private theorem fastPresNarrow_sub_chartRoom {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ) :
    fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p ⊆
      fastPresWideRoom g (fastChartData A) Φ κ.cutoff
        (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter)
        ν true p := by
  intro y hy
  simp only [fastPresRoom, Set.mem_setOf_eq] at hy
  simp only [fastPresWideRoom, Set.mem_setOf_eq]
  rcases hy with ⟨hOrd, hAmp, hState, hParam, hSlots, hUnit, -, hEps⟩
  refine ⟨hOrd, ?_, ?_, ?_, ?_, hUnit, ?_, hEps⟩
  · exact lt_trans hAmp (by nlinarith [κ.amplitude_pos])
  · exact lt_trans hState (by nlinarith [κ.state_pos])
  · exact lt_trans hParam (by nlinarith [κ.parameter_pos])
  · intro t
    exact lt_trans (hSlots t) (by nlinarith [κ.slot_pos])
  · intro hs
    cases hs

/-- On a stage-true room the value extraction is the head extraction plus the extraction of one
inverse-slot power of the tail. -/
private theorem fastRetirement_value_extract_split {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (hν0 : 0 ≤ ν)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (p : ℤ) (Ddeg : ℕ)
    {l : ℕ} (hl : l ≤ m) (α : Space l) (x : ComplexSpace (n + k))
    (hpt : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).pointAt l x ∈
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
        ν true p) :
    let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0
    let narrow := fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
      κ.parameter ν true p
    let hnarrow : IsOpen narrow :=
      fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
        κ.parameter ν true p
    let v := fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p
    let hv : AnalyticOnNhd ℂ v narrow :=
      AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν true p)
        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
          κ.parameter ν true p)
    let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
    let head : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
      fun y => mixedOutputJet C (fastRetirementHead g Φ κ.gevrey ν p y hν Ddeg) word 0
    let tail : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
      fun y => mixedOutputJet C (fastRetirementTail g Φ κ.gevrey ν p y hν Ddeg) word 0
    let hhead : AnalyticOnNhd ℂ head narrow :=
      (fastRetirementHead_chart_analytic g Φ κ word ν hν p Ddeg).mono
        (fastPresNarrow_sub_chartRoom g Φ κ ν p)
    let htail : AnalyticOnNhd ℂ tail narrow :=
      (fastRetirementTail_chart_analytic g Φ κ word ν hν p Ddeg).mono
        (fastPresNarrow_sub_chartRoom g Φ κ ν p)
    let powTail : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
      fun y => y.1 i0 ^ (Ddeg + 1) * tail y
    let hpow : AnalyticOnNhd ℂ powTail narrow := slotPow_mul_analytic htail i0 (Ddeg + 1)
    (P.withRoomValue narrow hnarrow v hv).extract l hl α x =
      (P.withRoomValue narrow hnarrow head hhead).extract l hl α x +
        (P.withRoomValue narrow hnarrow powTail hpow).extract l hl α x := by
  intro P narrow hnarrow v hv i0 head tail hhead htail powTail hpow
  have hsum : AnalyticOnNhd ℂ (fun z => head z + powTail z) narrow := by
    refine AnalyticOnNhd.congr hnarrow (hhead.add hpow) ?_
    intro _ _
    rfl
  have heq : ∀ z ∈ narrow, v z = head z + powTail z := by
    intro z hz
    exact fastValue_true_room_split g Φ κ word ν p z hν Ddeg hz
  have hcong := extract_congr_of_eqOn P hnarrow hv hsum heq hl α x hpt
  have hadd := extract_add P hnarrow hhead hpow hsum hl α x hpt
  exact hcong.trans hadd

/-- At retirement the inverse slot is a current argument, so a pure power of that slot factors out of the tail extraction. -/
private theorem fastRetirement_powTail_factor {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (hν0 : 0 ≤ ν)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (p : ℤ) (Ddeg : ℕ)
    (j : ℕ) (hj : j < m) (hjRet : j = g.retirementNode.val)
    (α : Space j) (x : ComplexSpace (n + k))
    (hpt : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).pointAt j x ∈
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
        ν true p) :
    let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0
    let narrow := fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
      κ.parameter ν true p
    let hnarrow : IsOpen narrow :=
      fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
        κ.parameter ν true p
    let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
    let tail : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
      fun y => mixedOutputJet C (fastRetirementTail g Φ κ.gevrey ν p y hν Ddeg) word 0
    let htail : AnalyticOnNhd ℂ tail narrow :=
      (fastRetirementTail_chart_analytic g Φ κ word ν hν p Ddeg).mono
        (fastPresNarrow_sub_chartRoom g Φ κ ν p)
    let powTail : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
      fun y => y.1 i0 ^ (Ddeg + 1) * tail y
    let hpow : AnalyticOnNhd ℂ powTail narrow := slotPow_mul_analytic htail i0 (Ddeg + 1)
    (P.withRoomValue narrow hnarrow powTail hpow).extract j hj.le α x =
      (P.pointAt j x).1 i0 ^ (Ddeg + 1) *
        (P.withRoomValue narrow hnarrow tail htail).extract j hj.le α x := by
  intro P narrow hnarrow i0 tail htail powTail hpow
  have hcur : P.Current j i0 := by
    have hfirst := fast_inverse_slot_firstIndex g ν hν0
    unfold FlagPresentation.Current
    rw [hfirst, hjRet]
  have hdeg : ∀ β, P.Matches j hj.le α β → β i0 = 0 := by
    intro β hβ
    exact hβ.1 i0 (P.not_early_of_current j i0 hcur)
  exact extract_mul_pow_factor P hnarrow htail i0 (Ddeg + 1) hpow hj.le α x hdeg hpt

/-- A retained child at the band after retirement does not see the inverse-slot power. -/
private theorem fastRetirement_powTail_vanish {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (hν0 : 0 ≤ ν)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (p : ℤ) (Ddeg : ℕ)
    (j : ℕ) (hj : j < m) (hjRet : j = g.retirementNode.val)
    (α : Space j) (cut : ℝ)
    (hD : Ddeg = (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).transitionDegree
      j hj α cut)
    (a : ℝ) (ha : a < cut) (x : ComplexSpace (n + k))
    (hpt : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).pointAt (j + 1) x ∈
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
        ν true p) :
    let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0
    let narrow := fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
      κ.parameter ν true p
    let hnarrow : IsOpen narrow :=
      fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
        κ.parameter ν true p
    let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
    let tail : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
      fun y => mixedOutputJet C (fastRetirementTail g Φ κ.gevrey ν p y hν Ddeg) word 0
    let htail : AnalyticOnNhd ℂ tail narrow :=
      (fastRetirementTail_chart_analytic g Φ κ word ν hν p Ddeg).mono
        (fastPresNarrow_sub_chartRoom g Φ κ ν p)
    let powTail : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
      fun y => y.1 i0 ^ (Ddeg + 1) * tail y
    let hpow : AnalyticOnNhd ℂ powTail narrow := slotPow_mul_analytic htail i0 (Ddeg + 1)
    (P.withRoomValue narrow hnarrow powTail hpow).extract (j + 1) hj (Fin.snoc α a) x = 0 := by
  intro P narrow hnarrow i0 tail htail powTail hpow
  have hcur : P.Current j i0 := by
    have hfirst := fast_inverse_slot_firstIndex g ν hν0
    unfold FlagPresentation.Current
    rw [hfirst, hjRet]
  have hearly : P.Early (j + 1) i0 := (P.early_succ_iff j i0).mpr (Or.inr hcur)
  have hdeg : ∀ β, P.Matches (j + 1) hj (Fin.snoc α a) β → β i0 < Ddeg + 1 := by
    intro β hβ
    have hle : β i0 ≤ Ddeg := by
      rw [hD]
      exact fast_retained_slot_degree_le P hj α cut hβ ha hcur
    exact Nat.lt_succ_of_le hle
  exact extract_mul_pow_early_zero P hnarrow htail i0 (Ddeg + 1) hpow hj (Fin.snoc α a) x
    hearly hdeg hpt

/-- Passing to the next band only zeroes already-extracted slots, so a narrow-room point stays in the room. -/
private theorem fast_pointAt_succ_mem_narrow {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (hν0 : 0 ≤ ν) (p : ℤ)
    (j : ℕ) (x : ComplexSpace (n + k))
    (hpt : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).pointAt j x ∈
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
        ν true p) :
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).pointAt (j + 1) x ∈
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
        ν true p := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0
  let narrow := fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
    κ.parameter ν true p
  have hmem : P.pointAt j x ∈ narrow := hpt
  change P.pointAt (j + 1) x ∈ narrow
  simp only [narrow, fastPresRoom, Set.mem_setOf_eq] at hmem ⊢
  rcases hmem with ⟨hOrd, hAmp, hState, hParam, hSlots, -, -, hFloor⟩
  have hy2 : (P.pointAt (j + 1) x).2 = (P.pointAt j x).2 := by
    simp [FlagPresentation.pointAt]
  have hslotLt : ∀ t, ‖(P.pointAt (j + 1) x).1 t‖ < κ.slot := by
    intro t
    by_cases hE : P.Early (j + 1) t
    · have h0 : (P.pointAt (j + 1) x).1 t = 0 := by
        simp only [FlagPresentation.pointAt, FlagPresentation.Early]
        exact if_pos hE
      simpa [h0] using κ.slot_pos
    · have hnotj : ¬ P.Early j t := by
        intro hEj
        exact hE ((P.early_succ_iff j t).mpr (Or.inl hEj))
      have hsame : (P.pointAt (j + 1) x).1 t = (P.pointAt j x).1 t := by
        simp only [FlagPresentation.pointAt]
        rw [if_neg hE, if_neg hnotj]
      simpa [hsame] using hSlots t
  have hslot2 : ∀ t, ‖(P.pointAt (j + 1) x).1 t‖ ≤ 2 * κ.slot := by
    intro t
    exact (hslotLt t).le.trans (by nlinarith [κ.slot_pos])
  have hnum : g.ratioUnit (fastExtension D) (P.pointAt (j + 1) x).2 *
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (P.pointAt (j + 1) x).2 *
        (P.pointAt (j + 1) x).1 t) ≠ 0 := by
    let Qratio := fastPoleRatio g (fastExtension D)
    have hcorr := fastPoleRatio_corrections_small g Φ κ (fastExtension D)
      (P.pointAt (j + 1) x).1 hslot2 (P.pointAt (j + 1) x).2
    have hN' : ‖∑ t, Qratio.numerator t (P.pointAt (j + 1) x).2 *
        (P.pointAt (j + 1) x).1 t‖ ≤ 1 / 4 := by
      simpa [Qratio] using hcorr.1
    have hfactor_ne : (1 : ℂ) + ∑ t, Qratio.numerator t (P.pointAt (j + 1) x).2 *
        (P.pointAt (j + 1) x).1 t ≠ 0 := by
      intro h0
      have hsum : ∑ t, Qratio.numerator t (P.pointAt (j + 1) x).2 *
          (P.pointAt (j + 1) x).1 t = -1 := by
        linear_combination h0
      have hnorm := hN'
      rw [hsum, norm_neg, norm_one] at hnorm
      norm_num at hnorm
    have hFloor1 : 2048 * κ.cutoff <
        ‖g.ratioUnit (fastExtension D) (P.pointAt (j + 1) x).2‖ := by
      simpa [hy2] using hFloor
    have hunit_ne : g.ratioUnit (fastExtension D) (P.pointAt (j + 1) x).2 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hFloor1
      nlinarith [κ.cutoff_pos]
    simpa [Qratio] using mul_ne_zero hunit_ne hfactor_ne
  have hOrd1 := hy2.symm ▸ hOrd
  have hAmp1 := hy2.symm ▸ hAmp
  have hState1 := hy2.symm ▸ hState
  have hParam1 := hy2.symm ▸ hParam
  have hFloor1 := hy2.symm ▸ hFloor
  refine ⟨hOrd1, hAmp1, hState1, hParam1, hslotLt, hnum, ?_, hFloor1⟩
  · intro hs
    cases hs

/-- One power of a successor exceeds the previous power by at most the exponent times the larger base. -/
private theorem natCast_pow_succ_sub_le (r j : ℕ) :
    ((j + 1 : ℕ) : ℝ) ^ (r + 1) - ((j : ℕ) : ℝ) ^ (r + 1) ≤
      ((r + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ r := by
  have hmono : ((j : ℕ) : ℝ) ^ (r + 1) ≤ ((j + 1 : ℕ) : ℝ) ^ (r + 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by norm_cast; exact Nat.le_succ j) _
  have hnonneg : 0 ≤ ((j + 1 : ℕ) : ℝ) ^ (r + 1) - ((j : ℕ) : ℝ) ^ (r + 1) :=
    sub_nonneg.mpr hmono
  have habs := abs_pow_sub_pow_le (((j + 1 : ℕ) : ℝ)) (((j : ℕ) : ℝ)) (r + 1)
  rw [abs_of_nonneg hnonneg, Nat.add_sub_cancel] at habs
  have hsub : ((j + 1 : ℕ) : ℝ) - ((j : ℕ) : ℝ) = 1 := by
    simp [Nat.cast_add]
  have hab : |((j + 1 : ℕ) : ℝ) - ((j : ℕ) : ℝ)| = 1 := by
    rw [hsub, abs_one]
  have hmax : max |((j + 1 : ℕ) : ℝ)| |((j : ℕ) : ℝ)| = ((j + 1 : ℕ) : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
      max_eq_left (by norm_cast; exact Nat.le_succ j)]
  calc
    ((j + 1 : ℕ) : ℝ) ^ (r + 1) - ((j : ℕ) : ℝ) ^ (r + 1)
        ≤ |((j + 1 : ℕ) : ℝ) - ((j : ℕ) : ℝ)| * ((r + 1 : ℕ) : ℝ) *
            max |((j + 1 : ℕ) : ℝ)| |((j : ℕ) : ℝ)| ^ r := habs
    _ = 1 * ((r + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ r := by rw [hab, hmax]
    _ = ((r + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ r := by ring

/-- A partial geometric sum of ratio `1 / 2` is at most twice its first term. -/
private theorem sum_Ico_half_le (j M : ℕ) :
    ∑ i ∈ Finset.Ico j M, ((1 : ℝ) / 2) ^ i ≤ (2 : ℝ) * ((1 : ℝ) / 2) ^ j := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hpow : ∀ t ∈ Finset.range (M - j),
      ((1 : ℝ) / 2) ^ (j + t) = ((1 : ℝ) / 2) ^ j * ((1 : ℝ) / 2) ^ t := by
    intro t _
    rw [pow_add]
  rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum, mul_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)
  have hgeom := geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1) (M - j)
  rw [hgeom]
  have hrewrite : (((1 : ℝ) / 2) ^ (M - j) - 1) / ((1 : ℝ) / 2 - 1) =
      (1 - ((1 : ℝ) / 2) ^ (M - j)) / (1 - (1 : ℝ) / 2) := by
    field_simp
    ring
  rw [hrewrite]
  have hnum : 1 - ((1 : ℝ) / 2) ^ (M - j) ≤ 1 := by
    have : 0 ≤ ((1 : ℝ) / 2) ^ (M - j) := by positivity
    linarith
  have hdiv : (1 - ((1 : ℝ) / 2) ^ (M - j)) / (1 - (1 : ℝ) / 2) ≤
      1 / (1 - (1 : ℝ) / 2) :=
    div_le_div_of_nonneg_right hnum (by norm_num)
  have htwo : (1 : ℝ) / (1 - (1 : ℝ) / 2) = 2 := by norm_num
  linarith

/-- Partial sums of `(i + 1) ^ r / 2 ^ i` stay below `r ! * 2 ^ (r + 1)`. -/
private theorem sum_pow_half_le (r : ℕ) :
    ∀ M : ℕ, ∑ i ∈ Finset.range M, ((i + 1 : ℕ) : ℝ) ^ r * ((1 : ℝ) / 2) ^ i ≤
      (r.factorial : ℝ) * (2 : ℝ) ^ (r + 1) := by
  induction r with
  | zero =>
      intro M
      simp only [pow_zero, one_mul]
      calc
        ∑ i ∈ Finset.range M, ((1 : ℝ) / 2) ^ i
            = (1 - ((1 : ℝ) / 2) ^ M) / (1 - (1 : ℝ) / 2) := by
              rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
              field_simp
              ring
        _ ≤ 1 / (1 - (1 : ℝ) / 2) := by
              apply div_le_div_of_nonneg_right _ (by norm_num)
              have : 0 ≤ ((1 : ℝ) / 2) ^ M := by positivity
              linarith
        _ = (Nat.factorial 0 : ℝ) * 2 ^ (0 + 1) := by norm_num
  | succ r ih =>
      intro M
      have htel : ∀ i, ((i + 1 : ℕ) : ℝ) ^ (r + 1) =
          ∑ j ∈ Finset.range (i + 1),
            (((j + 1 : ℕ) : ℝ) ^ (r + 1) - ((j : ℕ) : ℝ) ^ (r + 1)) := by
        intro i
        induction i with
        | zero =>
            rw [Finset.sum_range_one]
            have h0 : ((0 : ℕ) : ℝ) ^ (r + 1) = 0 := by
              rw [Nat.cast_zero, ← Nat.succ_eq_add_one]
              exact zero_pow (Nat.succ_ne_zero r)
            rw [h0, sub_zero, Nat.cast_one]
        | succ i ih2 =>
            rw [Finset.sum_range_succ, ih2]
            simp only [Nat.cast_add, Nat.cast_one]
            ring
      have hsplit :
          ∑ i ∈ Finset.range M, ((i + 1 : ℕ) : ℝ) ^ (r + 1) * ((1 : ℝ) / 2) ^ i =
            ∑ i ∈ Finset.Ico 0 M,
              (((i + 1 : ℕ) : ℝ) ^ (r + 1) - ((i : ℕ) : ℝ) ^ (r + 1)) *
                ∑ j ∈ Finset.Ico i M, ((1 : ℝ) / 2) ^ j := by
        rw [Finset.range_eq_Ico]
        have hsum :
            ∑ i ∈ Finset.Ico 0 M, ((i + 1 : ℕ) : ℝ) ^ (r + 1) * ((1 : ℝ) / 2) ^ i =
              ∑ j ∈ Finset.Ico 0 M, ∑ i ∈ Finset.Ico 0 (j + 1),
                (((i + 1 : ℕ) : ℝ) ^ (r + 1) - ((i : ℕ) : ℝ) ^ (r + 1)) *
                  ((1 : ℝ) / 2) ^ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [htel j, Finset.range_eq_Ico, Finset.sum_mul]
        rw [hsum]
        have hcomm := Finset.sum_Ico_Ico_comm 0 M fun i j =>
          (((i + 1 : ℕ) : ℝ) ^ (r + 1) - ((i : ℕ) : ℝ) ^ (r + 1)) * ((1 : ℝ) / 2) ^ j
        have hfactor :
            ∑ i ∈ Finset.Ico 0 M, ∑ j ∈ Finset.Ico i M,
                (((i + 1 : ℕ) : ℝ) ^ (r + 1) - ((i : ℕ) : ℝ) ^ (r + 1)) *
                  ((1 : ℝ) / 2) ^ j =
              ∑ i ∈ Finset.Ico 0 M,
                (((i + 1 : ℕ) : ℝ) ^ (r + 1) - ((i : ℕ) : ℝ) ^ (r + 1)) *
                  ∑ j ∈ Finset.Ico i M, ((1 : ℝ) / 2) ^ j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
        exact hcomm.symm.trans hfactor
      rw [hsplit]
      have hstep : ∑ i ∈ Finset.Ico 0 M,
          (((i + 1 : ℕ) : ℝ) ^ (r + 1) - ((i : ℕ) : ℝ) ^ (r + 1)) *
            ∑ j ∈ Finset.Ico i M, ((1 : ℝ) / 2) ^ j ≤
          ((r + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 M,
            ((i + 1 : ℕ) : ℝ) ^ r * ((1 : ℝ) / 2) ^ i * 2 := by
        have hterm :
            ∑ i ∈ Finset.Ico 0 M,
                (((i + 1 : ℕ) : ℝ) ^ (r + 1) - ((i : ℕ) : ℝ) ^ (r + 1)) *
                  ∑ j ∈ Finset.Ico i M, ((1 : ℝ) / 2) ^ j ≤
              ∑ i ∈ Finset.Ico 0 M,
                ((r + 1 : ℕ) : ℝ) *
                  (((i + 1 : ℕ) : ℝ) ^ r * ((1 : ℝ) / 2) ^ i * 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hdiff := natCast_pow_succ_sub_le r i
          have hhalf := sum_Ico_half_le i M
          have hsum0 : 0 ≤ ∑ j ∈ Finset.Ico i M, ((1 : ℝ) / 2) ^ j :=
            Finset.sum_nonneg fun _ _ => pow_nonneg (by norm_num) _
          calc
            (((i + 1 : ℕ) : ℝ) ^ (r + 1) - ((i : ℕ) : ℝ) ^ (r + 1)) *
                ∑ j ∈ Finset.Ico i M, ((1 : ℝ) / 2) ^ j
                ≤ (((r + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) ^ r) *
                    ∑ j ∈ Finset.Ico i M, ((1 : ℝ) / 2) ^ j :=
                  mul_le_mul_of_nonneg_right hdiff hsum0
            _ ≤ (((r + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) ^ r) *
                  (2 * ((1 : ℝ) / 2) ^ i) :=
                mul_le_mul_of_nonneg_left hhalf (by positivity)
            _ = ((r + 1 : ℕ) : ℝ) *
                  (((i + 1 : ℕ) : ℝ) ^ r * ((1 : ℝ) / 2) ^ i * 2) := by ring
        calc
          ∑ i ∈ Finset.Ico 0 M,
              (((i + 1 : ℕ) : ℝ) ^ (r + 1) - ((i : ℕ) : ℝ) ^ (r + 1)) *
                ∑ j ∈ Finset.Ico i M, ((1 : ℝ) / 2) ^ j
              ≤ ∑ i ∈ Finset.Ico 0 M,
                  ((r + 1 : ℕ) : ℝ) *
                    (((i + 1 : ℕ) : ℝ) ^ r * ((1 : ℝ) / 2) ^ i * 2) := hterm
          _ = ((r + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 M,
                ((i + 1 : ℕ) : ℝ) ^ r * ((1 : ℝ) / 2) ^ i * 2 := by
              rw [Finset.mul_sum]
      calc
        ∑ i ∈ Finset.Ico 0 M,
            (((i + 1 : ℕ) : ℝ) ^ (r + 1) - ((i : ℕ) : ℝ) ^ (r + 1)) *
              ∑ j ∈ Finset.Ico i M, ((1 : ℝ) / 2) ^ j
            ≤ ((r + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 M,
                ((i + 1 : ℕ) : ℝ) ^ r * ((1 : ℝ) / 2) ^ i * 2 := hstep
        _ = ((r + 1 : ℕ) : ℝ) * 2 *
              ∑ i ∈ Finset.range M, ((i + 1 : ℕ) : ℝ) ^ r * ((1 : ℝ) / 2) ^ i := by
              rw [← Finset.range_eq_Ico]
              have hpull :
                  ∑ i ∈ Finset.range M,
                      ((i + 1 : ℕ) : ℝ) ^ r * ((1 : ℝ) / 2) ^ i * 2 =
                    (2 : ℝ) * ∑ i ∈ Finset.range M,
                      ((i + 1 : ℕ) : ℝ) ^ r * ((1 : ℝ) / 2) ^ i := by
                have hcomm :
                    ∑ i ∈ Finset.range M,
                        ((i + 1 : ℕ) : ℝ) ^ r * ((1 : ℝ) / 2) ^ i * 2 =
                      ∑ i ∈ Finset.range M,
                        (2 : ℝ) * (((i + 1 : ℕ) : ℝ) ^ r * ((1 : ℝ) / 2) ^ i) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  ring
                rw [hcomm, ← Finset.mul_sum]
              rw [hpull]
              ring
        _ ≤ ((r + 1 : ℕ) : ℝ) * 2 * ((r.factorial : ℝ) * (2 : ℝ) ^ (r + 1)) := by
              gcongr
              exact ih M
        _ = (((r + 1).factorial : ℝ)) * (2 : ℝ) ^ ((r + 1) + 1) := by
              have hfac : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
                exact_mod_cast Nat.factorial_succ r
              rw [hfac]
              ring

/-- An ascending factorial is at most the power of its last factor. -/
private theorem ascFactorial_le_add_pow (u r : ℕ) :
    u.ascFactorial r ≤ (u + r) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Nat.ascFactorial_succ]
      calc
        (u + r) * u.ascFactorial r ≤ (u + r) * (u + r) ^ r := Nat.mul_le_mul_left _ ih
        _ = (u + r) ^ (r + 1) := by rw [Nat.mul_comm, ← pow_succ]
        _ ≤ (u + (r + 1)) ^ (r + 1) := Nat.pow_le_pow_left (Nat.le_succ (u + r)) _

/-- After a fixed degree, `η ^ (i - N) * i !` sums to a constant of that degree times `1 + η`. -/
private theorem gevrey_shifted_factorial_sum_le {η : ℝ} {Q Ndeg : ℕ} (hη : 0 ≤ η)
    (hhalf : η * (Q : ℝ) ≤ 1 / 2) :
    ∑ i ∈ Finset.Ico (Ndeg + 1) Q, η ^ (i - (Ndeg + 1)) * (i.factorial : ℝ) ≤
      ((Ndeg + 1).factorial : ℝ) +
        ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * ((Ndeg + 2).factorial : ℝ) *
          (2 : ℝ) ^ (Ndeg + 4) * η := by
  classical
  by_cases hQ : Q ≤ Ndeg + 1
  · have hempty : Finset.Ico (Ndeg + 1) Q = ∅ := Finset.Ico_eq_empty_of_le hQ
    simp [hempty]
    positivity
  · rw [Finset.sum_Ico_eq_sum_range]
    have hfun : ∀ t ∈ Finset.range (Q - (Ndeg + 1)),
        η ^ ((Ndeg + 1 + t) - (Ndeg + 1)) * (((Ndeg + 1 + t).factorial : ℝ)) =
          η ^ t * (((t + (Ndeg + 1)).factorial : ℝ)) := by
      intro t _
      have hsub : (Ndeg + 1 + t) - (Ndeg + 1) = t := by omega
      rw [hsub, Nat.add_comm t (Ndeg + 1)]
    rw [Finset.sum_congr rfl hfun]
    set L := Q - (Ndeg + 1) with hLdef
    have hLpos : 0 < L := by
      have hlt : Ndeg + 1 < Q := by omega
      omega
    obtain ⟨Lpred, hLsucc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hLpos)
    rw [hLsucc, Finset.sum_range_succ']
    have h0 : η ^ 0 * (((0 + (Ndeg + 1)).factorial : ℝ)) = ((Ndeg + 1).factorial : ℝ) := by
      simp
    rw [h0]
    have htail : ∑ i ∈ Finset.range Lpred,
        η ^ (i + 1) * (((i + 1 + (Ndeg + 1)).factorial : ℝ)) ≤
        ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * ((Ndeg + 2).factorial : ℝ) *
          (2 : ℝ) ^ (Ndeg + 4) * η := by
      have hterm : ∀ i ∈ Finset.range Lpred,
          η ^ (i + 1) * (((i + 1 + (Ndeg + 1)).factorial : ℝ)) ≤
            ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * η * (2 : ℝ) *
              (((i + 1) + 1 : ℕ) : ℝ) ^ (Ndeg + 2) * ((1 : ℝ) / 2) ^ (i + 1) := by
        intro i hi
        have hiQ : i + 1 < Q := by
          have hiL : i < Lpred := Finset.mem_range.mp hi
          have hLQ : Lpred + 1 = Q - (Ndeg + 1) := by
            rw [← Nat.succ_eq_add_one, ← hLsucc, hLdef]
          omega
        have hge : 1 ≤ i + 1 := by omega
        have hgev := gevrey_pow_factorial_le hη hhalf hge hiQ
        have hfac : (i + 1).factorial * (i + 2).ascFactorial (Ndeg + 1) =
            (i + 1 + (Ndeg + 1)).factorial :=
          Nat.factorial_mul_ascFactorial (i + 1) (Ndeg + 1)
        have hasc : (i + 2).ascFactorial (Ndeg + 1) ≤ (i + Ndeg + 3) ^ (Ndeg + 1) := by
          have hbase := ascFactorial_le_add_pow (i + 2) (Ndeg + 1)
          have hidx : (i + 2) + (Ndeg + 1) = i + Ndeg + 3 := by omega
          rwa [hidx] at hbase
        have hmul : i + Ndeg + 3 ≤ (Ndeg + 2) * (i + 2) := by
          have hpos : 1 ≤ Ndeg + 2 := by omega
          have hk0 : i * 1 ≤ i * (Ndeg + 2) := Nat.mul_le_mul_left i hpos
          have hk : i ≤ i * (Ndeg + 2) := by rwa [Nat.mul_one] at hk0
          have hk' : i ≤ (Ndeg + 2) * i := by rwa [Nat.mul_comm] at hk
          have hadd : Ndeg + 3 ≤ 2 * (Ndeg + 2) := by omega
          have hassoc : i + Ndeg + 3 = i + (Ndeg + 3) := by omega
          calc
            i + Ndeg + 3 = i + (Ndeg + 3) := hassoc
            _ ≤ (Ndeg + 2) * i + (Ndeg + 3) := Nat.add_le_add_right hk' _
            _ ≤ (Ndeg + 2) * i + 2 * (Ndeg + 2) := Nat.add_le_add_left hadd _
            _ = (Ndeg + 2) * (i + 2) := by ring
        have hpow : (i + Ndeg + 3) ^ (Ndeg + 1) ≤
            ((Ndeg + 2) * (i + 2)) ^ (Ndeg + 1) := Nat.pow_le_pow_left hmul _
        have hsplit : ((Ndeg + 2) * (i + 2)) ^ (Ndeg + 1) =
            (Ndeg + 2) ^ (Ndeg + 1) * (i + 2) ^ (Ndeg + 1) := Nat.mul_pow _ _ _
        have hcast : (((i + 1 + (Ndeg + 1)).factorial : ℝ)) ≤
            ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * ((i + 2 : ℕ) : ℝ) ^ (Ndeg + 1) *
              ((i + 1).factorial : ℝ) := by
          have hnat : (i + 1 + (Ndeg + 1)).factorial ≤
              (Ndeg + 2) ^ (Ndeg + 1) * (i + 2) ^ (Ndeg + 1) * (i + 1).factorial := by
            rw [← hfac, Nat.mul_comm]
            exact Nat.mul_le_mul_right _ (le_trans hasc (le_trans hpow (by rw [hsplit])))
          exact_mod_cast hnat
        have hhalfPow : ((1 : ℝ) / 2) ^ i = (2 : ℝ) * ((1 : ℝ) / 2) ^ (i + 1) := by
          rw [pow_succ]
          field_simp
        calc
          η ^ (i + 1) * (((i + 1 + (Ndeg + 1)).factorial : ℝ))
              ≤ η ^ (i + 1) * (((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) *
                  ((i + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * ((i + 1).factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left hcast (pow_nonneg hη _)
          _ = ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * ((i + 2 : ℕ) : ℝ) ^ (Ndeg + 1) *
                (η ^ (i + 1) * ((i + 1).factorial : ℝ)) := by ring
          _ ≤ ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * ((i + 2 : ℕ) : ℝ) ^ (Ndeg + 1) *
                (η * ((i + 1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ i) := by
                rw [Nat.add_sub_cancel] at hgev
                refine mul_le_mul_of_nonneg_left hgev ?_
                positivity
          _ = ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * η * ((i + 2 : ℕ) : ℝ) ^ (Ndeg + 1) *
                ((i + 1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ i := by ring
          _ ≤ ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * η * ((i + 2 : ℕ) : ℝ) ^ (Ndeg + 2) *
                ((1 : ℝ) / 2) ^ i := by
                have hi2 : ((i + 1 : ℕ) : ℝ) ≤ ((i + 2 : ℕ) : ℝ) := by norm_cast; omega
                have hnn : 0 ≤ ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * η * ((1 : ℝ) / 2) ^ i := by
                  positivity
                calc
                  ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * η * ((i + 2 : ℕ) : ℝ) ^ (Ndeg + 1) *
                      ((i + 1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ i
                      = ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * η * ((1 : ℝ) / 2) ^ i *
                          (((i + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * ((i + 1 : ℕ) : ℝ)) := by ring
                  _ ≤ ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * η * ((1 : ℝ) / 2) ^ i *
                        (((i + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * ((i + 2 : ℕ) : ℝ)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hi2 (pow_nonneg (Nat.cast_nonneg _) _)) hnn
                  _ = ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * η * ((i + 2 : ℕ) : ℝ) ^ (Ndeg + 2) *
                        ((1 : ℝ) / 2) ^ i := by
                      rw [← pow_succ]
                      ring
          _ = ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * η * (2 : ℝ) *
                (((i + 1) + 1 : ℕ) : ℝ) ^ (Ndeg + 2) * ((1 : ℝ) / 2) ^ (i + 1) := by
                simp only [Nat.cast_add, Nat.cast_one, hhalfPow]
                ring
      calc
        ∑ i ∈ Finset.range Lpred,
            η ^ (i + 1) * (((i + 1 + (Ndeg + 1)).factorial : ℝ))
            ≤ ∑ i ∈ Finset.range Lpred,
                ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * η * (2 : ℝ) *
                  (((i + 1) + 1 : ℕ) : ℝ) ^ (Ndeg + 2) * ((1 : ℝ) / 2) ^ (i + 1) :=
              Finset.sum_le_sum hterm
        _ = ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * η * (2 : ℝ) *
              ∑ i ∈ Finset.range Lpred,
                (((i + 1) + 1 : ℕ) : ℝ) ^ (Ndeg + 2) * ((1 : ℝ) / 2) ^ (i + 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
        _ ≤ ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * η * (2 : ℝ) *
              ∑ t ∈ Finset.range (Lpred + 1),
                ((t + 1 : ℕ) : ℝ) ^ (Ndeg + 2) * ((1 : ℝ) / 2) ^ t := by
              gcongr
              have hsub : Finset.Ico 1 (Lpred + 1) ⊆ Finset.range (Lpred + 1) := by
                intro t ht
                exact Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
              have hre :
                  ∑ i ∈ Finset.range Lpred,
                      (((i + 1) + 1 : ℕ) : ℝ) ^ (Ndeg + 2) * ((1 : ℝ) / 2) ^ (i + 1) =
                    ∑ t ∈ Finset.Ico 1 (Lpred + 1),
                      ((t + 1 : ℕ) : ℝ) ^ (Ndeg + 2) * ((1 : ℝ) / 2) ^ t := by
                have hpoint :
                    ∑ i ∈ Finset.range Lpred,
                        (((i + 1) + 1 : ℕ) : ℝ) ^ (Ndeg + 2) * ((1 : ℝ) / 2) ^ (i + 1) =
                      ∑ i ∈ Finset.range Lpred,
                        ((1 + i + 1 : ℕ) : ℝ) ^ (Ndeg + 2) * ((1 : ℝ) / 2) ^ (1 + i) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hidx : (i + 1) + 1 = 1 + i + 1 := by omega
                  have hidx2 : i + 1 = 1 + i := by omega
                  rw [hidx, hidx2]
                rw [hpoint]
                exact (Finset.sum_Ico_eq_sum_range
                  (fun t => ((t + 1 : ℕ) : ℝ) ^ (Ndeg + 2) * ((1 : ℝ) / 2) ^ t)
                  1 (Lpred + 1)).symm
              rw [hre]
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
              intro t _ _
              positivity
        _ ≤ ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * η * (2 : ℝ) *
              (((Ndeg + 2).factorial : ℝ) * (2 : ℝ) ^ ((Ndeg + 2) + 1)) := by
              gcongr
              exact sum_pow_half_le (Ndeg + 2) (Lpred + 1)
        _ = ((Ndeg + 2 : ℕ) : ℝ) ^ (Ndeg + 1) * ((Ndeg + 2).factorial : ℝ) *
              (2 : ℝ) ^ (Ndeg + 4) * η := by ring
    linarith

/-- The correction quotient is at most `(5 / 3)` over the unit, once every slot is at most twice the slot radius. Source: `08-mixed.tex:1073–1137,1170–1183`. -/
private theorem fastPoleQuotient_norm_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hslots : ∀ t, ‖y.1 t‖ ≤ 2 * κ.slot)
    (hunit : g.ratioUnit (fastExtension D) y.2 ≠ 0) :
    ‖fastPoleQuotient g y.1 y.2‖ ≤
      (5 / 3) / ‖g.ratioUnit (fastExtension D) y.2‖ := by
  let Qratio := fastPoleRatio g (fastExtension D)
  let num : ℂ := ∑ t, Qratio.numerator t y.2 * y.1 t
  let den : ℂ := ∑ t, Qratio.denominator t y.2 * y.1 t
  have hcorr := fastPoleRatio_corrections_small g Φ κ (fastExtension D) y.1 hslots y.2
  have hnum_le : ‖num‖ ≤ 1 / 4 := by simpa [num, Qratio] using hcorr.1
  have hden_le : ‖den‖ ≤ 1 / 4 := by simpa [den, Qratio] using hcorr.2
  have hnum_ge : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) + num‖ := by
    have hsub := norm_sub_norm_le (1 : ℂ) (-num)
    have hsum : (1 : ℝ) - ‖num‖ ≤ ‖(1 : ℂ) + num‖ := by simpa [sub_neg_eq_add] using hsub
    linarith
  have hden_up : ‖(1 : ℂ) + den‖ ≤ 5 / 4 := by
    calc ‖(1 : ℂ) + den‖ ≤ ‖(1 : ℂ)‖ + ‖den‖ := norm_add_le _ _
      _ = 1 + ‖den‖ := by rw [norm_one]
      _ ≤ 1 + 1 / 4 := by linarith
      _ = 5 / 4 := by norm_num
  have hunit_pos : 0 < ‖g.ratioUnit (fastExtension D) y.2‖ := norm_pos_iff.mpr hunit
  have hnum_pos : 0 < ‖(1 : ℂ) + num‖ := by linarith
  have hH : fastPoleQuotient g y.1 y.2 =
      (1 + den) / (g.ratioUnit (fastExtension D) y.2 * (1 + num)) := by
    simp [fastPoleQuotient, Qratio, num, den]
  rw [hH, norm_div, norm_mul]
  have hstep1 :
      ‖(1 : ℂ) + den‖ / (‖g.ratioUnit (fastExtension D) y.2‖ * ‖(1 : ℂ) + num‖) ≤
        (5 / 4) / (‖g.ratioUnit (fastExtension D) y.2‖ * ‖(1 : ℂ) + num‖) :=
    div_le_div_of_nonneg_right hden_up (mul_pos hunit_pos hnum_pos).le
  have hden_le' : ‖g.ratioUnit (fastExtension D) y.2‖ * (3 / 4) ≤
      ‖g.ratioUnit (fastExtension D) y.2‖ * ‖(1 : ℂ) + num‖ :=
    mul_le_mul_of_nonneg_left hnum_ge hunit_pos.le
  have hden_pos' : 0 < ‖g.ratioUnit (fastExtension D) y.2‖ * (3 / 4) :=
    mul_pos hunit_pos (by norm_num)
  have hstep2 : (5 / 4) / (‖g.ratioUnit (fastExtension D) y.2‖ * ‖(1 : ℂ) + num‖) ≤
      (5 / 4) / (‖g.ratioUnit (fastExtension D) y.2‖ * (3 / 4)) := by
    apply div_le_div_of_nonneg_left _ hden_pos' hden_le'
    norm_num
  have heq : (5 / 4) / (‖g.ratioUnit (fastExtension D) y.2‖ * (3 / 4)) =
      (5 / 3) / ‖g.ratioUnit (fastExtension D) y.2‖ := by
    field_simp
  exact hstep1.trans (hstep2.trans (le_of_eq heq))

set_option maxHeartbeats 8000000 in
/-- With the inverse slot frozen at a bin value, the charge tail is bounded by a constant of the fixed degree. Source: `08-mixed.tex:1073–1137,1170–1183`. -/
private theorem fastChargeTailSeries_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (Ddeg : ℕ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (p : ℤ)
      (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
      (pt : MixedCoefficientPoint S) (s : ℂ),
      ‖fastAmplitudes pt‖ ≤ 2 * κ.amplitude →
      ‖pt.2.2.1‖ < 2 * κ.state →
      ‖pt.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 2 * κ.slot) →
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ →
      ‖s‖ ≤ (2 : ℝ) ^ (2 - p) →
      (hν : ∃ j : ℕ, (j : ℝ) = ν) →
      ‖fastChargeTailSeries Ddeg (fastGevreyDegree κ.gevrey p) hν.choose
        (fastSlotAt g y.1 .shift trivial) (fastLDValue g y.1)
        (fastSlotAt g y.1 .charge trivial) s
        (fastPoleQuotient g y.1 y.2) pt‖ ≤ M₀ := by
  classical
  by_cases hν0 : ∃ j : ℕ, (j : ℝ) = ν
  · set Rr : ℝ := (Fintype.card (FastSlotIndex g) : ℝ) + 1 with hRr
    have hRr1 : 1 ≤ Rr := by
      have := (Nat.cast_nonneg (α := ℝ) (Fintype.card (FastSlotIndex g))); linarith
    obtain ⟨maj, hmaj0, hsum, hbd⟩ := κ.endpoint_gevrey hν0.choose Rr hRr1
    set G : (MixedFastIndex S × MixedFastIndex S) × ℕ → ℝ := fun z =>
      maj z.1 z.2 * (2 * κ.amplitude) ^ (additiveFastDegree z.1.1 + additiveFastDegree z.1.2) *
        Rr ^ z.2 with hGdef
    have hamp := κ.amplitude_pos
    have hG0 : ∀ z, 0 ≤ G z := fun z => by
      have := hmaj0 z.1 z.2
      simp only [hGdef]; positivity
    set Sm : ℝ := ∑' z, G z with hSm
    have hSm0 : 0 ≤ Sm := tsum_nonneg hG0
    set Hmax : ℝ := (5 / 3) / (2048 * κ.cutoff) with hHmaxdef
    have hHmax_pos : 0 < Hmax := by
      rw [hHmaxdef]
      exact div_pos (by norm_num) (mul_pos (by norm_num) κ.cutoff_pos)
    set Ctail : ℝ := ((Ddeg + 1).factorial : ℝ) +
      ((Ddeg + 2 : ℕ) : ℝ) ^ (Ddeg + 1) * ((Ddeg + 2).factorial : ℝ) *
        (2 : ℝ) ^ (Ddeg + 4) * (5 / 24)
    have hCore : 0 ≤ Hmax ^ (Ddeg + 1) * κ.gevreyRate ^ (Ddeg + 1) :=
      mul_nonneg (pow_nonneg hHmax_pos.le _) (pow_nonneg κ.gevreyRate_pos.le _)
    have hM0 : 0 ≤ Hmax ^ (Ddeg + 1) * κ.gevreyRate ^ (Ddeg + 1) * Sm * Ctail := by
      have hC0 : 0 ≤ Ctail := by positivity
      exact mul_nonneg (mul_nonneg hCore hSm0) hC0
    refine ⟨Hmax ^ (Ddeg + 1) * κ.gevreyRate ^ (Ddeg + 1) * Sm * Ctail, hM0, ?_⟩
    intro p y pt s ha hs hpar hslot hfloor hsle hν
    have hsl := κ.slot_le
    have hsl0 := κ.slot_pos
    have hsmall : ∀ s : FastSlotIndex g, s.1 ≠ .inverse → ‖y.1 (fastSlotEquiv g s)‖ ≤ 1 / 8 := by
      intro s _
      have := hslot (fastSlotEquiv g s)
      linarith
    have hq : ‖fastSlotAt g y.1 .charge trivial‖ ≤ 1 := by
      have := hsmall ⟨.charge, trivial⟩ (by simp)
      simp only [fastSlotAt]; linarith
    have hDv : ‖fastSlotAt g y.1 .shift trivial‖ ≤ 1 := by
      have := hsmall ⟨.shift, trivial⟩ (by simp)
      simp only [fastSlotAt]; linarith
    have hLD : ‖fastLDValue g y.1‖ ≤ Rr := by
      unfold fastLDValue
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ s : FastSlotIndex g, ‖(match s.1 with
          | .shiftNode _ => 1
          | .shiftOrdinary => 1
          | _ => 0 : ℂ) * y.1 (fastSlotEquiv g s)‖ ≤ 1 := by
        intro s
        rcases s with ⟨s1, hs1⟩
        cases s1 with
        | shiftNode l =>
          have := hsmall ⟨.shiftNode l, hs1⟩ (by simp)
          simp only [one_mul]; linarith
        | shiftOrdinary =>
          have := hsmall ⟨.shiftOrdinary, hs1⟩ (by simp)
          simp only [one_mul]; linarith
        | _ => simp
      calc ∑ s : FastSlotIndex g, _ ≤ ∑ _s : FastSlotIndex g, (1 : ℝ) :=
          Finset.sum_le_sum fun s _ => hterm s
        _ = (Fintype.card (FastSlotIndex g) : ℝ) := by simp
        _ ≤ Rr := by linarith
    have hsameChoose : hν.choose = hν0.choose := by
      exact Nat.cast_injective (hν.choose_spec.trans hν0.choose_spec.symm)
    have hroom : ∀ (ell q : ℕ) (μ : MixedFastIndex S × MixedFastIndex S),
        ‖fastEndpointInfinityCoefficient S hν.choose ell q μ (pt.2.2.1, pt.2.2.2)‖ ≤
          κ.gevreyRate ^ q * (q.factorial : ℝ) * maj μ ell := by
      intro ell q μ
      simpa [hsameChoose] using hbd ell q μ _ _ hs hpar
    have hmono : ∀ μ : MixedFastIndex S × MixedFastIndex S,
        ‖fastMonomial (fastAmplitudes pt) (fun t => μ.1 t + μ.2 t)‖ ≤
          (2 * κ.amplitude) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) := by
      intro μ
      have h1 := norm_fastMonomial_le_of_le (fastAmplitudes pt)
        (fun t => μ.1 t + μ.2 t) (A := 2 * κ.amplitude) (fun i => (norm_le_pi_norm _ i).trans ha)
      have h2 : additiveFastDegree (fun t => μ.1 t + μ.2 t) =
          additiveFastDegree μ.1 + additiveFastDegree μ.2 := by
        simp [additiveFastDegree, Finset.sum_add_distrib]
      rwa [h2] at h1
    set Dv := fastSlotAt g y.1 .shift trivial with hDvdef
    set LDv := fastLDValue g y.1 with hLDdef
    have hinner : ∀ i : ℕ, ‖∑' (μ : MixedFastIndex S × MixedFastIndex S) (ell : ℕ),
        iteratedDeriv i (fastInfinityExtension
            (fastEndpointFactor S hν.choose ell μ.1 μ.2 pt.2.2.2 pt.2.2.1)) 0 / (i.factorial : ℂ) *
          fastMonomial (fastAmplitudes pt) (fun t => μ.1 t + μ.2 t) *
          Dv ^ (fastPairSteps S μ - ell) * LDv ^ ell‖ ≤
        κ.gevreyRate ^ i * (i.factorial : ℝ) * Sm := by
      intro i
      have hK0 : 0 ≤ κ.gevreyRate ^ i * (i.factorial : ℝ) := by
        have := κ.gevreyRate_pos; positivity
      rw [hSm, ← tsum_mul_left]
      refine norm_tsum_tsum_le_of_bound (hsum.mul_left _) (fun μ ell => ?_)
      have hc := hroom ell i μ
      have hc' : ‖iteratedDeriv i (fastInfinityExtension
            (fastEndpointFactor S hν.choose ell μ.1 μ.2 pt.2.2.2 pt.2.2.1)) 0 / (i.factorial : ℂ)‖ ≤
          κ.gevreyRate ^ i * (i.factorial : ℝ) * maj μ ell := hc
      have hD1 : ‖Dv ^ (fastPairSteps S μ - ell)‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hDv
      have hL1 : ‖LDv ^ ell‖ ≤ Rr ^ ell := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hLD ell
      rw [norm_mul, norm_mul, norm_mul]
      have hm0 := hmaj0 μ ell
      calc _ ≤ (κ.gevreyRate ^ i * (i.factorial : ℝ) * maj μ ell) *
            (2 * κ.amplitude) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) * 1 * Rr ^ ell := by
            gcongr
            · exact hmono μ
        _ = κ.gevreyRate ^ i * (i.factorial : ℝ) * G (μ, ell) := by simp only [hGdef]; ring
    have hinner' : ∀ i : ℕ, ‖fastChargeInner S hν.choose i Dv LDv pt‖ ≤
        κ.gevreyRate ^ i * (i.factorial : ℝ) * Sm := by
      intro i
      simpa [fastChargeInner] using hinner i
    set Qn := fastGevreyDegree κ.gevrey p with hQn
    set Hq := fastPoleQuotient g y.1 y.2 with hHq
    have hHle : ‖Hq‖ ≤ Hmax := by
      have hu_pos : 0 < ‖g.ratioUnit (fastExtension D) y.2‖ :=
        (mul_pos (by norm_num) κ.cutoff_pos).trans hfloor
      have hunit_ne : g.ratioUnit (fastExtension D) y.2 ≠ 0 := norm_pos_iff.mp hu_pos
      have hrec := fastPoleQuotient_norm_le g Φ κ y hslot hunit_ne
      have hfloor' : 2048 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) y.2‖ := hfloor.le
      calc ‖Hq‖ ≤ (5 / 3) / ‖g.ratioUnit (fastExtension D) y.2‖ := by
            simpa [hHq] using hrec
        _ ≤ (5 / 3) / (2048 * κ.cutoff) :=
            div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) κ.cutoff_pos) hfloor'
        _ = Hmax := by rw [hHmaxdef]
    have hpref : ‖(if hν.choose = 0 then (1 : ℂ) else fastSlotAt g y.1 .charge trivial)‖ ≤ 1 := by
      split_ifs
      · simp
      · exact hq
    have hbound : ‖fastChargeTailSeries Ddeg Qn hν.choose Dv LDv
        (fastSlotAt g y.1 .charge trivial) s Hq pt‖ ≤
        Hmax ^ (Ddeg + 1) * κ.gevreyRate ^ (Ddeg + 1) * Sm * Ctail := by
      by_cases hQempty : Qn ≤ Ddeg + 1
      · have hempty : Finset.Ico (Ddeg + 1) Qn = ∅ := Finset.Ico_eq_empty_of_le hQempty
        rw [fastChargeTailSeries, hempty, Finset.sum_empty, mul_zero, norm_zero]
        exact hM0
      · have hQlt : Ddeg + 1 < Qn := by omega
        have hQpos : 0 < Qn := by omega
        set η : ℝ := ‖s‖ * Hmax * κ.gevreyRate with hηdef
        have hη0 : 0 ≤ η := by
          rw [hηdef]
          exact mul_nonneg (mul_nonneg (norm_nonneg _) hHmax_pos.le) κ.gevreyRate_pos.le
        have hηQ : η * (Qn : ℝ) ≤ 5 / 24 := by
          have hQcast : (Qn : ℝ) ≤ κ.gevrey * (2 : ℝ) ^ p := by
            rw [hQn]
            have hnn : 0 ≤ κ.gevrey * (2 : ℝ) ^ p :=
              mul_nonneg κ.gevrey_pos.le (zpow_nonneg (by norm_num) p)
            simpa [fastGevreyDegree] using Nat.floor_le hnn
          have hpow4 : (2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ p = 4 := by
            have hsumexp : (2 - p) + p = 2 := by ring
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hsumexp]
            norm_num
          have hcancel : (4 : ℝ) * (Hmax * (64 * κ.cutoff)) = 5 / 24 := by
            rw [hHmaxdef]
            have hcut_ne : κ.cutoff ≠ 0 := κ.cutoff_pos.ne'
            field_simp [hcut_ne]
            ring
          calc
            η * (Qn : ℝ) = ‖s‖ * Hmax * κ.gevreyRate * (Qn : ℝ) := by ring
            _ ≤ ‖s‖ * Hmax * κ.gevreyRate * (κ.gevrey * (2 : ℝ) ^ p) := by
                refine mul_le_mul_of_nonneg_left hQcast ?_
                positivity
            _ = ‖s‖ * (Hmax * κ.gevreyRate * κ.gevrey * (2 : ℝ) ^ p) := by ring
            _ ≤ (2 : ℝ) ^ (2 - p) * (Hmax * κ.gevreyRate * κ.gevrey * (2 : ℝ) ^ p) := by
                refine mul_le_mul_of_nonneg_right hsle ?_
                exact mul_nonneg
                  (mul_nonneg (mul_nonneg hHmax_pos.le κ.gevreyRate_pos.le) κ.gevrey_pos.le)
                  (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)
            _ = ((2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ p) * (Hmax * (κ.gevrey * κ.gevreyRate)) := by ring
            _ = 4 * (Hmax * (κ.gevrey * κ.gevreyRate)) := by rw [hpow4]
            _ ≤ 4 * (Hmax * (64 * κ.cutoff)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                exact mul_le_mul_of_nonneg_left κ.gevrey_small hHmax_pos.le
            _ = 5 / 24 := hcancel
        have hhalf : η * (Qn : ℝ) ≤ 1 / 2 := by linarith
        have hηsmall : η ≤ 5 / 24 := by
          have hQ1 : (1 : ℝ) ≤ (Qn : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hQpos
          have hmul : η * 1 ≤ η * (Qn : ℝ) := mul_le_mul_of_nonneg_left hQ1 hη0
          have hle : η ≤ η * (Qn : ℝ) := by simpa using hmul
          exact hle.trans hηQ
        have hsumle :=
          gevrey_shifted_factorial_sum_le (η := η) (Q := Qn) (Ndeg := Ddeg) hη0 hhalf
        have hcoeff : 0 ≤ ((Ddeg + 2 : ℕ) : ℝ) ^ (Ddeg + 1) *
            ((Ddeg + 2).factorial : ℝ) * (2 : ℝ) ^ (Ddeg + 4) := by positivity
        have hterm : ∀ i ∈ Finset.Ico (Ddeg + 1) Qn,
            ‖(s ^ (i - (Ddeg + 1)) * Hq ^ i) * fastChargeInner S hν.choose i Dv LDv pt‖ ≤
              Hmax ^ (Ddeg + 1) * κ.gevreyRate ^ (Ddeg + 1) * Sm *
                (η ^ (i - (Ddeg + 1)) * (i.factorial : ℝ)) := by
          intro i hi
          have hk : (Ddeg + 1) + (i - (Ddeg + 1)) = i :=
            Nat.add_sub_of_le (Finset.mem_Ico.mp hi).1
          have hpowH : Hmax ^ i = Hmax ^ (Ddeg + 1) * Hmax ^ (i - (Ddeg + 1)) := by
            have h := pow_add Hmax (Ddeg + 1) (i - (Ddeg + 1))
            rwa [hk] at h
          have hpowR : κ.gevreyRate ^ i =
              κ.gevreyRate ^ (Ddeg + 1) * κ.gevreyRate ^ (i - (Ddeg + 1)) := by
            have h := pow_add κ.gevreyRate (Ddeg + 1) (i - (Ddeg + 1))
            rwa [hk] at h
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
          calc
            ‖s‖ ^ (i - (Ddeg + 1)) * ‖Hq‖ ^ i * ‖fastChargeInner S hν.choose i Dv LDv pt‖
                ≤ ‖s‖ ^ (i - (Ddeg + 1)) * ‖Hq‖ ^ i *
                    (κ.gevreyRate ^ i * (i.factorial : ℝ) * Sm) := by
                  refine mul_le_mul_of_nonneg_left (hinner' i) ?_
                  positivity
            _ ≤ ‖s‖ ^ (i - (Ddeg + 1)) * Hmax ^ i *
                  (κ.gevreyRate ^ i * (i.factorial : ℝ) * Sm) := by
                  have hA : ‖s‖ ^ (i - (Ddeg + 1)) * ‖Hq‖ ^ i ≤
                      ‖s‖ ^ (i - (Ddeg + 1)) * Hmax ^ i :=
                    mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (norm_nonneg _) hHle i)
                      (pow_nonneg (norm_nonneg _) _)
                  exact mul_le_mul_of_nonneg_right hA
                    (mul_nonneg
                      (mul_nonneg (pow_nonneg κ.gevreyRate_pos.le _) (Nat.cast_nonneg _)) hSm0)
            _ = Hmax ^ (Ddeg + 1) * κ.gevreyRate ^ (Ddeg + 1) * Sm *
                  (η ^ (i - (Ddeg + 1)) * (i.factorial : ℝ)) := by
                  rw [hpowH, hpowR, hηdef]
                  ring
        rw [fastChargeTailSeries, norm_mul]
        calc
          ‖(if hν.choose = 0 then (1 : ℂ) else fastSlotAt g y.1 .charge trivial)‖ *
              ‖∑ i ∈ Finset.Ico (Ddeg + 1) Qn,
                (s ^ (i - (Ddeg + 1)) * Hq ^ i) *
                  fastChargeInner S hν.choose i Dv LDv pt‖
              ≤ 1 * ∑ i ∈ Finset.Ico (Ddeg + 1) Qn,
                  ‖(s ^ (i - (Ddeg + 1)) * Hq ^ i) *
                    fastChargeInner S hν.choose i Dv LDv pt‖ := by
                refine mul_le_mul hpref (norm_sum_le _ _) (norm_nonneg _) zero_le_one
          _ ≤ 1 * ∑ i ∈ Finset.Ico (Ddeg + 1) Qn,
                Hmax ^ (Ddeg + 1) * κ.gevreyRate ^ (Ddeg + 1) * Sm *
                  (η ^ (i - (Ddeg + 1)) * (i.factorial : ℝ)) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) zero_le_one
          _ = Hmax ^ (Ddeg + 1) * κ.gevreyRate ^ (Ddeg + 1) * Sm *
                ∑ i ∈ Finset.Ico (Ddeg + 1) Qn,
                  η ^ (i - (Ddeg + 1)) * (i.factorial : ℝ) := by
                rw [one_mul, ← Finset.mul_sum]
          _ ≤ Hmax ^ (Ddeg + 1) * κ.gevreyRate ^ (Ddeg + 1) * Sm *
                (((Ddeg + 1).factorial : ℝ) +
                  ((Ddeg + 2 : ℕ) : ℝ) ^ (Ddeg + 1) * ((Ddeg + 2).factorial : ℝ) *
                    (2 : ℝ) ^ (Ddeg + 4) * η) := by
                refine mul_le_mul_of_nonneg_left hsumle (mul_nonneg hCore hSm0)
          _ ≤ Hmax ^ (Ddeg + 1) * κ.gevreyRate ^ (Ddeg + 1) * Sm * Ctail := by
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCore hSm0)
                exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hηsmall hcoeff)
    simpa [← hQn, ← hDvdef, ← hLDdef, ← hHq] using hbound
  · refine ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ hν => (hν0 hν).elim⟩

set_option maxHeartbeats 8000000 in
/-- The word jet of the retirement tail is bounded independently of the bin when the inverse slot
is at most the bin value. A small clock shift stays inside the doubled rooms, and the tail series
uses that bin value rather than the shifted inverse slot. Source: `08-mixed.tex:1073–1137,1130–1135`. -/
private theorem fastRetirementTail_jet_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (Ddeg : ℕ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (p : ℤ)
      (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n),
      y.2 ∈ (fastChartData A).ordinaryDomain →
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ ≤ 7 / 4 * κ.amplitude →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ < 7 / 4 * κ.state →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 - complexify S.parameterCenter‖ <
        7 / 4 * κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 7 / 4 * κ.slot) →
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ →
      ‖y.1 ((fastPoleRatio g (fastExtension D)).inverseSlot)‖ ≤ (2 : ℝ) ^ (2 - p) →
      ‖mixedOutputJet C (fastRetirementTail g Φ κ.gevrey ν p y hν Ddeg) word 0‖ ≤ M₀ := by
  obtain ⟨Mseries, hMseries, hseries⟩ := fastChargeTailSeries_le g Φ κ ν Ddeg
  obtain ⟨K₀, hK₀, hjet⟩ := norm_mixedOutputJet_le C word
  let B : ℝ := max |fastChargeWeight ν| |(fastOmega S : ℝ)|
  let ρs : ℝ := min (1 / 64) (Real.log (9 / 8) / (B + 1))
  let ρ : ℝ := min ρs (min (κ.amplitude / 8) (min (κ.state / 4) (κ.parameter / 4)))
  have hlog : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
  have hρs : 0 < ρs := lt_min (by norm_num) (div_pos hlog (by positivity))
  have hρ : 0 < ρ := by
    change 0 < min ρs (min (κ.amplitude / 8) (min (κ.state / 4) (κ.parameter / 4)))
    exact lt_min hρs (lt_min (div_pos κ.amplitude_pos (by norm_num))
      (lt_min (div_pos κ.state_pos (by norm_num)) (div_pos κ.parameter_pos (by norm_num))))
  have hρs' : ρ ≤ ρs := min_le_left _ _
  have hρamp : ρ ≤ κ.amplitude / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hρstate : ρ ≤ κ.state / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρparam : ρ ≤ κ.parameter / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρsmall : ρ ≤ 1 / 64 := hρs'.trans (min_le_left _ _)
  have hρlog : ρ ≤ Real.log (9 / 8) / (B + 1) := hρs'.trans (min_le_right _ _)
  have hBρ : B * ρ ≤ Real.log (9 / 8) := by
    have h' : ρ * (B + 1) ≤ Real.log (9 / 8) := (le_div_iff₀ (by positivity)).mp hρlog
    calc B * ρ ≤ (B + 1) * ρ := by nlinarith
      _ = ρ * (B + 1) := by ring
      _ ≤ Real.log (9 / 8) := h'
  have hExp : Real.exp (B * ρ) ≤ 9 / 8 := by
    calc Real.exp (B * ρ) ≤ Real.exp (Real.log (9 / 8)) := Real.exp_le_exp.mpr hBρ
      _ = 9 / 8 := Real.exp_log (by norm_num)
  have hfactor : (1 + ρ) * Real.exp (B * ρ) < 8 / 7 := by
    calc (1 + ρ) * Real.exp (B * ρ) ≤ (1 + (1 / 64 : ℝ)) * (9 / 8) := by
          gcongr
      _ < 8 / 7 := by norm_num
  refine ⟨K₀ * Mseries / ρ ^ word.length, by positivity, ?_⟩
  intro p y hOrd hAmp hState hParam hSlots hFloor hsBin
  let Shift := (ℂ × ℂ) × MixedCoefficientPoint S
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  let U := fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
    κ.parameter ν true p
  let V := {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × Shift |
    q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
      ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2),
        fastCoefficientPoint (fastChartData A) q.1.2 + q.2.2) ∈ U}
  have hU : IsOpen U :=
    fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
      κ.parameter ν true p
  have hF : AnalyticOnNhd ℂ
      (fun q => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p q.1 q.2) U := by
    simpa [U] using fastBaseValueAt_analytic_joint g Φ κ ν true p
  have hshift := analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p hU hF
  have hV : IsOpen V ∧ AnalyticOnNhd ℂ
      (fun q => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p q.1 q.2) V := by
    simpa [V, U] using hshift
  have hShiftBound (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
      (hz : ∀ t, ‖z t‖ ≤ 7 / 4 * κ.slot) (v : Shift) (hv : ‖v‖ < ρ) :
      (∀ t, ‖fastSlotShift g (fastOmega S : ℝ) ν v.1 z t‖ < 2 * κ.slot) ∧
        ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2 + v.2)‖ ≤ 2 * κ.amplitude ∧
        ‖(fastCoefficientPoint (fastChartData A) y.2 + v.2).2.2.1‖ < 2 * κ.state ∧
        ‖(fastCoefficientPoint (fastChartData A) y.2 + v.2).2.2.2 -
            complexify S.parameterCenter‖ < 2 * κ.parameter ∧
        ((fastSlotShift g (fastOmega S : ℝ) ν v.1 z, y.2),
          fastCoefficientPoint (fastChartData A) y.2 + v.2) ∈ U := by
    have hvclock : ∀ c : Fin 2, ‖fastClockShift v.1 c‖ ≤ ρ := by
      intro c
      unfold fastClockShift
      split_ifs with hc
      · exact (norm_fst_le v.1).trans ((norm_fst_le v).trans hv.le)
      · exact (norm_snd_le v.1).trans ((norm_fst_le v).trans hv.le)
    let z' := fastSlotShift g (fastOmega S : ℝ) ν v.1 z
    let pt := fastCoefficientPoint (fastChartData A) y.2
    let pt' := pt + v.2
    have hSlots' : ∀ t, ‖z' t‖ < 2 * κ.slot := by
      intro t
      simpa [z'] using fast_slotShift_norm_lt_two g κ ν ρ B hρ.le
        (by simp [B]) (by simp [B]) hfactor z hz v.1 hvclock t
    have hAmpPert : ‖fastAmplitudes pt'‖ ≤ ‖fastAmplitudes pt‖ + ρ := by
      calc ‖fastAmplitudes pt'‖ = ‖fastAmplitudes pt + fastAmplitudes v.2‖ := by
            simp only [pt', fast_amplitudes_add]
        _ ≤ ‖fastAmplitudes pt‖ + ‖fastAmplitudes v.2‖ := norm_add_le _ _
        _ ≤ ‖fastAmplitudes pt‖ + ‖v.2‖ := add_le_add_right (fast_amplitudes_norm_le _) _
        _ ≤ ‖fastAmplitudes pt‖ + ρ := add_le_add_right ((norm_snd_le v).trans hv.le) _
    have hAmp' : ‖fastAmplitudes pt'‖ < 2 * κ.amplitude := by
      calc ‖fastAmplitudes pt'‖ ≤ 7 / 4 * κ.amplitude + ρ := hAmpPert.trans (add_le_add_left hAmp ρ)
        _ ≤ 7 / 4 * κ.amplitude + κ.amplitude / 8 := add_le_add_right hρamp _
        _ < 2 * κ.amplitude := by nlinarith [κ.amplitude_pos]
    have hstatePert : ‖v.2.2.2.1‖ ≤ ρ := by
      calc ‖v.2.2.2.1‖ ≤ ‖v.2.2.2‖ := norm_fst_le _
        _ ≤ ‖v.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2‖ := norm_snd_le _
        _ ≤ ‖v‖ := norm_snd_le v
        _ ≤ ρ := hv.le
    have hstate' : ‖pt'.2.2.1‖ < 2 * κ.state := by
      have hstateTriangle : ‖pt'.2.2.1‖ ≤ ‖pt.2.2.1‖ + ‖v.2.2.2.1‖ := by
        simpa [pt'] using (norm_add_le pt.2.2.1 v.2.2.2.1)
      calc ‖pt'.2.2.1‖ ≤ ‖pt.2.2.1‖ + ‖v.2.2.2.1‖ := hstateTriangle
        _ < 7 / 4 * κ.state + ρ := add_lt_add_of_lt_of_le hState hstatePert
        _ ≤ 2 * κ.state := by nlinarith [hρstate]
    have hparamPert : ‖v.2.2.2.2‖ ≤ ρ := by
      calc ‖v.2.2.2.2‖ ≤ ‖v.2.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2.2‖ := norm_snd_le _
        _ ≤ ‖v.2‖ := norm_snd_le _
        _ ≤ ‖v‖ := norm_snd_le v
        _ ≤ ρ := hv.le
    have hparam' : ‖pt'.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter := by
      have hsplit : pt'.2.2.2 - complexify S.parameterCenter =
          (pt.2.2.2 - complexify S.parameterCenter) + (v.2).2.2.2 := by
        change (pt.2.2.2 + (v.2).2.2.2) - complexify S.parameterCenter = _
        abel
      rw [hsplit]
      calc ‖(pt.2.2.2 - complexify S.parameterCenter) + v.2.2.2.2‖ ≤
            ‖pt.2.2.2 - complexify S.parameterCenter‖ + ‖v.2.2.2.2‖ := norm_add_le _ _
        _ < 7 / 4 * κ.parameter + ρ := add_lt_add_of_lt_of_le hParam hparamPert
        _ ≤ 2 * κ.parameter := by nlinarith [hρparam]
    let Qratio := fastPoleRatio g (fastExtension D)
    have hN' : ‖∑ t, Qratio.numerator t y.2 * z' t‖ ≤ 1 / 4 := by
      exact (fastPoleRatio_corrections_small g Φ κ (fastExtension D) z'
        (fun t => (hSlots' t).le) y.2).1
    have hunit : Qratio.unit y.2 ≠ 0 := by
      have hFloor' : 2048 * κ.cutoff < ‖Qratio.unit y.2‖ := by
        simpa [Qratio, fastPoleRatio] using hFloor
      intro hzero
      rw [hzero, norm_zero] at hFloor'
      have := κ.cutoff_pos
      nlinarith
    have hfactorNonzero : (1 : ℂ) + ∑ t, Qratio.numerator t y.2 * z' t ≠ 0 := by
      intro hzero
      have hsum : ∑ t, Qratio.numerator t y.2 * z' t = -1 := by
        linear_combination hzero
      have hnorm := hN'
      rw [hsum, norm_neg, norm_one] at hnorm
      norm_num at hnorm
    have hjoint : ((z', y.2), pt') ∈ U := by
      refine ⟨hOrd, hAmp', hstate', hparam', hSlots', ?_, ?_, hFloor⟩
      · simpa [Qratio, fastPoleRatio] using mul_ne_zero hunit hfactorNonzero
      · intro hfalse
        cases hfalse
    exact ⟨hSlots', hAmp'.le, hstate', hparam', by simpa [z', pt'] using hjoint⟩
  let f : Shift → ℂ := fun v => fastRetirementTail g Φ κ.gevrey ν p y hν Ddeg v
  let Uslice : Set (ℂ × Shift) := {r | ‖r.1‖ < κ.slot ∧ r.2 ∈ Metric.ball 0 ρ}
  have hUslice : IsOpen Uslice := by
    have h1 : IsOpen {r : ℂ × Shift | r.1 ∈ Metric.ball (0 : ℂ) κ.slot} :=
      Metric.isOpen_ball.preimage continuous_fst
    have h2 : IsOpen {r : ℂ × Shift | r.2 ∈ Metric.ball (0 : Shift) ρ} :=
      Metric.isOpen_ball.preimage continuous_snd
    have hEq : Uslice = {r : ℂ × Shift | r.1 ∈ Metric.ball (0 : ℂ) κ.slot} ∩
        {r : ℂ × Shift | r.2 ∈ Metric.ball (0 : Shift) ρ} := by
      ext r
      simp [Uslice, Metric.mem_ball, dist_zero_right]
    rw [hEq]
    exact h1.inter h2
  have hSliceAn : AnalyticOnNhd ℂ
      (fun q : ℂ × Shift =>
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
          (Function.update y.1 i0 q.1, y.2) q.2) Uslice := by
    let emb : ℂ × Shift →
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × Shift :=
      fun r => ((Function.update y.1 i0 r.1, y.2), r.2)
    have hemb : AnalyticOnNhd ℂ emb Set.univ := by
      intro q _hq
      have hupd : AnalyticAt ℂ (fun r : ℂ × Shift => Function.update y.1 i0 r.1) q := by
        rw [analyticAt_pi_iff]
        intro s
        by_cases hs : s = i0
        · have hfun : (fun r : ℂ × Shift => Function.update y.1 i0 r.1 s) = fun r => r.1 := by
            funext r
            rw [hs]
            exact Function.update_self i0 r.1 y.1
          rw [hfun]
          exact analyticAt_fst
        · have hfun : (fun r : ℂ × Shift => Function.update y.1 i0 r.1 s) = fun _ => y.1 s := by
            funext r
            exact Function.update_of_ne hs r.1 y.1
          rw [hfun]
          exact analyticAt_const
      exact (hupd.prod (analyticAt_const (v := y.2))).prod analyticAt_snd
    have hmaps : Set.MapsTo emb Uslice V := by
      intro q hq
      have ht : ‖q.1‖ < κ.slot := hq.1
      have hv : q.2 ∈ Metric.ball (0 : Shift) ρ := hq.2
      have hvn : ‖q.2‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hv
      let zupd := Function.update y.1 i0 q.1
      have hzupd : ∀ s, ‖zupd s‖ ≤ 7 / 4 * κ.slot := by
        intro s
        by_cases hs : s = i0
        · have h74 : κ.slot ≤ 7 / 4 * κ.slot := by nlinarith [κ.slot_pos]
          have hle : ‖q.1‖ ≤ 7 / 4 * κ.slot := le_trans ht.le h74
          simpa [zupd, hs, Function.update_self] using hle
        · simpa [zupd, Function.update_of_ne hs] using hSlots s
      have hbnd := hShiftBound zupd hzupd q.2 hvn
      refine ⟨hOrd, ?_⟩
      simpa [emb, zupd, V] using hbnd.2.2.2.2
    have hcomp := hV.2.comp (hemb.mono (Set.subset_univ Uslice)) hmaps
    refine hcomp.congr hUslice ?_
    intro q _
    rfl
  have hderiv (n : ℕ) : AnalyticOnNhd ℂ
      (fun v : Shift => iteratedDeriv n (fun t : ℂ =>
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
          (Function.update y.1 i0 t, y.2) v) 0) (Metric.ball 0 ρ) := by
    have hparam := analyticOnNhd_param_iteratedDeriv hUslice hSliceAn n
    have hincl : AnalyticOnNhd ℂ (fun v : Shift => ((0 : ℂ), v)) (Metric.ball 0 ρ) :=
      fun _ _ => (analyticAt_const (v := (0 : ℂ))).prod analyticAt_id
    have h0mem : ∀ v ∈ Metric.ball (0 : Shift) ρ, ((0 : ℂ), v) ∈ Uslice := by
      intro v hv
      refine ⟨?_, hv⟩
      simpa [Metric.mem_ball, dist_zero_right] using κ.slot_pos
    have hcomp := hparam.comp hincl h0mem
    refine hcomp.congr Metric.isOpen_ball ?_
    intro v _
    rfl
  have hpoly : AnalyticOnNhd ℂ (fun v : Shift =>
      ∑ k ∈ Finset.range (fastGevreyDegree κ.gevrey p - (Ddeg + 1)),
        iteratedDeriv (k + (Ddeg + 1)) (fun t : ℂ =>
          fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
            (Function.update y.1 i0 t, y.2) v) 0 /
          ((k + (Ddeg + 1)).factorial : ℂ) * (y.1 i0) ^ k) (Metric.ball 0 ρ) := by
    let term : ℕ → Shift → ℂ := fun k v =>
      iteratedDeriv (k + (Ddeg + 1)) (fun t : ℂ =>
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
          (Function.update y.1 i0 t, y.2) v) 0 /
        ((k + (Ddeg + 1)).factorial : ℂ) * (y.1 i0) ^ k
    have hsumFun : AnalyticOnNhd ℂ
        (∑ k ∈ Finset.range (fastGevreyDegree κ.gevrey p - (Ddeg + 1)), term k)
        (Metric.ball 0 ρ) := by
      refine Finset.analyticOnNhd_sum
        (Finset.range (fastGevreyDegree κ.gevrey p - (Ddeg + 1))) ?_
      intro k _
      have hmul :=
        (analyticOnNhd_const
          (v := (y.1 i0) ^ k / ((k + (Ddeg + 1)).factorial : ℂ)) :
          AnalyticOnNhd ℂ
            (fun _ : Shift => (y.1 i0) ^ k / ((k + (Ddeg + 1)).factorial : ℂ))
            (Metric.ball 0 ρ)).mul (hderiv (k + (Ddeg + 1)))
      refine hmul.congr Metric.isOpen_ball ?_
      intro v _
      simp only [term]
      have hfac : ((k + (Ddeg + 1)).factorial : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (k + (Ddeg + 1))
      field_simp [hfac]
    refine hsumFun.congr Metric.isOpen_ball ?_
    intro v _
    rw [Finset.sum_apply]
  have htailAn : AnalyticOnNhd ℂ f (Metric.ball 0 ρ) := by
    refine hpoly.congr Metric.isOpen_ball ?_
    intro v _
    have hEq := (fastRetirementTail_eq_deriv g Φ κ.cutoff κ.gevrey ν p y v hν Ddeg).symm
    have hi0 : i0 = (fastPoleRatio g (fastExtension D)).inverseSlot := rfl
    rw [← hi0] at hEq
    change ∑ k ∈ Finset.range (fastGevreyDegree κ.gevrey p - (Ddeg + 1)),
        iteratedDeriv (k + (Ddeg + 1)) (fun t : ℂ =>
          fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p
            (Function.update y.1 i0 t, y.2) v) 0 /
          ((k + (Ddeg + 1)).factorial : ℂ) * (y.1 i0) ^ k = f v
    simpa [f] using hEq
  have hBound : ∀ v ∈ Metric.ball (0 : Shift) ρ, ‖f v‖ ≤ Mseries := by
    intro v hv
    have hvn : ‖v‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    rcases hShiftBound y.1 hSlots v hvn with ⟨hslot', hamp', hstate', hparam', _hmem⟩
    let z := fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1
    have hfval : f v =
        fastChargeTailSeries Ddeg (fastGevreyDegree κ.gevrey p) hν.choose
          (fastSlotAt g z .shift trivial) (fastLDValue g z)
          (fastSlotAt g z .charge trivial) (y.1 i0)
          (fastPoleQuotient g z y.2)
          (fastCoefficientPoint (fastChartData A) y.2 + v.2) := by
      simp [f, fastRetirementTail, z, i0]
    rw [hfval]
    exact hseries p (z, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2) (y.1 i0)
      hamp' hstate' hparam' (fun t => (hslot' t).le) hFloor (by simpa [i0] using hsBin) hν
  have hjetBound := hjet f ρ Mseries hρ htailAn hBound
  simpa [f] using hjetBound

set_option maxHeartbeats 8000000 in
/-- Taylor coefficients of the tail jet that skip the inverse slot obey a bin-independent Cauchy bound
on the narrow room. The inverse slot stays at its room value. Source: `08-mixed.tex:1073–1137,1130–1135`. -/
private theorem fastRetirementTail_coeff_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (Ddeg : ℕ) :
    ∃ (M₀ ρ : ℝ), 0 ≤ M₀ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (p : ℤ)
        (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
        (β : Fin (Fintype.card (FastSlotIndex g)) → ℕ),
        y ∈ fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
          ν true p →
        ‖y.1 ((fastPoleRatio g (fastExtension D)).inverseSlot)‖ ≤ (2 : ℝ) ^ (2 - p) →
        β ((fastPoleRatio g (fastExtension D)).inverseSlot) = 0 →
        ‖smallTaylorCoeff
            (fun z => mixedOutputJet C (fastRetirementTail g Φ κ.gevrey ν p z hν Ddeg) word 0)
            y β‖ ≤ M₀ * ρ⁻¹ ^ (∑ t, β t) := by
  obtain ⟨Mjet, hMjet, hjet⟩ := fastRetirementTail_jet_bound g Φ κ word ν hν Ddeg
  let ρCauchy : ℝ := min 1 ((3 / 4) * κ.slot)
  have hρpos : 0 < ρCauchy := lt_min (by norm_num) (mul_pos (by norm_num) κ.slot_pos)
  have hρle : ρCauchy ≤ 1 := min_le_left _ _
  have hρslot : ρCauchy ≤ (3 / 4) * κ.slot := min_le_right _ _
  refine ⟨Mjet, ρCauchy, hMjet, hρpos, hρle, ?_⟩
  intro p y β hy hsBin hβ
  let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
  let c0 : ℂ := y.1 i0
  let W74 := fastPresWideRoom g (fastChartData A) Φ κ.cutoff
    (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter) ν true p
  let v : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
    fun z => mixedOutputJet C (fastRetirementTail g Φ κ.gevrey ν p z hν Ddeg) word 0
  have hW74open : IsOpen W74 :=
    fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff
      (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter) ν true p
  have hv : AnalyticOnNhd ℂ v W74 :=
    fastRetirementTail_chart_analytic g Φ κ word ν hν p Ddeg
  have hyW : y ∈ W74 := fastPresNarrow_sub_chartRoom g Φ κ ν p hy
  have hy0 := hy
  simp only [fastPresRoom, Set.mem_setOf_eq] at hy0
  rcases hy0 with ⟨hOrd, hAmp, hState, hParam, hSlots, -, -, hFloor⟩
  let roomG : Set ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :=
    {z | (Function.update z.1 i0 c0, z.2) ∈ W74}
  have hroomG : IsOpen roomG :=
    hW74open.preimage (fast_coord_update_continuous i0 c0)
  have hG : AnalyticOnNhd ℂ
      (fun z => v (Function.update z.1 i0 c0, z.2)) roomG := by
    intro z hz
    have hclampAt : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          (Function.update w.1 i0 c0, w.2)) z :=
      AnalyticAt.prod
        (AnalyticAt.comp_of_eq ((fast_coord_update_analytic i0 c0) z.1 (Set.mem_univ _))
          analyticAt_fst rfl)
        analyticAt_snd
    exact AnalyticAt.comp_of_eq (hv _ hz) hclampAt rfl
  have hpoly : ∀ z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      z.2 = y.2 → (∀ t, ‖z.1 t - y.1 t‖ ≤ ρCauchy) →
        (Function.update z.1 i0 c0, z.2) ∈ W74 ∧
          ‖v (Function.update z.1 i0 c0, z.2)‖ ≤ Mjet := by
    intro z hz2 hdist
    let zc := Function.update z.1 i0 c0
    have hslotLt : ∀ t, ‖zc t‖ < 7 / 4 * κ.slot := by
      intro t
      by_cases ht : t = i0
      · have hlt : ‖c0‖ < κ.slot := by simpa [c0, ht] using hSlots i0
        have h74 : ‖c0‖ < 7 / 4 * κ.slot := lt_trans hlt (by nlinarith [κ.slot_pos])
        simpa [zc, ht, Function.update_self] using h74
      · have htri : ‖z.1 t‖ ≤ ‖y.1 t‖ + ‖z.1 t - y.1 t‖ := by
          have hsum : y.1 t + (z.1 t - y.1 t) = z.1 t := by ring
          have hnorm := norm_add_le (y.1 t) (z.1 t - y.1 t)
          rw [hsum] at hnorm
          exact hnorm
        have hlt : ‖z.1 t‖ < 7 / 4 * κ.slot := by
          calc ‖z.1 t‖ ≤ ‖y.1 t‖ + ‖z.1 t - y.1 t‖ := htri
            _ < κ.slot + ρCauchy := add_lt_add_of_lt_of_le (hSlots t) (hdist t)
            _ ≤ 7 / 4 * κ.slot := by linarith [hρslot]
        simpa [zc, Function.update_of_ne ht] using hlt
    have hslot2 : ∀ t, ‖zc t‖ ≤ 2 * κ.slot := by
      intro t
      exact (hslotLt t).le.trans (by nlinarith [κ.slot_pos])
    let Qratio := fastPoleRatio g (fastExtension D)
    have hnum : g.ratioUnit (fastExtension D) y.2 *
        (1 + ∑ t, Qratio.numerator t y.2 * zc t) ≠ 0 := by
      have hcorr := fastPoleRatio_corrections_small g Φ κ (fastExtension D) zc hslot2 y.2
      have hN' : ‖∑ t, Qratio.numerator t y.2 * zc t‖ ≤ 1 / 4 := by
        simpa [Qratio] using hcorr.1
      have hfactor_ne : (1 : ℂ) + ∑ t, Qratio.numerator t y.2 * zc t ≠ 0 := by
        intro h0
        have hsum : ∑ t, Qratio.numerator t y.2 * zc t = -1 := by linear_combination h0
        have hnorm := hN'
        rw [hsum, norm_neg, norm_one] at hnorm
        norm_num at hnorm
      have hunit_ne : g.ratioUnit (fastExtension D) y.2 ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hFloor
        nlinarith [κ.cutoff_pos]
      simpa [Qratio] using mul_ne_zero hunit_ne hfactor_ne
    have hmem : (zc, z.2) ∈ W74 := by
      simp only [W74, fastPresWideRoom]
      refine ⟨by simpa [hz2] using hOrd, ?_, ?_, ?_, ?_, ?_, ?_, by simpa [hz2] using hFloor⟩
      · have heq : 2 * (7 / 8 * κ.amplitude) = 7 / 4 * κ.amplitude := by ring
        rw [heq, hz2]
        exact lt_trans hAmp (by nlinarith [κ.amplitude_pos])
      · have heq : 2 * (7 / 8 * κ.state) = 7 / 4 * κ.state := by ring
        rw [heq, hz2]
        exact lt_trans hState (by nlinarith [κ.state_pos])
      · have heq : 2 * (7 / 8 * κ.parameter) = 7 / 4 * κ.parameter := by ring
        rw [heq, hz2]
        exact lt_trans hParam (by nlinarith [κ.parameter_pos])
      · intro t
        have heq : 2 * (7 / 8 * κ.slot) = 7 / 4 * κ.slot := by ring
        rw [heq]
        exact hslotLt t
      · simpa [zc, hz2, Qratio, fastPoleRatio] using hnum
      · intro hs
        cases hs
    have hAmpLe : ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) z.2)‖ ≤
        7 / 4 * κ.amplitude := by
      rw [hz2]
      exact hAmp.le.trans (by nlinarith [κ.amplitude_pos])
    have hState74 : ‖(fastCoefficientPoint (fastChartData A) z.2).2.2.1‖ < 7 / 4 * κ.state := by
      rw [hz2]
      exact lt_trans hState (by nlinarith [κ.state_pos])
    have hParam74 : ‖(fastCoefficientPoint (fastChartData A) z.2).2.2.2 -
        complexify S.parameterCenter‖ < 7 / 4 * κ.parameter := by
      rw [hz2]
      exact lt_trans hParam (by nlinarith [κ.parameter_pos])
    have hFloorZ : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) z.2‖ := by
      simpa [hz2] using hFloor
    have hsClamp : ‖zc i0‖ ≤ (2 : ℝ) ^ (2 - p) := by
      simpa [zc, c0, Function.update_self] using hsBin
    have hnorm : ‖v (zc, z.2)‖ ≤ Mjet :=
      hjet p (zc, z.2) (by simpa [hz2] using hOrd) hAmpLe hState74 hParam74
        (fun t => (hslotLt t).le) hFloorZ (by simpa [i0] using hsClamp)
    exact ⟨by simpa [zc] using hmem, by simpa [zc] using hnorm⟩
  have hle := smallTaylorCoeff_norm_le hroomG hG hρpos hpoly β
  have hβ0 : β i0 = 0 := by simpa [i0] using hβ
  have heq := smallTaylorCoeff_freeze_coord hW74open hv i0 c0 hyW (by simp [c0]) β hβ0
  rw [← heq]
  simpa [v] using hle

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

set_option maxHeartbeats 8000000 in
/-- At retirement, the inverse-slot power of the tail extraction is at most a constant times
the dropped exponentials of degree `Ddeg`: the full power `Ddeg + 1` of the current inverse slot is a
Taylor-remainder dropped pair. Source: `08-mixed.tex:646–675,1152–1183`. -/
private theorem fastRetirementTail_extract_charge {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (hν0 : 0 ≤ ν)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (j : ℕ) (hj : j < m) (hjRet : j = g.retirementNode.val)
    (α : Space j) (cut : ℝ) (Ddeg : ℕ) :
    ∃ (Nw : ℕ) (Cst ρ : ℝ), 0 ≤ Cst ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (p : ℤ) (x : ComplexSpace (n + k)) (W : ℝ), 1 ≤ W →
        (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).pointAt j x ∈
          fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
            ν true p →
        binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
        (∀ t, (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).Current j t →
          ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).argument t x‖ ≤ ρ / 4) →
        (∀ t, ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0).shifted (j + 1) t x‖ ≤
          W) →
        let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0
        let narrow := fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
          κ.parameter ν true p
        let hnarrow : IsOpen narrow :=
          fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
            κ.parameter ν true p
        let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
        let tail : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
          fun y => mixedOutputJet C (fastRetirementTail g Φ κ.gevrey ν p y hν Ddeg) word 0
        let htail : AnalyticOnNhd ℂ tail narrow :=
          (fastRetirementTail_chart_analytic g Φ κ word ν hν p Ddeg).mono
            (fastPresNarrow_sub_chartRoom g Φ κ ν p)
        let powTail : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
          fun y => y.1 i0 ^ (Ddeg + 1) * tail y
        let hpow : AnalyticOnNhd ℂ powTail narrow := slotPow_mul_analytic htail i0 (Ddeg + 1)
        ‖(P.withRoomValue narrow hnarrow powTail hpow).extract j hj.le α x‖ ≤
          Cst * (W / ρ) ^ Nw *
            ∑ q ∈ P.droppedPairs j hj α cut Ddeg,
              ‖Complex.exp (-((P.nodeExponent j hj (q.1 + q.2) : ℝ) : ℂ) *
                flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν0
  obtain ⟨Mjet, ρ, hMjet, hρpos, hρle, hcoeff⟩ :=
    fastRetirementTail_coeff_le g Φ κ word ν hν Ddeg
  let matchSet := (P.matches_finite' j hj.le α).toFinset
  let Nw : ℕ := matchSet.sup (fun β => ∑ t, β t) + (Ddeg + 1)
  let Cst : ℝ := Mjet
  have hCst : 0 ≤ Cst := hMjet
  refine ⟨Nw, Cst, ρ, hCst, hρpos, hρle, ?_⟩
  intro p x W hW hpt hbin _harg hshift
  intro P narrow hnarrow i0 tail htail powTail hpow
  let c0 : ℂ := (P.pointAt j x).1 i0
  have hcur : P.Current j i0 := by
    have hfirst := fast_inverse_slot_firstIndex g ν hν0
    unfold FlagPresentation.Current
    rw [hfirst, hjRet]
  have hnotE : ¬ P.Early j i0 := P.not_early_of_current j i0 hcur
  have hc0arg : c0 = P.argument i0 x := by
    simp [c0, FlagPresentation.pointAt, hnotE]
  have hc0bin : ‖c0‖ ≤ (2 : ℝ) ^ (2 - p) := by
    rw [hc0arg]
    simpa [P, i0] using fast_inverse_argument_bin_le g ν hν0 p x hbin
  have hc0shift : c0 = P.shifted j i0 x := by
    rw [hc0arg]
    exact P.argument_eq_shifted' j i0 hnotE x
  have hfac :
      (P.withRoomValue narrow hnarrow powTail hpow).extract j hj.le α x =
        c0 ^ (Ddeg + 1) *
          (P.withRoomValue narrow hnarrow tail htail).extract j hj.le α x := by
    simpa [P, narrow, hnarrow, i0, tail, htail, powTail, hpow, c0] using
      fastRetirement_powTail_factor g Φ κ word ν hν0 hν p Ddeg j hj hjRet α x hpt
  let Qt := P.withRoomValue narrow hnarrow tail htail
  have hfin : (Qt.matches_finite' j hj.le α).toFinset = matchSet := by
    dsimp only [Qt, matchSet]
    rfl
  have hexT : Qt.extract j hj.le α x =
      ∑ β ∈ matchSet, smallTaylorCoeff tail (P.pointAt j x) β *
        ∏ t, P.shifted j t x ^ β t := by
    rw [Qt.extract_eq_sum' j hj.le α x, hfin]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [FlagPresentation.withRoomValue_value P narrow hnarrow tail htail,
      FlagPresentation.withRoomValue_pointAt P narrow hnarrow tail htail,
      FlagPresentation.withRoomValue_shifted P narrow hnarrow tail htail]
    rfl
  let i1 : Fin P.count := i0
  let basis0 : Fin P.count → ℕ := (Ddeg + 1) • (Pi.single i1 (1 : ℕ) : Fin P.count → ℕ)
  have hbasis_apply : ∀ t : Fin P.count, basis0 t = if t = i1 then Ddeg + 1 else 0 := by
    intro t
    show ((Ddeg + 1) • (Pi.single i1 (1 : ℕ) : Fin P.count → ℕ)) t = _
    rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have hnodeB : P.nodeExponent j hj basis0 = ((Ddeg + 1 : ℕ) : ℝ) * P.exponent i1 ⟨j, hj⟩ := by
    unfold FlagPresentation.nodeExponent
    rw [Fintype.sum_eq_single i1 (fun t ht => by rw [hbasis_apply t, if_neg ht]; simp)]
    rw [hbasis_apply i1, if_pos rfl]
  let gβ : (Fin P.count → ℕ) → (Fin P.count → ℕ) × (Fin P.count → ℕ) :=
    fun β => (β, basis0)
  have hinj : Set.InjOn gβ (↑matchSet) := by
    intro β1 _ β2 _ h
    exact congrArg Prod.fst h
  have hsub : matchSet.image gβ ⊆ P.droppedPairs j hj α cut Ddeg := by
    intro q hq
    obtain ⟨β, hβm, rfl⟩ := Finset.mem_image.mp hq
    exact dropped_pow_basis_mem P hj α cut Ddeg ((matches_mem_iff P j hj.le α β).mp hβm) hcur
  let Ssum : ℝ := ∑ q ∈ P.droppedPairs j hj α cut Ddeg,
    ‖Complex.exp (-((P.nodeExponent j hj (q.1 + q.2) : ℝ) : ℂ) *
      flagScales (fastExtension D) x ⟨j, hj⟩)‖
  have hsumImg : ∑ β ∈ matchSet,
      ‖Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
        flagScales (fastExtension D) x ⟨j, hj⟩)‖ ≤ Ssum := by
    have himage := Finset.sum_image
      (f := fun q : (Fin P.count → ℕ) × (Fin P.count → ℕ) =>
        ‖Complex.exp (-((P.nodeExponent j hj (q.1 + q.2) : ℝ) : ℂ) *
          flagScales (fastExtension D) x ⟨j, hj⟩)‖)
      (g := gβ) (s := matchSet) hinj
    rw [← himage]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
  have hbase : 1 ≤ W / ρ := (one_le_div hρpos).mpr (hρle.trans hW)
  have hW0 : 0 ≤ W := le_trans (by norm_num : (0 : ℝ) ≤ 1) hW
  have hρinv : 1 ≤ ρ⁻¹ := one_le_inv₀ hρpos |>.mpr hρle
  rw [hfac, hexT]
  calc ‖c0 ^ (Ddeg + 1) * ∑ β ∈ matchSet, smallTaylorCoeff tail (P.pointAt j x) β *
          ∏ t, P.shifted j t x ^ β t‖
      ≤ ‖c0 ^ (Ddeg + 1)‖ * ‖∑ β ∈ matchSet, smallTaylorCoeff tail (P.pointAt j x) β *
          ∏ t, P.shifted j t x ^ β t‖ := le_of_eq (norm_mul _ _)
    _ ≤ ‖c0 ^ (Ddeg + 1)‖ * ∑ β ∈ matchSet, ‖smallTaylorCoeff tail (P.pointAt j x) β *
          ∏ t, P.shifted j t x ^ β t‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ = ∑ β ∈ matchSet, ‖c0 ^ (Ddeg + 1)‖ *
          ‖smallTaylorCoeff tail (P.pointAt j x) β * ∏ t, P.shifted j t x ^ β t‖ := by
        rw [Finset.mul_sum]
    _ ≤ ∑ β ∈ matchSet, Cst * (W / ρ) ^ Nw *
          ‖Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
            flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
        refine Finset.sum_le_sum fun β hβ => ?_
        have hmatch : P.Matches j hj.le α β := (matches_mem_iff P j hj.le α β).mp hβ
        have hβ0 : β i0 = 0 := hmatch.1 i0 hnotE
        have hcoe := hcoeff p (P.pointAt j x) β hpt (by simpa [c0] using hc0bin)
          (by simpa [i0] using hβ0)
        have hcoeffLe : ‖smallTaylorCoeff tail (P.pointAt j x) β‖ ≤
            Mjet * ρ⁻¹ ^ ∑ t, β t := by
          have hfun : tail =
              (fun z => mixedOutputJet C (fastRetirementTail g Φ κ.gevrey ν p z hν Ddeg) word 0) := by
            funext z
            rfl
          rw [hfun]
          exact hcoe
        let degβ : ℕ := ∑ t, β t
        have hdegLe : degβ ≤ matchSet.sup (fun γ => ∑ t, γ t) := by
          simpa [degβ] using Finset.le_sup (f := fun γ => ∑ t, γ t) hβ
        have hdegNw : degβ + (Ddeg + 1) ≤ Nw := by
          dsimp only [Nw]
          exact Nat.add_le_add_right hdegLe (Ddeg + 1)
        have hnode : P.nodeExponent j hj (β + basis0) =
            P.nodeExponent j hj β + ((Ddeg + 1 : ℕ) : ℝ) * P.exponent i1 ⟨j, hj⟩ := by
          rw [P.nodeExponent_add j hj β basis0, hnodeB]
        have hexp :
            Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
                flagScales (fastExtension D) x ⟨j, hj⟩) =
              Complex.exp (-((P.nodeExponent j hj β : ℝ) : ℂ) *
                  flagScales (fastExtension D) x ⟨j, hj⟩) *
                Complex.exp (-((P.exponent i1 ⟨j, hj⟩ : ℝ) : ℂ) *
                  flagScales (fastExtension D) x ⟨j, hj⟩) ^ (Ddeg + 1) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_add, hnode]
          congr 1
          push_cast
          ring
        have hmonomial :
            c0 ^ (Ddeg + 1) * ∏ t, P.shifted j t x ^ β t =
              Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
                  flagScales (fastExtension D) x ⟨j, hj⟩) *
                (P.shifted (j + 1) i1 x ^ (Ddeg + 1) * ∏ t, P.shifted (j + 1) t x ^ β t) := by
          rw [hexp, hc0shift, P.shifted_eq_mul hj i1 x, P.prod_shifted_eq hj β x]
          ring
        have hrest : ‖P.shifted (j + 1) i1 x ^ (Ddeg + 1) * ∏ t, P.shifted (j + 1) t x ^ β t‖ ≤
            W ^ (degβ + (Ddeg + 1)) := by
          have h1 : ‖∏ t, P.shifted (j + 1) t x ^ β t‖ ≤ W ^ degβ :=
            norm_prod_pow_le (fun t => hshift t) β
          have h2 : ‖P.shifted (j + 1) i1 x ^ (Ddeg + 1)‖ ≤ W ^ (Ddeg + 1) := by
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hshift i1) _
          calc ‖P.shifted (j + 1) i1 x ^ (Ddeg + 1) * ∏ t, P.shifted (j + 1) t x ^ β t‖
              = ‖P.shifted (j + 1) i1 x ^ (Ddeg + 1)‖ * ‖∏ t, P.shifted (j + 1) t x ^ β t‖ :=
                norm_mul _ _
            _ ≤ W ^ (Ddeg + 1) * W ^ degβ := mul_le_mul h2 h1 (norm_nonneg _) (pow_nonneg hW0 _)
            _ = W ^ (degβ + (Ddeg + 1)) := by ring
        have hmonLe : ρ⁻¹ ^ degβ * W ^ (degβ + (Ddeg + 1)) ≤ (W / ρ) ^ (degβ + (Ddeg + 1)) := by
          rw [div_eq_mul_inv, mul_pow, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hW0 _)
          exact pow_le_pow_right₀ hρinv (Nat.le_add_right _ _)
        have hdegPow : (W / ρ) ^ (degβ + (Ddeg + 1)) ≤ (W / ρ) ^ Nw :=
          pow_le_pow_right₀ hbase hdegNw
        have hnnExp : 0 ≤ ‖Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
            flagScales (fastExtension D) x ⟨j, hj⟩)‖ := norm_nonneg _
        calc ‖c0 ^ (Ddeg + 1)‖ *
              ‖smallTaylorCoeff tail (P.pointAt j x) β * ∏ t, P.shifted j t x ^ β t‖
            = ‖smallTaylorCoeff tail (P.pointAt j x) β‖ *
                ‖c0 ^ (Ddeg + 1) * ∏ t, P.shifted j t x ^ β t‖ := by
                rw [norm_mul (smallTaylorCoeff tail (P.pointAt j x) β), norm_mul (c0 ^ (Ddeg + 1))]
                ring
          _ = ‖smallTaylorCoeff tail (P.pointAt j x) β‖ *
                (‖Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
                  flagScales (fastExtension D) x ⟨j, hj⟩)‖ *
                  ‖P.shifted (j + 1) i1 x ^ (Ddeg + 1) * ∏ t, P.shifted (j + 1) t x ^ β t‖) := by
                rw [hmonomial, norm_mul]
          _ ≤ (Mjet * ρ⁻¹ ^ degβ) *
                (‖Complex.exp (-((P.nodeExponent j hj (β + basis0) : ℝ) : ℂ) *
                  flagScales (fastExtension D) x ⟨j, hj⟩)‖ * W ^ (degβ + (Ddeg + 1))) := by
                refine mul_le_mul hcoeffLe ?_ (mul_nonneg hnnExp (norm_nonneg _))
                  (mul_nonneg hMjet (pow_nonneg (le_trans zero_le_one hρinv) _))
                exact mul_le_mul_of_nonneg_left hrest hnnExp
          _ = Cst * (ρ⁻¹ ^ degβ * W ^ (degβ + (Ddeg + 1))) *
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
    _ = Cst * (W / ρ) ^ Nw *
          ∑ q ∈ P.droppedPairs j hj α cut Ddeg,
            ‖Complex.exp (-((P.nodeExponent j hj (q.1 + q.2) : ℝ) : ℂ) *
              flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
        dsimp only [Ssum]

/-- Off the natural charges the base value is zero on either stage. -/
private theorem fastBaseValueAt_zero_of_not_nat {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (ε ε' ν : ℝ) (stage : Bool) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (pt : MixedCoefficientPoint S)
    (hν : ¬ ∃ j : ℕ, (j : ℝ) = ν) :
    fastBaseValueAt g (fastExtension D) Φ ε ε' ν stage p y pt = 0 := by
  simp only [fastBaseValueAt, dite_eq_right hν]

/-- Off the natural charges the word jet is zero on either stage. -/
private theorem fastValue_zero_of_not_nat {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (word : List (Fin a)) (ε ε' ν : ℝ) (stage : Bool) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hν : ¬ ∃ j : ℕ, (j : ℝ) = ν) :
    fastValue g (fastChartData A) Φ word ε ε' ν stage p y = 0 := by
  have hfun : fastValueShift g (fastChartData A) Φ ε ε' ν stage p y = fun _ => 0 := by
    funext v
    unfold fastValueShift
    exact fastBaseValueAt_zero_of_not_nat g Φ ε ε' ν stage p
      (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1, y.2)
      (fastCoefficientPoint (fastChartData A) y.2 + v.2) hν
  unfold fastValue
  rw [hfun]
  exact mixedOutputJet_zero word 0

/-- A row that vanishes through index `N` is first extracted strictly later. -/
private theorem flagFirstIndex_gt_of_vanish {m : ℕ} {ν : Space m} {N : ℕ}
    (hN : N < m) (hzero : ∀ l : Fin m, l.val ≤ N → ν l = 0) :
    N < flagFirstIndex ν := by
  classical
  unfold flagFirstIndex
  by_cases h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0
  · rw [dite_eq_left h]
    by_contra hle
    have hle' : Nat.find h ≤ N := le_of_not_gt hle
    obtain ⟨hlm, hne⟩ := Nat.find_spec h
    exact hne (hzero ⟨Nat.find h, hlm⟩ hle')
  · rw [dite_eq_right h]
    exact hN

/-- On indices up to both the other leading node and the ratio node, the dominant flag row vanishes. -/
private theorem fast_dominant_lead_vanish_before_min
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) {l : Fin m}
    (hl : l.val ≤ min (g.leadingNode 0).val g.ratioNode.val) :
    F.coefficient (g.leadingNode 1) l = 0 := by
  have hother : l.val ≤ (g.leadingNode 0).val := le_trans hl (min_le_left _ _)
  have hratio : l.val ≤ g.ratioNode.val := le_trans hl (min_le_right _ _)
  have hle0 : l ≤ g.leadingNode 0 := (Fin.le_def).mpr hother
  have hltRet : l < g.retirementNode := (Fin.lt_def).mpr
    (lt_of_le_of_lt hratio (Fin.lt_def.mp g.ratio_lt_retirement))
  have h0 : F.coefficient (g.leadingNode 0) l = 0 := F.triangular (g.leadingNode 0) l hle0
  have hR : F.coefficient g.ratioNode l = 0 := g.retirement_before l hltRet
  have htie : F.coefficient (g.leadingNode 1) l =
      F.coefficient (g.leadingNode 0) l + F.coefficient g.ratioNode l :=
    congr_fun (by simpa [otherMixedClock] using g.log_row_tie) l
  rw [htie, h0, hR]
  simp

/-- Each clock's leading flag row vanishes up to that same index. -/
private theorem fast_clockLead_vanish_before_min
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) (c : Fin 2)
    {t : Fin m} (ht : t.val ≤ min (g.leadingNode 0).val g.ratioNode.val) :
    F.coefficient (g.leadingNode c) t = 0 := by
  fin_cases c
  · have hle0 : t ≤ g.leadingNode 0 := (Fin.le_def).mpr (le_trans ht (min_le_left _ _))
    exact F.triangular (g.leadingNode 0) t hle0
  · exact fast_dominant_lead_vanish_before_min g ht

/-- A node correction is a difference of dependent rows, and that difference still vanishes up to
both the other leading node and the ratio node. -/
private theorem fast_thetaNode_exponent_vanish_before_min
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) (ν : ℝ)
    {c : Fin 2} {node : Fin m} (hs : (FastSlot.thetaNode c node).Valid g) {t : Fin m}
    (ht : t.val ≤ min (g.leadingNode 0).val g.ratioNode.val) :
    fastSlotExponent g (fastOmega S : ℝ) ν (FastSlot.thetaNode c node) t = 0 := by
  rcases hs with ⟨hrow, hne⟩
  have hleLead : g.leadingNode c ≤ node := by
    by_contra hnot
    exact hrow (by simpa [MixedUnbalancedGeometry.clockRow] using
      g.leading_before c node (lt_of_not_ge hnot))
  have hltLead : g.leadingNode c < node := lt_of_le_of_ne hleLead hne.symm
  have hdep : node ∉ Set.range F.freeNode :=
    (A.primary (g.primaryIndex c)).primary_logs node
      (by simpa [MixedUnbalancedGeometry.clockRow] using hrow)
  simp only [fastSlotExponent]
  fin_cases c
  · have hle0 : t ≤ g.leadingNode 0 := (Fin.le_def).mpr (le_trans ht (min_le_left _ _))
    have hlead0 : F.coefficient (g.leadingNode 0) t = 0 :=
      F.triangular (g.leadingNode 0) t hle0
    have hnode0 : F.coefficient node t = 0 :=
      F.triangular node t (le_of_lt (lt_of_le_of_lt hle0 hltLead))
    simp [hlead0, hnode0]
  · have hL1 : F.coefficient (g.leadingNode 1) t = 0 :=
      fast_dominant_lead_vanish_before_min g ht
    obtain ⟨jσ, _hnode_lt, hpos, hbefore⟩ := F.leading node hdep
    have hσ : min (g.leadingNode 0).val g.ratioNode.val < jσ.val := by
      by_contra hge
      have hjle : jσ.val ≤ min (g.leadingNode 0).val g.ratioNode.val := le_of_not_gt hge
      have hdj : (F.coefficient (g.leadingNode 1) - F.coefficient node) jσ < 0 := by
        have h1 := fast_dominant_lead_vanish_before_min g hjle
        simp only [Pi.sub_apply, h1, zero_sub]
        linarith
      have hzero_before : ∀ q : Fin m, q < jσ →
          (F.coefficient (g.leadingNode 1) - F.coefficient node) q = 0 := by
        intro q hq
        have hqle : q.val ≤ min (g.leadingNode 0).val g.ratioNode.val := by
          have hqv : q.val < jσ.val := (Fin.lt_def).mp hq
          omega
        have h1q := fast_dominant_lead_vanish_before_min g hqle
        simp [Pi.sub_apply, h1q, hbefore q hq]
      have hneg := exponentOfCoordinates_neg_of_leading hdj hzero_before
      have hlex := flag_rows_lex D (g.leading_dependent 1) hdep hltLead
      exact lt_irrefl _ (lt_trans hneg hlex)
    have htlt : t < jσ := (Fin.lt_def).mpr (lt_of_le_of_lt ht hσ)
    simp [hL1, hbefore t htlt]

/-- Before both the other leading node and the ratio node, every slot that enters the retained
ratio is still strict-small. -/
private theorem fast_correction_firstIndex_gt_min
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) (ν : ℝ)
    (s : FastSlot m) (hs : s.Valid g)
    (hθ : fastThetaCoeff g 1 s ≠ 0 ∨ fastThetaCoeff g 0 s ≠ 0) :
    min (g.leadingNode 0).val g.ratioNode.val <
      flagFirstIndex (fastSlotExponent g (fastOmega S : ℝ) ν s) := by
  have hN : min (g.leadingNode 0).val g.ratioNode.val < m :=
    lt_of_le_of_lt (min_le_right _ _) g.ratioNode.isLt
  refine flagFirstIndex_gt_of_vanish hN ?_
  intro t ht
  cases s with
  | charge => simp [fastThetaCoeff] at hθ
  | shift => simp [fastThetaCoeff] at hθ
  | shiftNode _ => simp [fastThetaCoeff] at hθ
  | shiftOrdinary => simp [fastThetaCoeff] at hθ
  | inverse => simp [fastThetaCoeff] at hθ
  | thetaNode c node =>
      exact fast_thetaNode_exponent_vanish_before_min g ν hs ht
  | thetaOrdinary c =>
      simpa [fastSlotExponent] using fast_clockLead_vanish_before_min g c ht
  | leadInverse c =>
      simpa [fastSlotExponent] using fast_clockLead_vanish_before_min g c ht

/-- The same first-index bound, read on the base presentation. -/
private theorem fast_correction_after_min
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) (ν : ℝ)
    (hν : 0 ≤ ν)
    (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count)
    (hθ : fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 ≠ 0 ∨
      fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 ≠ 0) :
    min (g.leadingNode 0).val g.ratioNode.val <
      flagFirstIndex
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t) := by
  have hidx := fast_correction_firstIndex_gt_min g ν ((fastSlotEquiv g).symm t).1
    ((fastSlotEquiv g).symm t).2 hθ
  change min (g.leadingNode 0).val g.ratioNode.val <
    flagFirstIndex (fastSlotExponent g (fastOmega S : ℝ) ν ((fastSlotEquiv g).symm t).1)
  exact hidx

/-- A ratio correction is neither early nor current before both the other leading node and the
ratio node. -/
private theorem fast_ratioSlot_passive_before_min
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) (ν : ℝ)
    (hν : 0 ≤ ν) (j : ℕ)
    (hj : j ≤ min (g.leadingNode 0).val g.ratioNode.val)
    (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count)
    (hθ : fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 ≠ 0 ∨
      fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 ≠ 0) :
    ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t ∧
      ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Current j t := by
  have hidx := fast_correction_after_min g ν hν t hθ
  have hgt : j < flagFirstIndex
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t) :=
    lt_of_le_of_lt hj hidx
  refine ⟨?_, ?_⟩
  · intro hE
    exact lt_asymm hE hgt
  · intro hC
    unfold FlagPresentation.Current at hC
    exact lt_irrefl _ (hC.symm ▸ hgt)

/-- A coordinate sum is unchanged by a slot whose coefficient vanishes. -/
private theorem fast_sum_update_zero {d : ℕ} (coeff y : Fin d → ℂ) (i : Fin d) (c0 : ℂ)
    (h0 : coeff i = 0) :
    ∑ t, coeff t * Function.update y i c0 t = ∑ t, coeff t * y t := by
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t = i
  · subst ht
    simp [h0]
  · rw [Function.update_of_ne ht]

/-- Updating a slot that enters neither clock correction, and is not the inverse slot, leaves the
retained ratio unchanged. -/
private theorem fastPoleRatio_value_update_inactive
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (i : Fin (Fintype.card (FastSlotIndex g))) (c0 : ℂ)
    (hnum : fastThetaCoeff g 1 ((fastSlotEquiv g).symm i).1 = 0)
    (hden : fastThetaCoeff g 0 ((fastSlotEquiv g).symm i).1 = 0)
    (hinv : i ≠ (fastPoleRatio g (fastExtension D)).inverseSlot) :
    (fastPoleRatio g (fastExtension D)).value (Function.update y.1 i c0, y.2) =
      (fastPoleRatio g (fastExtension D)).value y := by
  let Q := fastPoleRatio g (fastExtension D)
  have hnum0 : Q.numerator i y.2 = 0 := by
    simpa [Q, fastPoleRatio] using hnum
  have hden0 : Q.denominator i y.2 = 0 := by
    simpa [Q, fastPoleRatio, otherMixedClock] using hden
  have hsumN := fast_sum_update_zero (fun t => Q.numerator t y.2) y.1 i c0 hnum0
  have hsumD := fast_sum_update_zero (fun t => Q.denominator t y.2) y.1 i c0 hden0
  have hslot : Function.update y.1 i c0 Q.inverseSlot = y.1 Q.inverseSlot :=
    Function.update_of_ne hinv.symm c0 y.1
  unfold RationalPoleRatio.value
  simp only [Prod.fst, Prod.snd]
  rw [hslot, hsumN, hsumD]

/-- Before both the other leading node and the ratio node, an early or current slot does not enter
the retained ratio. -/
private theorem fast_activeSlot_misses_ratio
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) (ν : ℝ)
    (hν : 0 ≤ ν) (j : ℕ)
    (hj : j ≤ min (g.leadingNode 0).val g.ratioNode.val)
    (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count)
    (hact : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t ∨
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Current j t) :
    fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 = 0 ∧
      fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 = 0 ∧
      t ≠ (fastPoleRatio g (fastExtension D)).inverseSlot := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · by_contra hθ
    have hpass := fast_ratioSlot_passive_before_min g ν hν j hj t (Or.inl hθ)
    rcases hact with hE | hC
    · exact hpass.1 hE
    · exact hpass.2 hC
  · by_contra hθ
    have hpass := fast_ratioSlot_passive_before_min g ν hν j hj t (Or.inr hθ)
    rcases hact with hE | hC
    · exact hpass.1 hE
    · exact hpass.2 hC
  · intro ht
    have hfirst := fast_inverse_slot_firstIndex g ν hν
    have hjlt : j < g.retirementNode.val :=
      lt_of_le_of_lt (le_trans hj (min_le_right _ _)) ((Fin.lt_def).mp g.ratio_lt_retirement)
    rcases hact with hE | hC
    · unfold FlagPresentation.Early at hE
      rw [ht, hfirst] at hE
      omega
    · unfold FlagPresentation.Current at hC
      rw [ht, hfirst] at hC
      omega

/-- Before both the other leading node and the ratio node, two argument vectors with the same
ordinary point and the same passive slots have the same retained ratio. -/
private theorem fastPoleRatio_value_agree_active
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) (ν : ℝ)
    (hν : 0 ≤ ν) (j : ℕ)
    (hj : j ≤ min (g.leadingNode 0).val g.ratioNode.val)
    (y z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (h2 : y.2 = z.2)
    (hagree : ∀ t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count,
      ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t →
        ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Current j t →
          y.1 t = z.1 t) :
    (fastPoleRatio g (fastExtension D)).value y =
      (fastPoleRatio g (fastExtension D)).value z := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let slotCard := Fintype.card (FastSlotIndex g)
  have hstep : ∀ (l : List (Fin slotCard)),
      (∀ t ∈ l, P.Early j t ∨ P.Current j t) →
      Q.value (fun t => if t ∈ l then z.1 t else y.1 t, y.2) = Q.value y := by
    intro l hl
    induction l with
    | nil =>
      simp
    | cons idx rest ih =>
      have hidx : P.Early j idx ∨ P.Current j idx := hl idx (by simp)
      have hrest : ∀ t ∈ rest, P.Early j t ∨ P.Current j t :=
        fun t ht => hl t (by simp [ht])
      have ih' := ih hrest
      let restFun := fun t => if t ∈ rest then z.1 t else y.1 t
      have hfun : (fun t => if t ∈ idx :: rest then z.1 t else y.1 t) =
          Function.update restFun idx (z.1 idx) := by
        funext t
        by_cases ht : t = idx
        · subst ht
          simp [restFun, Function.update_self]
        · rw [Function.update_of_ne ht]
          by_cases htr : t ∈ rest
          · simp [restFun, htr, ht]
          · simp [restFun, htr, ht]
      rw [hfun]
      have hmiss := fast_activeSlot_misses_ratio g ν hν j hj idx hidx
      have hupd := fastPoleRatio_value_update_inactive g (restFun, y.2) idx (z.1 idx)
        hmiss.1 hmiss.2.1 hmiss.2.2
      exact hupd.trans ih'
  let active : List (Fin slotCard) :=
    (List.finRange slotCard).filter (fun t => decide (P.Early j t ∨ P.Current j t))
  have hactive : ∀ t ∈ active, P.Early j t ∨ P.Current j t := by
    intro t ht
    have ht' : decide (P.Early j t ∨ P.Current j t) = true :=
      (List.mem_filter.mp ht).2
    exact of_decide_eq_true ht'
  have hval := hstep active hactive
  have hfun : (fun t => if t ∈ active then z.1 t else y.1 t) = z.1 := by
    funext t
    by_cases ht : t ∈ active
    · simp [ht]
    · have hnot : ¬ (P.Early j t ∨ P.Current j t) := by
        intro hOr
        apply ht
        refine List.mem_filter.mpr ⟨List.mem_finRange t, ?_⟩
        exact decide_eq_true hOr
      simp [ht]
      exact hagree t (not_or.mp hnot).1 (not_or.mp hnot).2
  rw [hfun] at hval
  simpa [h2] using hval.symm

/-- On the chart domain, the output graph layer is at most the fixed graph majorant. The damping
argument is at most `1` and every amplitude coordinate is at most four times the library amplitude. -/
private theorem fastLayerEval_graph_le (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    (amp : ComplexSpace (S.left.count + S.right.count))
    (hamp : ∀ i, ‖amp i‖ ≤ 4 * Φ.amplitude) (Dv : ℂ) (hDv : ‖Dv‖ ≤ 1) :
    ‖fastLayerEval S false (fun μ => (Φ.chart N M hN hM).graph μ x) amp Dv‖ ≤
      Φ.stateRadius / 16 := by
  let χ := Φ.chart N M hN hM
  have hA : 0 ≤ 4 * Φ.amplitude := mul_nonneg (by norm_num) Φ.amplitude_positive.le
  have hterm : ∀ μ,
      ‖χ.graph μ x * fastMonomial amp μ * Dv ^ fastDampingSteps S false μ‖ ≤
        χ.graphMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ := by
    intro μ
    have hg := χ.graph_bound μ x hx
    have hm := norm_fastMonomial_le_of_le amp μ hamp
    have hpow : ‖Dv ^ fastDampingSteps S false μ‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hDv
    rw [norm_mul, norm_mul]
    have hmaj := (χ.majorants_nonnegative μ).1
    have hprod : ‖χ.graph μ x‖ * ‖fastMonomial amp μ‖ ≤
        χ.graphMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ :=
      mul_le_mul hg hm (norm_nonneg _) hmaj
    have hbound := mul_le_mul hprod hpow (norm_nonneg _)
      (mul_nonneg hmaj (pow_nonneg hA _))
    simpa [mul_one] using hbound
  exact (tsum_of_norm_bounded χ.graph_summable.hasSum hterm).trans (le_of_lt χ.graph_small)

/-- At charge zero the cutoff value is the output graph layer. -/
private theorem fastChargeTerm_zero_le (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (c : ℂ) (pt : MixedCoefficientPoint S)
    (hx : ((c, (0 : ℂ), pt.2.2.2) : MixedChartParameter S) ∈
      mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    (hamp : ∀ i, ‖fastAmplitudes pt i‖ ≤ 4 * Φ.amplitude) (Dv LDv q : ℂ) (hDv : ‖Dv‖ ≤ 1) :
    ‖fastChargeTerm S (Φ.chart N M hN hM).graph (Φ.chart N M hN hM).beta
        ((Φ.chart N M hN hM).fiber 0) (Φ.chart N M hN hM).inputLog
        (Φ.chart N M hN hM).inputConstant 0 c Dv LDv q pt‖ ≤ Φ.stateRadius / 16 := by
  unfold fastChargeTerm
  simp only [if_pos rfl]
  exact fastLayerEval_graph_le Φ hN hM (c, 0, pt.2.2.2) hx (fastAmplitudes pt) hamp Dv hDv

/-- On the chart domain, the balanced detuning quotient is at most `1 / 4` when every amplitude
coordinate is at most four times the library amplitude and the damping argument is at most `1`. -/
private theorem fastBetaQuotient_le (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    (amp : ComplexSpace (S.left.count + S.right.count))
    (hamp : ∀ i, ‖amp i‖ ≤ 4 * Φ.amplitude) (Dv : ℂ) (hDv : ‖Dv‖ ≤ 1) :
    ‖fastBetaQuotient S (fun μ => (Φ.chart N M hN hM).beta μ x) amp Dv‖ ≤ 1 / 4 := by
  let χ := Φ.chart N M hN hM
  have hA : 0 ≤ 4 * Φ.amplitude := mul_nonneg (by norm_num) Φ.amplitude_positive.le
  have hterm : ∀ μ,
      ‖χ.beta μ x * fastMonomial amp μ * Dv ^ (fastDampingSteps S false μ - 1)‖ ≤
        χ.betaMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ := by
    intro μ
    have hβ := χ.beta_bound μ x hx
    have hm := norm_fastMonomial_le_of_le amp μ hamp
    have hpow : ‖Dv ^ (fastDampingSteps S false μ - 1)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hDv
    rw [norm_mul, norm_mul]
    have hmaj : 0 ≤ χ.betaMajorant μ := (norm_nonneg _).trans hβ
    have hprod : ‖χ.beta μ x‖ * ‖fastMonomial amp μ‖ ≤
        χ.betaMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ :=
      mul_le_mul hβ hm (norm_nonneg _) hmaj
    have hbound := mul_le_mul hprod hpow (norm_nonneg _)
      (mul_nonneg hmaj (pow_nonneg hA _))
    simpa [mul_one] using hbound
  exact (tsum_of_norm_bounded χ.beta_summable.hasSum hterm).trans (le_of_lt χ.beta_small)

/-- The field argument with fast variables `X`, state `v` and parameter `η`. -/
private def fastFieldArgument (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension) (v : ℂ)
    (X : ComplexSpace (S.left.count + S.right.count)) :
    ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (fun i => X (Fin.castAdd S.right.count i))
    (fun i => X (Fin.natAdd S.left.count i))) (fun _ : Fin 1 => v)) η

private theorem fastFieldArgument_analyticAt (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension)
    (v : ℂ) (X₀ : ComplexSpace (S.left.count + S.right.count)) :
    AnalyticAt ℂ (fastFieldArgument S η v) X₀ := by
  apply AnalyticAt.pi
  intro i
  let n := S.left.count + S.right.count
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · have hcoord : AnalyticAt ℂ (fun X : ComplexSpace n => X (Fin.castAdd S.right.count l)) X₀ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ)
            (Fin.castAdd S.right.count l)).analyticAt X₀
        simpa [fastFieldArgument, Fin.append_left, Fin.append_right] using hcoord
      · have hcoord : AnalyticAt ℂ (fun X : ComplexSpace n => X (Fin.natAdd S.left.count l)) X₀ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ)
            (Fin.natAdd S.left.count l)).analyticAt X₀
        simpa [fastFieldArgument, Fin.append_left, Fin.append_right] using hcoord
    · simpa [fastFieldArgument, Fin.append_left, Fin.append_right] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexSpace n => v) X₀)
  · simpa [fastFieldArgument, Fin.append_right] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexSpace n => η j) X₀)

/-- A fast Taylor coefficient of the field is at most the field bound times a geometric factor in the
profile radius. -/
private theorem fastChartField_norm_le (S : MixedSpec) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {v : ℂ}
    (hv : ‖v - (S.stateCenter : ℂ)‖ < S.stateRadius) (κ : MixedFastIndex S) :
    ‖mixedChartField S η κ v‖ ≤ S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree κ := by
  set s := S.left.count + S.right.count with hs
  have hR := S.profileRadius_positive
  let r : Fin s → ℝ := fun _ => S.profileRadius / 2
  have hr : ∀ i, 0 < r i := fun _ => by positivity
  let U : Set (ComplexSpace s) := fastFieldArgument S η v ⁻¹' S.field.domain
  have hU : ∀ X : ComplexSpace s, (∀ i, ‖X i - (0 : ComplexSpace s) i‖ ≤ r i) → X ∈ U := by
    intro X hX
    have hX' : ∀ i, ‖X i‖ ≤ S.profileRadius / 2 := fun i => by simpa [r] using hX i
    have hleft : ‖fun i : Fin S.left.count => X (Fin.castAdd S.right.count i)‖ <
        S.profileRadius :=
      lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => hX' _)
        (half_lt_self hR)
    have hright : ‖fun i : Fin S.right.count => X (Fin.natAdd S.left.count i)‖ <
        S.profileRadius :=
      lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => hX' _)
        (half_lt_self hR)
    exact S.larger_room _ _ _ _ hleft hright hv hη
  have hf : AnalyticOnNhd ℂ (fun X => S.field.value (fastFieldArgument S η v X)) U :=
    S.field.analytic.comp (fun X _ => fastFieldArgument_analyticAt S η v X) (fun X hX => hX)
  have hM : ∀ X : ComplexSpace s, (∀ i, ‖X i - (0 : ComplexSpace s) i‖ ≤ r i) →
      ‖S.field.value (fastFieldArgument S η v X)‖ ≤ S.field.bound :=
    fun X hX => S.field.bounded _ (hU X hX)
  have hmain := norm_complexProfileJet_div_factorial_le hf hr hU hM κ
  have hprod : ∏ i : Fin s, (r i)⁻¹ ^ κ i = (2 / S.profileRadius) ^ additiveFastDegree κ := by
    simp only [r, inv_div]
    rw [Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod] at hmain
  have hzero0 : (0 : ComplexSpace 0) = Fin.elim0 := Subsingleton.elim _ _
  change ‖profileTaylorCoefficient (p := 0) κ
    (fun X => S.field.value (fastFieldArgument S η v X)) 0‖ ≤ _
  rw [profileTaylorCoefficient]
  simp only [hzero0, Fin.append_elim0]
  exact hmain

private theorem fastDegree_geometric_summable (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun ν : Fin k → ℕ => r ^ additiveFastDegree ν) := by
  unfold additiveFastDegree
  induction k with
  | zero =>
      apply summable_of_hasFiniteSupport
      have hsub : Function.support (fun ν : Fin 0 → ℕ => r ^ (∑ i, ν i)) ⊆
          {fun _ => (0 : ℕ)} := by
        intro ν _
        exact funext fun i => Fin.elim0 i
      exact (Set.finite_singleton _).subset hsub
  | succ k ih =>
      have hgeom : Summable (fun n : ℕ => r ^ n) :=
        summable_geometric_of_lt_one hr0 hr1
      have hnorm1 : Summable (fun n : ℕ => ‖r ^ n‖) := by
        have heq : (fun n : ℕ => ‖r ^ n‖) = (fun n : ℕ => r ^ n) := by
          funext n
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)]
        rw [heq]
        exact hgeom
      have hnorm2 : Summable (fun u : Fin k → ℕ => ‖r ^ (∑ i, u i)‖) := by
        have heq : (fun u : Fin k → ℕ => ‖r ^ (∑ i, u i)‖)
            = (fun u : Fin k → ℕ => r ^ (∑ i, u i)) := by
          funext u
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)]
        rw [heq]
        exact ih
      have hF : Summable (fun p : ℕ × (Fin k → ℕ) => r ^ p.1 * r ^ (∑ i, p.2 i)) :=
        summable_mul_of_summable_norm (f := fun n : ℕ => r ^ n)
          (g := fun u : Fin k → ℕ => r ^ (∑ i, u i)) hnorm1 hnorm2
      let e := Fin.snocEquiv (fun _ : Fin (k + 1) => ℕ)
      have heq : (fun ν : Fin (k + 1) → ℕ => r ^ (∑ i, ν i))
          = (fun p : ℕ × (Fin k → ℕ) => r ^ p.1 * r ^ (∑ i, p.2 i)) ∘ e.symm := by
        funext ν
        simp only [Function.comp_apply]
        have h1 : e.symm ν = (ν (Fin.last k), fun i => ν (Fin.castSucc i)) := rfl
        rw [h1]
        show r ^ (∑ i, ν i) = r ^ (ν (Fin.last k)) * r ^ (∑ i, (fun i => ν (Fin.castSucc i)) i)
        rw [← pow_add, Fin.sum_univ_castSucc]
        ring
      rw [heq]
      obtain ⟨A, hA⟩ := hF
      exact ((Equiv.hasSum_iff e.symm).mpr hA).summable

private theorem fastDegree_geometric_tsum (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' ν : Fin k → ℕ, r ^ additiveFastDegree ν) = (1 - r)⁻¹ ^ k := by
  unfold additiveFastDegree
  induction k with
  | zero =>
      rw [tsum_fintype, Fintype.sum_unique, pow_zero]
      simp
  | succ k ih =>
      have hgeom : Summable (fun n : ℕ => r ^ n) :=
        summable_geometric_of_lt_one hr0 hr1
      have hnorm1 : Summable (fun n : ℕ => ‖r ^ n‖) := by
        have heq : (fun n : ℕ => ‖r ^ n‖) = (fun n : ℕ => r ^ n) := by
          funext n
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)]
        rw [heq]
        exact hgeom
      have hIH : Summable (fun u : Fin k → ℕ => r ^ (∑ i, u i)) :=
        fastDegree_geometric_summable k hr0 hr1
      have hnorm2 : Summable (fun u : Fin k → ℕ => ‖r ^ (∑ i, u i)‖) := by
        have heq : (fun u : Fin k → ℕ => ‖r ^ (∑ i, u i)‖)
            = (fun u : Fin k → ℕ => r ^ (∑ i, u i)) := by
          funext u
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)]
        rw [heq]
        exact hIH
      have hF : Summable
          (fun p : ℕ × (Fin k → ℕ) => r ^ p.1 * r ^ (∑ i, p.2 i)) :=
        summable_mul_of_summable_norm (f := fun n : ℕ => r ^ n)
          (g := fun u : Fin k → ℕ => r ^ (∑ i, u i)) hnorm1 hnorm2
      have hprod := hgeom.tsum_mul_tsum hIH hF
      rw [tsum_geometric_of_lt_one hr0 hr1, ih] at hprod
      let e := Fin.snocEquiv (fun _ : Fin (k + 1) => ℕ)
      have hpoint : ∀ ν : Fin (k + 1) → ℕ,
          (fun p : ℕ × (Fin k → ℕ) => r ^ p.1 * r ^ (∑ i, p.2 i)) (e.symm ν)
            = r ^ (∑ i, ν i) := by
        intro ν
        have h1 : e.symm ν
            = (ν (Fin.last k), fun i => ν (Fin.castSucc i)) := rfl
        rw [h1]
        show r ^ (ν (Fin.last k)) * r ^ (∑ i, (fun i => ν (Fin.castSucc i)) i)
          = r ^ (∑ i, ν i)
        rw [← pow_add, Fin.sum_univ_castSucc]
        ring
      have hReindex : HasSum (fun ν : Fin (k + 1) → ℕ => r ^ (∑ i, ν i))
          ((1 - r)⁻¹ * (1 - r)⁻¹ ^ k) := by
        have h2 := (Equiv.hasSum_iff e.symm).mpr hF.hasSum
        rw [← hprod] at h2
        simpa only [Function.comp_def, hpoint] using h2
      exact hReindex.tsum_eq.trans (by rw [pow_succ]; ring)

/-- At state zero the field coefficients, weighted by an amplitude inside the profile radius, sum to a
bound independent of the clock ratio. -/
private theorem fastChartField_zero_sum_le (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    {A : ℝ} (hA0 : 0 ≤ A) (hA : 2 * A < S.profileRadius) :
    Summable (fun μ : MixedFastIndex S =>
        ‖mixedChartField S η μ 0‖ * A ^ additiveFastDegree μ) ∧
      (∑' μ, ‖mixedChartField S η μ 0‖ * A ^ additiveFastDegree μ) ≤
        S.field.bound * (1 - 2 * A / S.profileRadius)⁻¹ ^
          (S.left.count + S.right.count) := by
  have hR := S.profileRadius_positive
  set q : ℝ := 2 * A / S.profileRadius
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (by norm_num) hA0) hR.le
  have hq1 : q < 1 := by
    dsimp [q]
    rw [div_lt_one hR]
    exact hA
  have hv : ‖(0 : ℂ) - (S.stateCenter : ℂ)‖ < S.stateRadius := by
    rw [S.damped_center h]
    simp
    exact S.stateRadius_positive
  have hterm : ∀ μ : MixedFastIndex S,
      ‖mixedChartField S η μ 0‖ * A ^ additiveFastDegree μ ≤
        S.field.bound * q ^ additiveFastDegree μ := by
    intro μ
    have hf := fastChartField_norm_le S hη hv μ
    have hpow : (2 / S.profileRadius) ^ additiveFastDegree μ * A ^ additiveFastDegree μ =
        q ^ additiveFastDegree μ := by
      rw [← mul_pow]
      congr 1
      dsimp [q]
      field_simp
    calc
      ‖mixedChartField S η μ 0‖ * A ^ additiveFastDegree μ ≤
          (S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree μ) *
            A ^ additiveFastDegree μ :=
        mul_le_mul_of_nonneg_right hf (pow_nonneg hA0 _)
      _ = S.field.bound * q ^ additiveFastDegree μ := by
        rw [mul_assoc, hpow]
  have hnonneg : ∀ μ : MixedFastIndex S,
      0 ≤ ‖mixedChartField S η μ 0‖ * A ^ additiveFastDegree μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA0 _)
  have hgeom := fastDegree_geometric_summable (S.left.count + S.right.count) hq0 hq1
  have hmaj : Summable (fun μ : MixedFastIndex S =>
      S.field.bound * q ^ additiveFastDegree μ) := hgeom.mul_left S.field.bound
  have hsum : Summable (fun μ : MixedFastIndex S =>
      ‖mixedChartField S η μ 0‖ * A ^ additiveFastDegree μ) :=
    hmaj.of_nonneg_of_le hnonneg hterm
  refine ⟨hsum, ?_⟩
  have hle := hsum.tsum_le_tsum hterm hmaj
  have hclosed : (∑' μ : MixedFastIndex S, S.field.bound * q ^ additiveFastDegree μ) =
      S.field.bound * (1 - q)⁻¹ ^ (S.left.count + S.right.count) := by
    rw [tsum_mul_left, fastDegree_geometric_tsum _ hq0 hq1]
  rw [hclosed] at hle
  simpa [q] using hle

/-- On the chart domain, each input-constant coefficient is the coefficient product of the field at
state zero and the input unit at state zero, divided by a scalar at least the pole margin. -/
private theorem fastInputConstant_norm_le (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) {δ : ℝ} (hδ : 0 < δ)
    (hmargin : mixedChartPoleMargin S M x δ) (μ : MixedFastIndex S) :
    ‖(Φ.chart N M hN hM).inputConstant μ x‖ ≤
      ‖mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0)
        (mixedInputUnit (Φ.chart N M hN hM).inputLog x 0) μ‖ * δ⁻¹ := by
  let χ := Φ.chart N M hN hM
  let divisor : ℂ := (mixedChartImbalance S μ : ℂ) + x.1 - x.2.1
  let product : ℂ :=
    mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0) (mixedInputUnit χ.inputLog x 0) μ
  by_cases hch : mixedChartRightCharge S μ < N
  · have heq := χ.constant_equation μ x hx hch
    have hnat : (1 : ℤ).natAbs ≤ M := by
      rw [Int.natAbs_one]
      exact hM
    have hmarg := hmargin μ (1 : ℤ) one_ne_zero hnat
    have hdiv_eq : divisor =
        (mixedChartImbalance S μ : ℂ) + ((1 : ℤ) : ℂ) * (x.1 - x.2.1) := by
      simp only [divisor, Int.cast_one, one_mul]
      ring
    have hdiv_le : δ ≤ ‖divisor‖ := by
      rw [hdiv_eq]
      exact hmarg
    have hpos : 0 < ‖divisor‖ := lt_of_lt_of_le hδ hdiv_le
    have hmul : ‖divisor‖ * ‖χ.inputConstant μ x‖ = ‖product‖ := by
      have h := congrArg norm heq
      rwa [norm_mul, norm_neg] at h
    have hcoeff : ‖χ.inputConstant μ x‖ = ‖product‖ / ‖divisor‖ := by
      rw [eq_div_iff hpos.ne']
      rw [mul_comm]
      exact hmul
    calc
      ‖χ.inputConstant μ x‖ = ‖product‖ / ‖divisor‖ := hcoeff
      _ ≤ ‖product‖ / δ := div_le_div_of_nonneg_left (norm_nonneg _) hδ hdiv_le
      _ = ‖product‖ * δ⁻¹ := by rw [div_eq_mul_inv]
  · rw [χ.constant_support μ x hch]
    simp only [norm_zero]
    exact mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hδ.le)

/-- The input-constant layer is at most the pole-margin reciprocal times the summed coefficient
products, when the damping argument is at most `1` and the amplitudes are at most `A`. -/
private theorem fastInputConstant_layer_le (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) {δ : ℝ} (hδ : 0 < δ)
    (hmargin : mixedChartPoleMargin S M x δ)
    (amp : ComplexSpace (S.left.count + S.right.count)) {A : ℝ} (hA : 0 ≤ A)
    (hamp : ∀ i, ‖amp i‖ ≤ A) (Dv : ℂ) (hDv : ‖Dv‖ ≤ 1)
    (hsum : Summable (fun μ : MixedFastIndex S =>
      ‖mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0)
        (mixedInputUnit (Φ.chart N M hN hM).inputLog x 0) μ‖ * A ^ additiveFastDegree μ)) :
    ‖fastLayerEval S true (fun μ => (Φ.chart N M hN hM).inputConstant μ x) amp Dv‖ ≤
      (∑' μ, ‖mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0)
        (mixedInputUnit (Φ.chart N M hN hM).inputLog x 0) μ‖ *
          A ^ additiveFastDegree μ) * δ⁻¹ := by
  let χ := Φ.chart N M hN hM
  let product : MixedFastIndex S → ℂ := fun μ =>
    mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0) (mixedInputUnit χ.inputLog x 0) μ
  have hterm : ∀ μ,
      ‖χ.inputConstant μ x * fastMonomial amp μ * Dv ^ fastDampingSteps S true μ‖ ≤
        δ⁻¹ * (‖product μ‖ * A ^ additiveFastDegree μ) := by
    intro μ
    have hcoeff := fastInputConstant_norm_le Φ hN hM x hx hδ hmargin μ
    have hm := norm_fastMonomial_le_of_le amp μ hamp
    have hpow : ‖Dv ^ fastDampingSteps S true μ‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hDv
    rw [norm_mul, norm_mul]
    have hprod : ‖χ.inputConstant μ x‖ * ‖fastMonomial amp μ‖ ≤
        (‖product μ‖ * δ⁻¹) * A ^ additiveFastDegree μ :=
      mul_le_mul hcoeff hm (norm_nonneg _) (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hδ.le))
    have hbound := mul_le_mul hprod hpow (norm_nonneg _)
      (mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hδ.le)) (pow_nonneg hA _))
    calc
      ‖χ.inputConstant μ x‖ * ‖fastMonomial amp μ‖ * ‖Dv ^ fastDampingSteps S true μ‖ ≤
          (‖product μ‖ * δ⁻¹) * A ^ additiveFastDegree μ * 1 := by
            simpa [mul_one] using hbound
      _ = δ⁻¹ * (‖product μ‖ * A ^ additiveFastDegree μ) := by ring
  have hG : Summable (fun μ => δ⁻¹ * (‖product μ‖ * A ^ additiveFastDegree μ)) :=
    hsum.mul_left δ⁻¹
  have htsum : ∑' μ, δ⁻¹ * (‖product μ‖ * A ^ additiveFastDegree μ) =
      δ⁻¹ * ∑' μ, ‖product μ‖ * A ^ additiveFastDegree μ := tsum_mul_left
  refine (tsum_of_norm_bounded hG.hasSum hterm).trans ?_
  rw [htsum]
  exact le_of_eq (by ring)

/-- Input-log coefficients are dominated by the chart majorant, uniformly in the clock ratio. -/
private theorem fastInputLog_sum_le (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) {v : ℂ}
    (hv : ‖v‖ < 4 * Φ.stateRadius) :
    Summable (fun μ : MixedFastIndex S =>
        ‖(Φ.chart N M hN hM).inputLog μ (x, v)‖ *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) ∧
      (∑' μ, ‖(Φ.chart N M hN hM).inputLog μ (x, v)‖ *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) < 1 / 16 := by
  let χ := Φ.chart N M hN hM
  have hA : 0 ≤ 4 * Φ.amplitude := mul_nonneg (by norm_num) Φ.amplitude_positive.le
  have hterm : ∀ μ : MixedFastIndex S,
      ‖χ.inputLog μ (x, v)‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ ≤
        χ.inputMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ := by
    intro μ
    exact mul_le_mul_of_nonneg_right (χ.input_bound μ x v hx hv) (pow_nonneg hA _)
  have hnonneg : ∀ μ : MixedFastIndex S,
      0 ≤ ‖χ.inputLog μ (x, v)‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
  have hsum : Summable (fun μ : MixedFastIndex S =>
      ‖χ.inputLog μ (x, v)‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ) :=
    χ.input_summable.of_nonneg_of_le hnonneg hterm
  refine ⟨hsum, ?_⟩
  exact lt_of_le_of_lt (hsum.tsum_le_tsum hterm χ.input_summable) χ.input_small

private theorem fastFinitePolynomial_coeff {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℂ)
    (m : Fin n →₀ ℕ) :
    (finiteFastPolynomial N c).coeff m = if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
  classical
  let S : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ S, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · rw [if_pos hN]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc
        m i ≤ ∑ j : Fin n, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [μm] using hN
    have hexp : e μm = m := by
      ext i
      simp [e, μm, Finsupp.equivFunOnFinite]
    have huniq {μ : Fin n → Fin (N + 1)} (he : e μ = m) : μ = μm := by
      funext i
      apply Fin.ext
      have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
      simpa [e, Finsupp.equivFunOnFinite, μm] using hi
    rw [Finset.sum_eq_single μm]
    · simp [hexp, μm]
    · intro μ _hμ hne
      have hnot : e μ ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · rw [if_neg hN]
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμN : (∑ i, (μ i).val) ≤ N := by
      simpa [S] using hμ
    have hnot : e μ ≠ m := by
      intro he
      have hcoord (i : Fin n) : (μ i).val = m i := by
        have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
        simpa [e, Finsupp.equivFunOnFinite] using hi
      have hsum : (∑ i : Fin n, (μ i).val) = ∑ i, m i :=
        Finset.sum_congr rfl (fun i _ => hcoord i)
      rw [hsum] at hμN
      exact hN hμN
    simp [hnot]

/-- A coefficient product is the sum of the products on the antidiagonal. -/
private theorem fastCoefficientProduct_eq {n : ℕ} (a b : (Fin n → ℕ) → ℂ)
    (μ : Fin n → ℕ) :
    mixedCoefficientProduct a b μ =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
        a (fun i => p.1 i) * b (fun i => p.2 i) := by
  classical
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  have hdegree (x : Fin n →₀ ℕ) (hx : x ≤ d) :
      (∑ i : Fin n, x i) ≤ additiveFastDegree μ := by
    dsimp [additiveFastDegree]
    calc
      (∑ i : Fin n, x i) ≤ ∑ i : Fin n, d i :=
        Finset.sum_le_sum fun i _ => hx i
      _ = ∑ i : Fin n, μ i := by simp [d, Finsupp.equivFunOnFinite]
  have hleft {p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)}
      (hp : p ∈ Finset.HasAntidiagonal.antidiagonal d) : p.1 ≤ d := by
    intro i
    have hi := congrArg (fun x : Fin n →₀ ℕ => x i)
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    rw [← hi]
    exact Nat.le_add_right _ _
  have hright {p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)}
      (hp : p ∈ Finset.HasAntidiagonal.antidiagonal d) : p.2 ≤ d := by
    intro i
    have hi := congrArg (fun x : Fin n →₀ ℕ => x i)
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    rw [← hi]
    exact Nat.le_add_left _ _
  change (finiteFastPolynomial (additiveFastDegree μ) a *
      finiteFastPolynomial (additiveFastDegree μ) b).coeff d = _
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [fastFinitePolynomial_coeff, if_pos (hdegree p.1 (hleft hp)),
    fastFinitePolynomial_coeff, if_pos (hdegree p.2 (hright hp))]

/-- A coefficient product is at most the sum of the absolute products on the antidiagonal. -/
private theorem norm_mixedCoefficientProduct_le {n : ℕ} (a b : (Fin n → ℕ) → ℂ)
    (μ : Fin n → ℕ) :
    ‖mixedCoefficientProduct a b μ‖ ≤
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
        ‖a (fun i => p.1 i)‖ * ‖b (fun i => p.2 i)‖ := by
  classical
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  have hdegree (x : Fin n →₀ ℕ) (hx : x ≤ d) :
      (∑ i : Fin n, x i) ≤ additiveFastDegree μ := by
    dsimp [additiveFastDegree]
    calc
      (∑ i : Fin n, x i) ≤ ∑ i : Fin n, d i :=
        Finset.sum_le_sum fun i _ => hx i
      _ = ∑ i : Fin n, μ i := by simp [d, Finsupp.equivFunOnFinite]
  have hleft {p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)}
      (hp : p ∈ Finset.HasAntidiagonal.antidiagonal d) : p.1 ≤ d := by
    intro i
    have hi := congrArg (fun x : Fin n →₀ ℕ => x i)
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    rw [← hi]
    exact Nat.le_add_right _ _
  have hright {p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)}
      (hp : p ∈ Finset.HasAntidiagonal.antidiagonal d) : p.2 ≤ d := by
    intro i
    have hi := congrArg (fun x : Fin n →₀ ℕ => x i)
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    rw [← hi]
    exact Nat.le_add_left _ _
  change ‖(finiteFastPolynomial (additiveFastDegree μ) a *
      finiteFastPolynomial (additiveFastDegree μ) b).coeff d‖ ≤ _
  rw [MvPolynomial.coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [fastFinitePolynomial_coeff, if_pos (hdegree p.1 (hleft hp)),
    fastFinitePolynomial_coeff, if_pos (hdegree p.2 (hright hp)), norm_mul]

set_option maxHeartbeats 8000000 in
/-- The weighted sum of a coefficient product is at most the product of the weighted sums. -/
private theorem fastCoefficientProduct_sum_le {n : ℕ} (a b : (Fin n → ℕ) → ℂ)
    {A : ℝ} (hA : 0 ≤ A)
    (hsuma : Summable (fun μ : Fin n → ℕ => ‖a μ‖ * A ^ additiveFastDegree μ))
    (hsumb : Summable (fun μ : Fin n → ℕ => ‖b μ‖ * A ^ additiveFastDegree μ)) :
    Summable (fun μ : Fin n → ℕ =>
        ‖mixedCoefficientProduct a b μ‖ * A ^ additiveFastDegree μ) ∧
      (∑' μ, ‖mixedCoefficientProduct a b μ‖ * A ^ additiveFastDegree μ) ≤
        (∑' μ, ‖a μ‖ * A ^ additiveFastDegree μ) *
          (∑' μ, ‖b μ‖ * A ^ additiveFastDegree μ) := by
  classical
  let e : (Fin n →₀ ℕ) ≃ (Fin n → ℕ) := Finsupp.equivFunOnFinite
  let Fa : (Fin n → ℕ) → ℝ := fun μ => ‖a μ‖ * A ^ additiveFastDegree μ
  let Fb : (Fin n → ℕ) → ℝ := fun μ => ‖b μ‖ * A ^ additiveFastDegree μ
  let G : (Fin n → ℕ) → ℝ := fun μ =>
    ‖mixedCoefficientProduct a b μ‖ * A ^ additiveFastDegree μ
  let fa : (Fin n →₀ ℕ) → ℝ := Fa ∘ e
  let fb : (Fin n →₀ ℕ) → ℝ := Fb ∘ e
  let gF : (Fin n →₀ ℕ) → ℝ := G ∘ e
  have hfa : Summable fa := by
    obtain ⟨s, hs⟩ := hsuma
    exact ((Equiv.hasSum_iff e).mpr hs).summable
  have hfb : Summable fb := by
    obtain ⟨s, hs⟩ := hsumb
    exact ((Equiv.hasSum_iff e).mpr hs).summable
  have htsuma : (∑' α, fa α) = ∑' μ, Fa μ := by
    obtain ⟨s, hs⟩ := hsuma
    exact (((Equiv.hasSum_iff e).mpr hs).tsum_eq).trans hs.tsum_eq.symm
  have htsumb : (∑' β, fb β) = ∑' μ, Fb μ := by
    obtain ⟨s, hs⟩ := hsumb
    exact (((Equiv.hasSum_iff e).mpr hs).tsum_eq).trans hs.tsum_eq.symm
  have hnonnega : ∀ α, 0 ≤ fa α := fun α =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
  have hnonnegb : ∀ β, 0 ≤ fb β := fun β =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
  have hfan : Summable (fun α => ‖fa α‖) := by
    have heq : (fun α => ‖fa α‖) = fa := by
      funext α
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonnega α)]
    rwa [heq]
  have hfbn : Summable (fun β => ‖fb β‖) := by
    have heq : (fun β => ‖fb β‖) = fb := by
      funext β
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonnegb β)]
    rwa [heq]
  have hprod : Summable (fun x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) => fa x.1 * fb x.2) :=
    summable_mul_of_summable_norm hfan hfbn
  have hanti : Summable (fun d : Fin n →₀ ℕ =>
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, fa p.1 * fb p.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul hprod
  have hterm : ∀ d : Fin n →₀ ℕ,
      gF d ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, fa p.1 * fb p.2 := by
    intro d
    have hcoe (α : Fin n →₀ ℕ) : (fun i => α i) = e α := by
      funext i
      rfl
    have hpoint := norm_mixedCoefficientProduct_le a b (e d)
    have hidx : Finsupp.equivFunOnFinite.symm (e d) = d := by
      change Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite d) = d
      exact Equiv.symm_apply_apply _ d
    have hpoint' :
        ‖mixedCoefficientProduct a b (e d)‖ ≤
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
            ‖a (fun i => p.1 i)‖ * ‖b (fun i => p.2 i)‖ := by
      rwa [hidx] at hpoint
    have hpoint'' :
        ‖mixedCoefficientProduct a b (e d)‖ ≤
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
            ‖a (e p.1)‖ * ‖b (e p.2)‖ :=
      hpoint'.trans (le_of_eq (Finset.sum_congr rfl fun p _ => by rw [hcoe p.1, hcoe p.2]))
    have hmul := mul_le_mul_of_nonneg_right hpoint'' (pow_nonneg hA (additiveFastDegree (e d)))
    refine le_trans (by simpa [gF, G, Function.comp_apply] using hmul) ?_
    rw [Finset.sum_mul]
    refine le_of_eq (Finset.sum_congr rfl fun p hp => ?_)
    have hsum : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hdeg : additiveFastDegree (e d) =
        additiveFastDegree (e p.1) + additiveFastDegree (e p.2) := by
      have hsumi (α : Fin n →₀ ℕ) : additiveFastDegree (e α) = ∑ i, α i := by
        simp only [additiveFastDegree]
        congr 1
      rw [hsumi d, hsumi p.1, hsumi p.2, ← hsum]
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    rw [hdeg, pow_add]
    simp only [fa, fb, Fa, Fb, Function.comp_apply]
    ring
  have hgnonneg : ∀ d, 0 ≤ gF d := fun d =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
  have hgF : Summable gF := hanti.of_nonneg_of_le hgnonneg hterm
  have hg : Summable G := by
    obtain ⟨s, hs⟩ := hgF
    exact ((Equiv.hasSum_iff e).mp hs).summable
  refine ⟨hg, ?_⟩
  have hleF : (∑' d : Fin n →₀ ℕ, gF d) ≤
      ∑' d : Fin n →₀ ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, fa p.1 * fb p.2 :=
    hgF.tsum_le_tsum hterm hanti
  have hclosed :
      (∑' d : Fin n →₀ ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, fa p.1 * fb p.2) =
        (∑' α, fa α) * ∑' β, fb β :=
    (hfa.tsum_mul_tsum_eq_tsum_sum_antidiagonal hfb hprod).symm
  have htsumg : (∑' μ, G μ) = ∑' d, gF d := by
    obtain ⟨s, hs⟩ := hg
    have hs' : HasSum gF s := (Equiv.hasSum_iff e).mpr hs
    exact hs.tsum_eq.trans hs'.tsum_eq.symm
  calc
    (∑' μ, ‖mixedCoefficientProduct a b μ‖ * A ^ additiveFastDegree μ) = ∑' d, gF d := by
      simpa [G] using htsumg
    _ ≤ ∑' d : Fin n →₀ ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, fa p.1 * fb p.2 := hleF
    _ = (∑' α, fa α) * ∑' β, fb β := hclosed
    _ = (∑' μ, Fa μ) * ∑' μ, Fb μ := by rw [htsuma, htsumb]
    _ = (∑' μ, ‖a μ‖ * A ^ additiveFastDegree μ) *
          (∑' μ, ‖b μ‖ * A ^ additiveFastDegree μ) := by simp [Fa, Fb]

/-- One weighted coefficient is at most the weighted sum. -/
private theorem fastWeighted_single_le {n : ℕ} (a : (Fin n → ℕ) → ℂ)
    {A : ℝ} (hA : 0 ≤ A) (μ : Fin n → ℕ)
    (hsum : Summable (fun ν : Fin n → ℕ => ‖a ν‖ * A ^ additiveFastDegree ν)) :
    ‖a μ‖ * A ^ additiveFastDegree μ ≤
      ∑' ν, ‖a ν‖ * A ^ additiveFastDegree ν :=
  hsum.le_tsum μ fun ν _ => mul_nonneg (norm_nonneg _) (pow_nonneg hA _)

/-- The constant coefficient is at most the weighted sum. -/
private theorem fastWeighted_const_le {n : ℕ} (a : (Fin n → ℕ) → ℂ)
    {A : ℝ} (hA : 0 ≤ A)
    (hsum : Summable (fun ν : Fin n → ℕ => ‖a ν‖ * A ^ additiveFastDegree ν)) :
    ‖a 0‖ ≤ ∑' ν, ‖a ν‖ * A ^ additiveFastDegree ν := by
  have h := fastWeighted_single_le a hA 0 hsum
  have hdeg : additiveFastDegree (0 : Fin n → ℕ) = 0 := by
    simp [additiveFastDegree]
  rw [hdeg, pow_zero, mul_one] at h
  exact h

/-- Removing the constant coefficient does not increase the weighted sum. -/
private theorem fastRemovedConst_sum_le {n : ℕ} (a : (Fin n → ℕ) → ℂ)
    {A : ℝ} (hA : 0 ≤ A)
    (hsum : Summable (fun ν : Fin n → ℕ => ‖a ν‖ * A ^ additiveFastDegree ν)) :
    Summable (fun μ : Fin n → ℕ =>
        ‖(if μ = 0 then (0 : ℂ) else a μ)‖ * A ^ additiveFastDegree μ) ∧
      (∑' μ, ‖(if μ = 0 then (0 : ℂ) else a μ)‖ * A ^ additiveFastDegree μ) ≤
        ∑' μ, ‖a μ‖ * A ^ additiveFastDegree μ := by
  let b : (Fin n → ℕ) → ℂ := fun μ => if μ = 0 then 0 else a μ
  have hterm : ∀ μ, ‖b μ‖ * A ^ additiveFastDegree μ ≤
      ‖a μ‖ * A ^ additiveFastDegree μ := by
    intro μ
    by_cases hμ : μ = 0
    · rw [hμ]
      simp only [b, if_pos rfl, norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
    · simp only [b, if_neg hμ]
      exact le_rfl
  have hnonneg : ∀ μ, 0 ≤ ‖b μ‖ * A ^ additiveFastDegree μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
  have hb : Summable (fun μ => ‖b μ‖ * A ^ additiveFastDegree μ) :=
    hsum.of_nonneg_of_le hnonneg hterm
  refine ⟨?_, hb.tsum_le_tsum hterm hsum⟩
  simpa [b] using hb

/-- Powers of a coefficient array, with the constant series at power zero. -/
private def fastArrayPow {n : ℕ} (a : (Fin n → ℕ) → ℂ) : ℕ → (Fin n → ℕ) → ℂ
  | 0, μ => if μ = 0 then 1 else 0
  | k + 1, μ => mixedCoefficientProduct a (fastArrayPow a k) μ

/-- The weighted sum of an array power is at most the corresponding power of the weighted sum. -/
private theorem fastArrayPow_weighted_le {n : ℕ} (a : (Fin n → ℕ) → ℂ)
    {A : ℝ} (hA : 0 ≤ A) (k : ℕ)
    (hsum : Summable (fun μ : Fin n → ℕ => ‖a μ‖ * A ^ additiveFastDegree μ)) :
    Summable (fun μ : Fin n → ℕ => ‖fastArrayPow a k μ‖ * A ^ additiveFastDegree μ) ∧
      (∑' μ, ‖fastArrayPow a k μ‖ * A ^ additiveFastDegree μ) ≤
        (∑' μ, ‖a μ‖ * A ^ additiveFastDegree μ) ^ k := by
  induction k with
  | zero =>
    have hs : HasSum (fun μ : Fin n → ℕ => if μ = 0 then (1 : ℝ) else 0) (1 : ℝ) :=
      hasSum_ite_eq 0 1
    have hfun : (fun μ : Fin n → ℕ => ‖fastArrayPow a 0 μ‖ * A ^ additiveFastDegree μ) =
        fun μ => if μ = 0 then (1 : ℝ) else 0 := by
      funext μ
      by_cases hμ : μ = 0
      · subst hμ
        simp [fastArrayPow, additiveFastDegree]
      · simp [fastArrayPow, hμ]
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact hs.summable
    · rw [hfun, hs.tsum_eq, pow_zero]
  | succ k ih =>
    have hmul := fastCoefficientProduct_sum_le a (fastArrayPow a k) hA hsum ih.1
    have hnonneg : 0 ≤ ∑' μ, ‖a μ‖ * A ^ additiveFastDegree μ :=
      tsum_nonneg fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
    refine ⟨?_, ?_⟩
    · simpa [fastArrayPow] using hmul.1
    · calc
        (∑' μ, ‖fastArrayPow a (k + 1) μ‖ * A ^ additiveFastDegree μ) =
            ∑' μ, ‖mixedCoefficientProduct a (fastArrayPow a k) μ‖ *
              A ^ additiveFastDegree μ := by
          simp [fastArrayPow]
        _ ≤ (∑' μ, ‖a μ‖ * A ^ additiveFastDegree μ) *
              (∑' μ, ‖fastArrayPow a k μ‖ * A ^ additiveFastDegree μ) := hmul.2
        _ ≤ (∑' μ, ‖a μ‖ * A ^ additiveFastDegree μ) *
              (∑' μ, ‖a μ‖ * A ^ additiveFastDegree μ) ^ k :=
          mul_le_mul_of_nonneg_left ih.2 hnonneg
        _ = (∑' μ, ‖a μ‖ * A ^ additiveFastDegree μ) ^ (k + 1) := by
          rw [pow_succ]
          ring

/-- Below the cutoff, a power of the finite fast polynomial has the array-power coefficients. -/
private theorem fastPolyPow_eq_arrayPow {n : ℕ} (a : (Fin n → ℕ) → ℂ)
    (N j : ℕ) (μ : Fin n → ℕ) (hμ : additiveFastDegree μ ≤ N) :
    ((finiteFastPolynomial N a) ^ j).coeff (Finsupp.equivFunOnFinite.symm μ) =
      fastArrayPow a j μ := by
  classical
  induction j generalizing μ with
  | zero =>
    set d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
    rw [pow_zero, MvPolynomial.coeff_one]
    simp only [fastArrayPow]
    by_cases h0 : μ = 0
    · subst h0
      have hd0 : d = 0 := Finsupp.equivFunOnFinite_symm_coe (0 : Fin n →₀ ℕ)
      simp [hd0]
    · have hd0 : d ≠ 0 := by
        intro hd
        apply h0
        exact (Equiv.apply_symm_apply Finsupp.equivFunOnFinite μ).symm.trans
          ((congrArg Finsupp.equivFunOnFinite hd).trans rfl)
      rw [if_neg h0, if_neg (Ne.symm hd0)]
  | succ j ih =>
    set d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
    rw [pow_succ, mul_comm (finiteFastPolynomial N a ^ j), MvPolynomial.coeff_mul, fastArrayPow,
      fastCoefficientProduct_eq]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hdeg1 : (∑ i, p.1 i) ≤ additiveFastDegree μ := by
      have hle : p.1 ≤ d := Finset.HasAntidiagonal.antidiagonal.fst_le hp
      dsimp [additiveFastDegree]
      calc
        (∑ i, p.1 i) ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => hle i
        _ = ∑ i, μ i := by simp [d, Finsupp.equivFunOnFinite]
    have hdeg2 : additiveFastDegree (fun i => p.2 i) ≤ N := by
      have hle : p.2 ≤ d := Finset.HasAntidiagonal.antidiagonal.snd_le hp
      have hsum2 : (∑ i, p.2 i) ≤ additiveFastDegree μ := by
        dsimp [additiveFastDegree]
        calc
          (∑ i, p.2 i) ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => hle i
          _ = ∑ i, μ i := by simp [d, Finsupp.equivFunOnFinite]
      exact hsum2.trans hμ
    rw [fastFinitePolynomial_coeff, if_pos (hdeg1.trans hμ)]
    have hpow := ih (fun i => p.2 i) hdeg2
    have hidx : Finsupp.equivFunOnFinite.symm (fun i => p.2 i) = p.2 :=
      Finsupp.equivFunOnFinite_symm_coe p.2
    rw [hidx] at hpow
    rw [hpow]

/-- With zero constant term, the exponential coefficient is the truncated exponential of the array. -/
private theorem fastExpUnit_eq {n : ℕ} (a : (Fin n → ℕ) → ℂ) (ha0 : a 0 = 0)
    (μ : Fin n → ℕ) :
    mixedCoefficientAnalytic Complex.exp a μ =
      ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
        fastArrayPow a j μ / (j.factorial : ℂ) := by
  classical
  dsimp only [mixedCoefficientAnalytic]
  have hP : finiteFastPolynomial (additiveFastDegree μ) a - MvPolynomial.C (a 0) =
      finiteFastPolynomial (additiveFastDegree μ) a := by
    rw [ha0, MvPolynomial.C_0, sub_zero]
  have hderiv (j : ℕ) : iteratedDeriv j Complex.exp (a 0) = 1 := by
    rw [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, ha0, Complex.exp_zero]
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _hj => ?_
  rw [MvPolynomial.coeff_C_mul, hderiv j, hP]
  have hpow := fastPolyPow_eq_arrayPow a (additiveFastDegree μ) j μ le_rfl
  rw [hpow]
  ring

set_option maxHeartbeats 8000000 in
/-- The weighted sum of an exponential with zero constant term is at most the exponential of the
weighted sum. -/
private theorem fastExpUnit_sum_le {n : ℕ} (a : (Fin n → ℕ) → ℂ) (ha0 : a 0 = 0)
    {A : ℝ} (hA : 0 ≤ A)
    (hsum : Summable (fun μ : Fin n → ℕ => ‖a μ‖ * A ^ additiveFastDegree μ)) :
    Summable (fun μ : Fin n → ℕ =>
        ‖mixedCoefficientAnalytic Complex.exp a μ‖ * A ^ additiveFastDegree μ) ∧
      (∑' μ, ‖mixedCoefficientAnalytic Complex.exp a μ‖ * A ^ additiveFastDegree μ) ≤
        Real.exp (∑' μ, ‖a μ‖ * A ^ additiveFastDegree μ) := by
  classical
  set σ : ℝ := ∑' μ, ‖a μ‖ * A ^ additiveFastDegree μ
  have hσ : 0 ≤ σ := tsum_nonneg fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
  let f : (Fin n → ℕ) → ℝ := fun μ =>
    ‖mixedCoefficientAnalytic Complex.exp a μ‖ * A ^ additiveFastDegree μ
  have hf0 : 0 ≤ f := fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
  have hterm (μ : Fin n → ℕ) :
      f μ ≤ ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
        ‖fastArrayPow a j μ‖ * A ^ additiveFastDegree μ / (j.factorial : ℝ) := by
    have hnorm : ‖mixedCoefficientAnalytic Complex.exp a μ‖ ≤
        ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
          ‖fastArrayPow a j μ‖ / (j.factorial : ℝ) := by
      rw [fastExpUnit_eq a ha0 μ]
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      apply le_of_eq
      rw [norm_div, Complex.norm_natCast]
    calc
      f μ ≤ (∑ j ∈ Finset.range (additiveFastDegree μ + 1),
          ‖fastArrayPow a j μ‖ / (j.factorial : ℝ)) * A ^ additiveFastDegree μ :=
        mul_le_mul_of_nonneg_right hnorm (pow_nonneg hA _)
      _ = ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
          ‖fastArrayPow a j μ‖ * A ^ additiveFastDegree μ / (j.factorial : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact div_mul_eq_mul_div _ _ _
  have harr (j : ℕ) := fastArrayPow_weighted_le a hA j hsum
  have hfin (u : Finset (Fin n → ℕ)) : ∑ μ ∈ u, f μ ≤ Real.exp σ := by
    let M : ℕ := u.sup additiveFastDegree
    have hM (μ) (hμ : μ ∈ u) : additiveFastDegree μ ≤ M := Finset.le_sup hμ
    have hgrow (μ) (hμ : μ ∈ u) :
        ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
          ‖fastArrayPow a j μ‖ * A ^ additiveFastDegree μ / (j.factorial : ℝ) ≤
        ∑ j ∈ Finset.range (M + 1),
          ‖fastArrayPow a j μ‖ * A ^ additiveFastDegree μ / (j.factorial : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro j hj
        simp only [Finset.mem_range] at hj ⊢
        exact Nat.lt_succ_of_le ((Nat.le_of_lt_succ hj).trans (hM μ hμ))
      · intro j _ _
        exact div_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hA _)) (Nat.cast_nonneg _)
    calc
      ∑ μ ∈ u, f μ ≤ ∑ μ ∈ u, ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
          ‖fastArrayPow a j μ‖ * A ^ additiveFastDegree μ / (j.factorial : ℝ) :=
        Finset.sum_le_sum fun μ _ => hterm μ
      _ ≤ ∑ μ ∈ u, ∑ j ∈ Finset.range (M + 1),
          ‖fastArrayPow a j μ‖ * A ^ additiveFastDegree μ / (j.factorial : ℝ) :=
        Finset.sum_le_sum fun μ hμ => hgrow μ hμ
      _ = ∑ j ∈ Finset.range (M + 1), ∑ μ ∈ u,
          ‖fastArrayPow a j μ‖ * A ^ additiveFastDegree μ / (j.factorial : ℝ) :=
        Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range (M + 1),
          (∑' ν, ‖fastArrayPow a j ν‖ * A ^ additiveFastDegree ν) / (j.factorial : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hsplit : ∑ μ ∈ u,
            ‖fastArrayPow a j μ‖ * A ^ additiveFastDegree μ / (j.factorial : ℝ) =
            (∑ μ ∈ u, ‖fastArrayPow a j μ‖ * A ^ additiveFastDegree μ) /
              (j.factorial : ℝ) := by
          calc
            ∑ μ ∈ u, ‖fastArrayPow a j μ‖ * A ^ additiveFastDegree μ / (j.factorial : ℝ) =
                ∑ μ ∈ u, ‖fastArrayPow a j μ‖ * A ^ additiveFastDegree μ *
                  (j.factorial : ℝ)⁻¹ := by
              refine Finset.sum_congr rfl fun μ _ => ?_
              exact div_eq_mul_inv _ _
            _ = (∑ μ ∈ u, ‖fastArrayPow a j μ‖ * A ^ additiveFastDegree μ) *
                  (j.factorial : ℝ)⁻¹ := (Finset.sum_mul _ _ _).symm
            _ = (∑ μ ∈ u, ‖fastArrayPow a j μ‖ * A ^ additiveFastDegree μ) /
                  (j.factorial : ℝ) := (div_eq_mul_inv _ _).symm
        rw [hsplit]
        exact div_le_div_of_nonneg_right
          ((harr j).1.sum_le_tsum u
            (fun μ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hA _)))
          (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (M + 1), σ ^ j / (j.factorial : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact div_le_div_of_nonneg_right (harr j).2 (Nat.cast_nonneg _)
      _ ≤ Real.exp σ := Real.sum_le_exp_of_nonneg hσ _
  refine ⟨summable_of_sum_le hf0 hfin, Real.tsum_le_of_sum_le hf0 hfin⟩

/-- At state zero the input unit is the exponential of a zero-constant log, so its weighted sum is at
most `exp(1/16)`. -/
private theorem fastInputUnit_sum_le (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) :
    Summable (fun μ : MixedFastIndex S =>
        ‖mixedInputUnit (Φ.chart N M hN hM).inputLog x 0 μ‖ *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) ∧
      (∑' μ, ‖mixedInputUnit (Φ.chart N M hN hM).inputLog x 0 μ‖ *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) ≤ Real.exp (1 / 16) := by
  let χ := Φ.chart N M hN hM
  have hA : 0 ≤ 4 * Φ.amplitude := mul_nonneg (by norm_num) Φ.amplitude_positive.le
  have hv : ‖(0 : ℂ)‖ < 4 * Φ.stateRadius := by
    rw [norm_zero]
    exact mul_pos (by norm_num) Φ.state_positive
  have hlog := fastInputLog_sum_le Φ hN hM x hx hv
  have ha0 : (fun μ : MixedFastIndex S => χ.inputLog μ (x, 0)) 0 = 0 := χ.input_zero x 0
  have hexp := fastExpUnit_sum_le (fun μ => χ.inputLog μ (x, 0)) ha0 hA hlog.1
  refine ⟨?_, ?_⟩
  · simpa [mixedInputUnit] using hexp.1
  · exact hexp.2.trans ((Real.exp_le_exp).2 hlog.2.le)

/-- The constant-equation product of the field at state zero and the input unit is summable, with a
bound independent of the clock ratio. -/
private theorem fastInputProduct_sum_le (h : S.damped = true) (Φ : MixedFastChartLibrary S)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) :
    Summable (fun μ : MixedFastIndex S =>
        ‖mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0)
          (mixedInputUnit (Φ.chart N M hN hM).inputLog x 0) μ‖ *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) ∧
      (∑' μ, ‖mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0)
          (mixedInputUnit (Φ.chart N M hN hM).inputLog x 0) μ‖ *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) ≤
        S.field.bound * (1 - 8 * Φ.amplitude / S.profileRadius)⁻¹ ^
          (S.left.count + S.right.count) * Real.exp (1 / 16) := by
  have hA : 0 ≤ 4 * Φ.amplitude := mul_nonneg (by norm_num) Φ.amplitude_positive.le
  have hwide : 2 * (4 * Φ.amplitude) < S.profileRadius := by
    linarith [Φ.amplitude_inside]
  have hparam4 : ‖x.2.2 - complexify S.parameterCenter‖ < 4 * Φ.parameterRadius := by
    have hx' := hx
    simp only [mixedFastChartDomain, Set.mem_ofPred_eq] at hx'
    exact hx'.2.2.2.1
  have hparam : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    hparam4.trans (by linarith [Φ.parameter_inside, Φ.parameter_positive])
  have hfield := fastChartField_zero_sum_le h hparam hA hwide
  have hunit := fastInputUnit_sum_le Φ hN hM x hx
  have hprod := fastCoefficientProduct_sum_le (fun ν => mixedChartField S x.2.2 ν 0)
    (mixedInputUnit (Φ.chart N M hN hM).inputLog x 0) hA hfield.1 hunit.1
  have hunit0 : 0 ≤ ∑' μ, ‖mixedInputUnit (Φ.chart N M hN hM).inputLog x 0 μ‖ *
      (4 * Φ.amplitude) ^ additiveFastDegree μ :=
    tsum_nonneg fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
  have hbound0 : 0 ≤ S.field.bound * (1 - 2 * (4 * Φ.amplitude) / S.profileRadius)⁻¹ ^
      (S.left.count + S.right.count) :=
    (tsum_nonneg fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA _)).trans hfield.2
  refine ⟨hprod.1, ?_⟩
  calc
    (∑' μ, ‖mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0)
        (mixedInputUnit (Φ.chart N M hN hM).inputLog x 0) μ‖ *
        (4 * Φ.amplitude) ^ additiveFastDegree μ) ≤
        (∑' μ, ‖mixedChartField S x.2.2 μ 0‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ) *
          (∑' μ, ‖mixedInputUnit (Φ.chart N M hN hM).inputLog x 0 μ‖ *
            (4 * Φ.amplitude) ^ additiveFastDegree μ) := hprod.2
    _ ≤ (S.field.bound * (1 - 2 * (4 * Φ.amplitude) / S.profileRadius)⁻¹ ^
          (S.left.count + S.right.count)) *
        (∑' μ, ‖mixedInputUnit (Φ.chart N M hN hM).inputLog x 0 μ‖ *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) :=
      mul_le_mul_of_nonneg_right hfield.2 hunit0
    _ ≤ (S.field.bound * (1 - 2 * (4 * Φ.amplitude) / S.profileRadius)⁻¹ ^
          (S.left.count + S.right.count)) * Real.exp (1 / 16) :=
      mul_le_mul_of_nonneg_left hunit.2 hbound0
    _ = S.field.bound * (1 - 8 * Φ.amplitude / S.profileRadius)⁻¹ ^
          (S.left.count + S.right.count) * Real.exp (1 / 16) := by ring

/-- The input-constant layer is at most a clock-free constant times the reciprocal of the pole margin. -/
private theorem fastInputConstant_uniform_le (h : S.damped = true) (Φ : MixedFastChartLibrary S)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) {δ : ℝ} (hδ : 0 < δ)
    (hmargin : mixedChartPoleMargin S M x δ)
    (amp : ComplexSpace (S.left.count + S.right.count))
    (hamp : ∀ i, ‖amp i‖ ≤ 4 * Φ.amplitude) (Dv : ℂ) (hDv : ‖Dv‖ ≤ 1) :
    ‖fastLayerEval S true (fun μ => (Φ.chart N M hN hM).inputConstant μ x) amp Dv‖ ≤
      (S.field.bound * (1 - 8 * Φ.amplitude / S.profileRadius)⁻¹ ^
        (S.left.count + S.right.count) * Real.exp (1 / 16)) * δ⁻¹ := by
  have hA : 0 ≤ 4 * Φ.amplitude := mul_nonneg (by norm_num) Φ.amplitude_positive.le
  have hsum := fastInputProduct_sum_le h Φ hN hM x hx
  have hlayer := fastInputConstant_layer_le Φ hN hM x hx hδ hmargin amp hA hamp Dv hDv hsum.1
  exact hlayer.trans (mul_le_mul_of_nonneg_right hsum.2 (inv_nonneg.mpr hδ.le))

/-- The constant term of a coefficient product is the product of the constant terms. -/
private theorem fastCoefficientProduct_const {n : ℕ} (a b : (Fin n → ℕ) → ℂ) :
    mixedCoefficientProduct a b 0 = a 0 * b 0 := by
  classical
  rw [fastCoefficientProduct_eq]
  have hz : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 :=
    Finsupp.equivFunOnFinite_symm_coe (0 : Fin n →₀ ℕ)
  rw [hz]
  have hmem : ((0, 0) : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) ∈
      Finset.HasAntidiagonal.antidiagonal 0 :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero 0)
  refine (Finset.sum_eq_single (0, 0) ?_ ?_).trans ?_
  · intro p hp hne
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h1 : p.1 = 0 := by
      ext i
      have hi : p.1 i + p.2 i = 0 := by
        rw [← Finsupp.add_apply, hsum]
        rfl
      exact (Nat.eq_zero_of_add_eq_zero hi).1
    have h2 : p.2 = 0 := by
      ext i
      have hi : p.1 i + p.2 i = 0 := by
        rw [← Finsupp.add_apply, hsum]
        rfl
      exact (Nat.eq_zero_of_add_eq_zero hi).2
    exact (hne (Prod.ext h1 h2)).elim
  · intro hnot
    exact (hnot hmem).elim
  · have hfun : (fun i : Fin n => (0 : Fin n →₀ ℕ) i) = 0 := by
      funext i
      rfl
    rw [hfun]

/-- A finite fast polynomial is additive in its coefficient array. -/
private theorem fastFinitePolynomial_add {n : ℕ} (N : ℕ) (a b : (Fin n → ℕ) → ℂ) :
    finiteFastPolynomial N (fun μ => a μ + b μ) =
      finiteFastPolynomial N a + finiteFastPolynomial N b := by
  classical
  ext m
  rw [MvPolynomial.coeff_add, fastFinitePolynomial_coeff, fastFinitePolynomial_coeff,
    fastFinitePolynomial_coeff]
  by_cases hN : ∑ i, m i ≤ N
  · simp [hN]
  · simp [hN]

/-- A coefficient product is additive in its first factor. -/
private theorem fastCoefficientProduct_add_left {n : ℕ} (a b c : (Fin n → ℕ) → ℂ)
    (μ : Fin n → ℕ) :
    mixedCoefficientProduct (fun ν => a ν + b ν) c μ =
      mixedCoefficientProduct a c μ + mixedCoefficientProduct b c μ := by
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  change (finiteFastPolynomial (additiveFastDegree μ) (fun ν => a ν + b ν) *
      finiteFastPolynomial (additiveFastDegree μ) c).coeff d =
    (finiteFastPolynomial (additiveFastDegree μ) a *
        finiteFastPolynomial (additiveFastDegree μ) c).coeff d +
      (finiteFastPolynomial (additiveFastDegree μ) b *
        finiteFastPolynomial (additiveFastDegree μ) c).coeff d
  rw [fastFinitePolynomial_add, add_mul, MvPolynomial.coeff_add]

/-- Multiplying on the left by the constant series `1` does not change the coefficients. -/
private theorem fastCoefficientProduct_one_left {n : ℕ} (a : (Fin n → ℕ) → ℂ)
    (μ : Fin n → ℕ) :
    mixedCoefficientProduct (fun ν => if ν = 0 then (1 : ℂ) else 0) a μ = a μ := by
  classical
  rw [fastCoefficientProduct_eq]
  set d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  have hmem : ((0, d) : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) ∈
      Finset.HasAntidiagonal.antidiagonal d :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add d)
  refine (Finset.sum_eq_single (0, d) ?_ ?_).trans ?_
  · intro p hp hne
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp0 : p.1 = 0
    · have hp2 : p.2 = d := by
        rw [hp0, zero_add] at hsum
        exact hsum
      exact (hne (Prod.ext hp0 hp2)).elim
    · have hfun : (fun i => p.1 i) ≠ 0 := by
        intro h
        apply hp0
        ext i
        exact congrFun h i
      rw [if_neg hfun, zero_mul]
  · intro hnot
    exact (hnot hmem).elim
  · have hfun0 : (fun i : Fin n => (0 : Fin n →₀ ℕ) i) = 0 := by
      funext i
      rfl
    have hfun : (fun i => d i) = μ := by
      funext i
      have happly : Finsupp.equivFunOnFinite d = μ :=
        Equiv.apply_symm_apply Finsupp.equivFunOnFinite μ
      exact congrFun happly i
    rw [hfun0, if_pos rfl, one_mul, hfun]

set_option maxHeartbeats 8000000 in
/-- A right inverse of a series with constant term `1` and weighted sum less than `2` has weighted
sum at most the reciprocal of the remaining contraction. -/
private theorem fastRightInverse_sum_le {n : ℕ} (b f : (Fin n → ℕ) → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hb0 : b 0 = 1)
    (hprod : ∀ μ, mixedCoefficientProduct b f μ = if μ = 0 then 1 else 0)
    (hsumb : Summable (fun μ : Fin n → ℕ => ‖b μ‖ * A ^ additiveFastDegree μ))
    (hsumf : Summable (fun μ : Fin n → ℕ => ‖f μ‖ * A ^ additiveFastDegree μ))
    (hsmall : (∑' μ, ‖b μ‖ * A ^ additiveFastDegree μ) < 2) :
    (∑' μ, ‖f μ‖ * A ^ additiveFastDegree μ) ≤
      (2 - ∑' μ, ‖b μ‖ * A ^ additiveFastDegree μ)⁻¹ := by
  classical
  let oneSeries : (Fin n → ℕ) → ℂ := fun μ => if μ = 0 then 1 else 0
  let c : (Fin n → ℕ) → ℂ := fun μ => if μ = 0 then 0 else b μ
  have hsplit (μ) : b μ = oneSeries μ + c μ := by
    by_cases hμ : μ = 0
    · simp [oneSeries, c, hμ, hb0]
    · simp [oneSeries, c, hμ]
  have hsumc := fastRemovedConst_sum_le b hA hsumb
  set SB : ℝ := ∑' μ, ‖b μ‖ * A ^ additiveFastDegree μ
  set SF : ℝ := ∑' μ, ‖f μ‖ * A ^ additiveFastDegree μ
  set SC : ℝ := ∑' μ, ‖c μ‖ * A ^ additiveFastDegree μ
  have hfupd : Summable (Function.update (fun μ => ‖b μ‖ * A ^ additiveFastDegree μ) 0 0) := by
    refine hsumb.of_nonneg_of_le ?_ ?_
    · intro μ
      by_cases hμ : μ = 0
      · rw [Function.update_apply, if_pos hμ]
      · rw [Function.update_apply, if_neg hμ]
        exact mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
    · intro μ
      by_cases hμ : μ = 0
      · rw [Function.update_apply, if_pos hμ]
        exact mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
      · rw [Function.update_apply, if_neg hμ]
  have hraw :=
    Summable.tsum_eq_add_tsum_ite'
      (f := fun μ : Fin n → ℕ => ‖b μ‖ * A ^ additiveFastDegree μ)
      (0 : Fin n → ℕ) hfupd
  have hdeg0 : additiveFastDegree (0 : Fin n → ℕ) = 0 := by
    simp [additiveFastDegree]
  have hnorm0 : ‖b 0‖ = 1 := by
    rw [hb0, norm_one]
  have hcst (μ : Fin n → ℕ) : ‖c μ‖ * A ^ additiveFastDegree μ =
      if μ = 0 then 0 else ‖b μ‖ * A ^ additiveFastDegree μ := by
    by_cases hμ : μ = 0
    · simp [c, hμ]
    · simp [c, hμ]
  have hSC : SC = ∑' μ, if μ = 0 then 0 else ‖b μ‖ * A ^ additiveFastDegree μ := by
    have hfun : (fun μ => ‖c μ‖ * A ^ additiveFastDegree μ) =
        fun μ => if μ = 0 then 0 else ‖b μ‖ * A ^ additiveFastDegree μ := by
      funext μ
      exact hcst μ
    unfold SC
    rw [hfun]
  have hgap : SB = 1 + SC := by
    unfold SB
    rw [hraw, hdeg0, pow_zero, hnorm0, one_mul, ← hSC]
  have heq (μ) : f μ + mixedCoefficientProduct c f μ = if μ = 0 then 1 else 0 := by
    have h := hprod μ
    have hbc : (fun ν => oneSeries ν + c ν) = b := by
      funext ν
      exact (hsplit ν).symm
    rw [← hbc, fastCoefficientProduct_add_left, fastCoefficientProduct_one_left] at h
    exact h
  have hnorm (μ) : ‖f μ‖ ≤
      ‖(if μ = 0 then (1 : ℂ) else 0)‖ + ‖mixedCoefficientProduct c f μ‖ := by
    calc
      ‖f μ‖ = ‖(f μ + mixedCoefficientProduct c f μ) - mixedCoefficientProduct c f μ‖ := by
        congr 1
        ring
      _ ≤ ‖f μ + mixedCoefficientProduct c f μ‖ + ‖mixedCoefficientProduct c f μ‖ :=
        norm_sub_le _ _
      _ = ‖(if μ = 0 then (1 : ℂ) else 0)‖ + ‖mixedCoefficientProduct c f μ‖ := by
        rw [heq μ]
  have hprodsum := fastCoefficientProduct_sum_le c f hA hsumc.1 hsumf
  have hdelta : HasSum (fun μ : Fin n → ℕ => if μ = 0 then (1 : ℝ) else 0) 1 :=
    hasSum_ite_eq 0 1
  have hterm (μ) : ‖f μ‖ * A ^ additiveFastDegree μ ≤
      (if μ = 0 then (1 : ℝ) else 0) +
        ‖mixedCoefficientProduct c f μ‖ * A ^ additiveFastDegree μ := by
    have hif : ‖(if μ = 0 then (1 : ℂ) else 0)‖ * A ^ additiveFastDegree μ =
        if μ = 0 then (1 : ℝ) else 0 := by
      by_cases hμ : μ = 0
      · simp [hμ, additiveFastDegree]
      · simp [hμ]
    calc
      ‖f μ‖ * A ^ additiveFastDegree μ ≤
          (‖(if μ = 0 then (1 : ℂ) else 0)‖ + ‖mixedCoefficientProduct c f μ‖) *
            A ^ additiveFastDegree μ :=
        mul_le_mul_of_nonneg_right (hnorm μ) (pow_nonneg hA _)
      _ = ‖(if μ = 0 then (1 : ℂ) else 0)‖ * A ^ additiveFastDegree μ +
            ‖mixedCoefficientProduct c f μ‖ * A ^ additiveFastDegree μ := by ring
      _ = (if μ = 0 then (1 : ℝ) else 0) +
            ‖mixedCoefficientProduct c f μ‖ * A ^ additiveFastDegree μ := by rw [hif]
  have hRHS : Summable (fun μ => (if μ = 0 then (1 : ℝ) else 0) +
      ‖mixedCoefficientProduct c f μ‖ * A ^ additiveFastDegree μ) :=
    hdelta.summable.add hprodsum.1
  have hSF : SF ≤ 1 + SC * SF := by
    have hle := hsumf.tsum_le_tsum hterm hRHS
    have hclosed : (∑' μ, ((if μ = 0 then (1 : ℝ) else 0) +
        ‖mixedCoefficientProduct c f μ‖ * A ^ additiveFastDegree μ)) =
        1 + ∑' μ, ‖mixedCoefficientProduct c f μ‖ * A ^ additiveFastDegree μ := by
      rw [hdelta.summable.tsum_add hprodsum.1, hdelta.tsum_eq]
    rw [hclosed] at hle
    have hprodle : (∑' μ, ‖mixedCoefficientProduct c f μ‖ * A ^ additiveFastDegree μ) ≤
        SC * SF := by
      unfold SC SF
      exact hprodsum.2
    calc
      SF ≤ 1 + ∑' μ, ‖mixedCoefficientProduct c f μ‖ * A ^ additiveFastDegree μ := by
        unfold SF
        exact hle
      _ ≤ 1 + SC * SF := by
        rw [add_comm (1 : ℝ), add_comm (1 : ℝ) (SC * SF)]
        exact add_le_add_left hprodle 1
  have hpos : 0 < 2 - SB := by linarith [hsmall]
  have hmul : (2 - SB) * SF ≤ 1 := by
    have hrest : SF - SC * SF ≤ 1 := by linarith [hSF]
    calc
      (2 - SB) * SF = (1 - SC) * SF := by
        rw [hgap]
        ring
      _ = SF - SC * SF := by ring
      _ ≤ 1 := hrest
  rw [← one_div]
  exact (le_div_iff₀' hpos).2 hmul

/-- At total degree zero, state composition ignores the substituted series and returns the outer
family at the zero multi-index and scalar zero. -/
private theorem fastStateComposition_zero (F : MixedFastIndex S → ℂ → ℂ)
    (φ : MixedFastIndex S → ℂ) :
    mixedStateComposition S F φ 0 = F (0 : MixedFastIndex S) 0 := by
  classical
  have hN : additiveFastDegree (0 : MixedFastIndex S) = 0 := by
    simp [additiveFastDegree]
  unfold mixedStateComposition
  rw [hN]
  dsimp only
  have hpoly : mixedStateTaylorPolynomial S F 0 =
      MvPolynomial.C (F (0 : MixedFastIndex S) 0) := by
    ext m
    unfold mixedStateTaylorPolynomial
    rw [fastFinitePolynomial_coeff, MvPolynomial.coeff_C]
    by_cases hm : m = 0
    · subst hm
      have hle : (∑ i, (0 : Fin (S.left.count + S.right.count + 1) →₀ ℕ) i) ≤ 0 := by simp
      rw [if_pos hle, if_pos rfl]
      dsimp only
      simp only [Pi.zero_apply, Finsupp.coe_zero, iteratedDeriv_zero, Nat.factorial_zero,
        Nat.cast_one, div_one]
      congr 1
    · have hsum : ¬ (∑ i, m i) ≤ 0 := by
        intro hle
        apply hm
        ext i
        have hi : m i ≤ ∑ j, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        exact Nat.eq_zero_of_le_zero (hi.trans hle)
      rw [if_neg hsum, if_neg (Ne.symm hm)]
  rw [hpoly, MvPolynomial.eval₂Hom_C]
  have hz : Finsupp.equivFunOnFinite.symm (0 : MixedFastIndex S) = 0 :=
    Finsupp.equivFunOnFinite_symm_coe
      (0 : Fin (S.left.count + S.right.count) →₀ ℕ)
  rw [hz, MvPolynomial.coeff_C, if_pos rfl]

/-- The input unit is `1` at the zero multi-index, for every scalar. -/
private theorem fastInputUnit_zero (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : MixedChartParameter S) (v : ℂ) :
    mixedInputUnit (Φ.chart N M hN hM).inputLog x v 0 = 1 := by
  have ha0 : (fun μ => (Φ.chart N M hN hM).inputLog μ (x, v)) 0 = 0 :=
    (Φ.chart N M hN hM).input_zero x v
  rw [mixedInputUnit, fastExpUnit_eq (fun μ => (Φ.chart N M hN hM).inputLog μ (x, v)) ha0 0]
  simp [additiveFastDegree, fastArrayPow, Nat.factorial_zero]

/-- The input unit composed with the graph has constant term `1`. -/
private theorem fastComposedUnit_zero (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : MixedChartParameter S) :
    mixedStateComposition S (fun κ v => mixedInputUnit (Φ.chart N M hN hM).inputLog x v κ)
      (fun κ => (Φ.chart N M hN hM).graph κ x) 0 = 1 := by
  rw [fastStateComposition_zero]
  exact fastInputUnit_zero Φ hN hM x 0

/-- Graph coefficients are dominated by the chart majorant, uniformly in the clock ratio. -/
private theorem fastGraph_sum_le (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) :
    Summable (fun μ : MixedFastIndex S =>
        ‖(Φ.chart N M hN hM).graph μ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ) ∧
      (∑' μ, ‖(Φ.chart N M hN hM).graph μ x‖ *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) < Φ.stateRadius / 16 := by
  let χ := Φ.chart N M hN hM
  have hA : 0 ≤ 4 * Φ.amplitude := mul_nonneg (by norm_num) Φ.amplitude_positive.le
  have hterm : ∀ μ : MixedFastIndex S,
      ‖χ.graph μ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ ≤
        χ.graphMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ := by
    intro μ
    exact mul_le_mul_of_nonneg_right (χ.graph_bound μ x hx) (pow_nonneg hA _)
  have hnonneg : ∀ μ : MixedFastIndex S,
      0 ≤ ‖χ.graph μ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
  have hsum : Summable (fun μ : MixedFastIndex S =>
      ‖χ.graph μ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ) :=
    χ.graph_summable.of_nonneg_of_le hnonneg hterm
  refine ⟨hsum, ?_⟩
  exact lt_of_le_of_lt (hsum.tsum_le_tsum hterm χ.graph_summable) χ.graph_small

/-- Balanced-detuning coefficients are dominated by the chart majorant, uniformly in the clock ratio. -/
private theorem fastBeta_sum_le (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) :
    Summable (fun μ : MixedFastIndex S =>
        ‖(Φ.chart N M hN hM).beta μ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ) ∧
      (∑' μ, ‖(Φ.chart N M hN hM).beta μ x‖ *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) < 1 / 4 := by
  let χ := Φ.chart N M hN hM
  have hA : 0 ≤ 4 * Φ.amplitude := mul_nonneg (by norm_num) Φ.amplitude_positive.le
  have hterm : ∀ μ : MixedFastIndex S,
      ‖χ.beta μ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ ≤
        χ.betaMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ := by
    intro μ
    exact mul_le_mul_of_nonneg_right (χ.beta_bound μ x hx) (pow_nonneg hA _)
  have hnonneg : ∀ μ : MixedFastIndex S,
      0 ≤ ‖χ.beta μ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
  have hsum : Summable (fun μ : MixedFastIndex S =>
      ‖χ.beta μ x‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ) :=
    χ.beta_summable.of_nonneg_of_le hnonneg hterm
  refine ⟨hsum, ?_⟩
  exact lt_of_le_of_lt (hsum.tsum_le_tsum hterm χ.beta_summable) χ.beta_small

/-- The input unit stays under `exp (1 / 16)` at every scalar inside the state disk. -/
private theorem fastInputUnit_disk_sum_le (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) {v : ℂ}
    (hv : ‖v‖ < 4 * Φ.stateRadius) :
    Summable (fun μ : MixedFastIndex S =>
        ‖mixedInputUnit (Φ.chart N M hN hM).inputLog x v μ‖ *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) ∧
      (∑' μ, ‖mixedInputUnit (Φ.chart N M hN hM).inputLog x v μ‖ *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) ≤ Real.exp (1 / 16) := by
  let χ := Φ.chart N M hN hM
  have hA : 0 ≤ 4 * Φ.amplitude := mul_nonneg (by norm_num) Φ.amplitude_positive.le
  have hlog := fastInputLog_sum_le Φ hN hM x hx hv
  have ha0 : (fun μ : MixedFastIndex S => χ.inputLog μ (x, v)) 0 = 0 := χ.input_zero x v
  have hexp := fastExpUnit_sum_le (fun μ => χ.inputLog μ (x, v)) ha0 hA hlog.1
  refine ⟨?_, ?_⟩
  · simpa [mixedInputUnit] using hexp.1
  · exact hexp.2.trans ((Real.exp_le_exp).2 hlog.2.le)

/-- At a fixed chart point, the input log is analytic in the external scalar on the state disk. -/
private theorem fastInputLog_slice_analytic (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) (μ : MixedFastIndex S) :
    AnalyticOnNhd ℂ (fun z : ℂ => (Φ.chart N M hN hM).inputLog μ (x, z))
      (Metric.ball (0 : ℂ) (4 * Φ.stateRadius)) := by
  let χ := Φ.chart N M hN hM
  have hslice := (χ.input_analytic μ).curry_right (x := x)
  refine hslice.mono ?_
  intro z hz
  rw [Set.mem_ofPred]
  refine ⟨hx, ?_⟩
  simpa [Metric.mem_ball, dist_zero_right] using hz

set_option maxHeartbeats 8000000 in
/-- Array powers of the input log stay analytic in the external scalar on the state disk. -/
private theorem fastArrayPow_input_analytic (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    (k : ℕ) (μ : MixedFastIndex S) :
    AnalyticOnNhd ℂ
      (fun z : ℂ => fastArrayPow (fun ν => (Φ.chart N M hN hM).inputLog ν (x, z)) k μ)
      (Metric.ball (0 : ℂ) (4 * Φ.stateRadius)) := by
  let χ := Φ.chart N M hN hM
  let ball : Set ℂ := Metric.ball 0 (4 * Φ.stateRadius)
  suffices ∀ k μ, AnalyticOnNhd ℂ
      (fun z : ℂ => fastArrayPow (fun ν => χ.inputLog ν (x, z)) k μ) ball from this k μ
  intro k
  induction k with
  | zero =>
    intro μ
    by_cases hμ : μ = 0
    · refine AnalyticOnNhd.congr (s := ball) (Metric.isOpen_ball (x := 0) (ε := 4 * Φ.stateRadius))
        (analyticOnNhd_const (v := (1 : ℂ)) (s := ball)) ?_
      intro z _
      simp only [fastArrayPow, hμ, if_true]
    · refine AnalyticOnNhd.congr (s := ball) (Metric.isOpen_ball (x := 0) (ε := 4 * Φ.stateRadius))
        (analyticOnNhd_const (v := (0 : ℂ)) (s := ball)) ?_
      intro z _
      simp only [fastArrayPow, hμ, if_false]
  | succ k ih =>
    intro μ
    let d : Fin (S.left.count + S.right.count) →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
    have hpt : ∀ z : ℂ,
        fastArrayPow (fun ν => χ.inputLog ν (x, z)) (k + 1) μ =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
            χ.inputLog (fun i => p.1 i) (x, z) *
              fastArrayPow (fun ν => χ.inputLog ν (x, z)) k (fun i => p.2 i) := by
      intro z
      simp only [fastArrayPow]
      exact fastCoefficientProduct_eq (fun ν => χ.inputLog ν (x, z))
        (fastArrayPow (fun ν => χ.inputLog ν (x, z)) k) μ
    have hraw : AnalyticOnNhd ℂ
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, fun z : ℂ =>
          χ.inputLog (fun i => p.1 i) (x, z) *
            fastArrayPow (fun ν => χ.inputLog ν (x, z)) k (fun i => p.2 i)) ball :=
      Finset.analyticOnNhd_sum (Finset.HasAntidiagonal.antidiagonal d) fun p _hp =>
        (fastInputLog_slice_analytic Φ hN hM x hx (fun i => p.1 i)).mul (ih (fun i => p.2 i))
    have hsum : AnalyticOnNhd ℂ
        (fun z : ℂ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
          χ.inputLog (fun i => p.1 i) (x, z) *
            fastArrayPow (fun ν => χ.inputLog ν (x, z)) k (fun i => p.2 i)) ball :=
      hraw.congr (s := ball) (Metric.isOpen_ball (x := 0) (ε := 4 * Φ.stateRadius)) fun z _ => by
        rw [Finset.sum_apply]
    exact hsum.congr (s := ball) (Metric.isOpen_ball (x := 0) (ε := 4 * Φ.stateRadius))
      fun z _ => (hpt z).symm

/-- The input unit is analytic in the external scalar on the state disk. -/
private theorem fastInputUnit_slice_analytic (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) (μ : MixedFastIndex S) :
    AnalyticOnNhd ℂ (fun z : ℂ => mixedInputUnit (Φ.chart N M hN hM).inputLog x z μ)
      (Metric.ball (0 : ℂ) (4 * Φ.stateRadius)) := by
  let χ := Φ.chart N M hN hM
  let ball : Set ℂ := Metric.ball 0 (4 * Φ.stateRadius)
  have hpt : ∀ z : ℂ, mixedInputUnit χ.inputLog x z μ =
      ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
        fastArrayPow (fun ν => χ.inputLog ν (x, z)) j μ / (j.factorial : ℂ) := by
    intro z
    have ha0 : (fun ν => χ.inputLog ν (x, z)) 0 = 0 := χ.input_zero x z
    rw [mixedInputUnit, fastExpUnit_eq (fun ν => χ.inputLog ν (x, z)) ha0 μ]
  have hraw : AnalyticOnNhd ℂ
      (∑ j ∈ Finset.range (additiveFastDegree μ + 1), fun z : ℂ =>
        fastArrayPow (fun ν => χ.inputLog ν (x, z)) j μ / (j.factorial : ℂ)) ball :=
    Finset.analyticOnNhd_sum (Finset.range (additiveFastDegree μ + 1)) fun j _hj =>
      (fastArrayPow_input_analytic Φ hN hM x hx j μ).div_const (c := (j.factorial : ℂ))
  have hsum : AnalyticOnNhd ℂ
      (fun z : ℂ => ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
        fastArrayPow (fun ν => χ.inputLog ν (x, z)) j μ / (j.factorial : ℂ)) ball :=
    hraw.congr (s := ball) (Metric.isOpen_ball (x := 0) (ε := 4 * Φ.stateRadius)) fun z _ => by
      rw [Finset.sum_apply]
  exact hsum.congr (s := ball) (Metric.isOpen_ball (x := 0) (ε := 4 * Φ.stateRadius))
    fun z _ => (hpt z).symm

/-- A complex scalar of unit modulus aligning a vector with its norm. -/
private theorem fastUnitPhase (w : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c * w = (‖w‖ : ℂ) := by
  obtain ⟨c, hc, hmul⟩ := Complex.exists_norm_eq_mul_self w
  exact ⟨c, hc, hmul.symm⟩

set_option maxHeartbeats 8000000 in
/-- Scalar Taylor coefficients of the input unit are bounded by `exp (1 / 16) / R ^ j`. -/
private theorem fastInputUnit_taylor_sum_le (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    {R : ℝ} (hR : 0 < R) (hRlt : R < 4 * Φ.stateRadius) (j : ℕ) :
    Summable (fun μ : MixedFastIndex S =>
        ‖iteratedDeriv j (fun z : ℂ => mixedInputUnit (Φ.chart N M hN hM).inputLog x z μ) 0 /
            (j.factorial : ℂ)‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ) ∧
      (∑' μ, ‖iteratedDeriv j
            (fun z : ℂ => mixedInputUnit (Φ.chart N M hN hM).inputLog x z μ) 0 /
          (j.factorial : ℂ)‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ) ≤
        Real.exp (1 / 16) / R ^ j := by
  classical
  let χ := Φ.chart N M hN hM
  let A : ℝ := 4 * Φ.amplitude
  have hA : 0 < A := mul_pos (by norm_num) Φ.amplitude_positive
  let unit : MixedFastIndex S → ℂ → ℂ := fun μ z => mixedInputUnit χ.inputLog x z μ
  let term : MixedFastIndex S → ℝ := fun μ =>
    ‖iteratedDeriv j (unit μ) 0 / (j.factorial : ℂ)‖ * A ^ additiveFastDegree μ
  have hterm0 : ∀ μ, 0 ≤ term μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _)
  have hfin : ∀ s : Finset (MixedFastIndex S), ∑ μ ∈ s, term μ ≤ Real.exp (1 / 16) / R ^ j := by
    intro s
    let phase : MixedFastIndex S → ℂ := fun μ =>
      Classical.choose (fastUnitPhase (iteratedDeriv j (unit μ) 0))
    have hphase : ∀ μ, ‖phase μ‖ = 1 ∧
        phase μ * iteratedDeriv j (unit μ) 0 = (‖iteratedDeriv j (unit μ) 0‖ : ℂ) :=
      fun μ => Classical.choose_spec (fastUnitPhase (iteratedDeriv j (unit μ) 0))
    let coeff : MixedFastIndex S → ℂ := fun μ => phase μ * (A ^ additiveFastDegree μ : ℂ)
    let F : ℂ → ℂ := fun z => ∑ μ ∈ s, coeff μ * unit μ z
    have hcd : ∀ μ ∈ s, ContDiffAt ℂ j (fun z : ℂ => coeff μ * unit μ z) 0 := by
      intro μ _hμ
      have h0 : (0 : ℂ) ∈ Metric.ball 0 (4 * Φ.stateRadius) := by
        simp only [Metric.mem_ball, dist_zero_right, norm_zero]
        exact mul_pos (by norm_num) Φ.state_positive
      have ha : AnalyticAt ℂ (fun z : ℂ => coeff μ * unit μ z) 0 :=
        ((analyticOnNhd_const (v := coeff μ)).mul
          (fastInputUnit_slice_analytic Φ hN hM x hx μ)) 0 h0
      exact ha.contDiffAt (n := j)
    have hderiv : iteratedDeriv j F 0 =
        ∑ μ ∈ s, ((‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ : ℝ) : ℂ) := by
      have hfun := iteratedDeriv_fun_sum (f := fun μ z => coeff μ * unit μ z) hcd
      have hFeq : F = fun z => ∑ μ ∈ s, coeff μ * unit μ z := rfl
      rw [hFeq, hfun]
      refine Finset.sum_congr rfl fun μ _hμ => ?_
      rw [iteratedDeriv_const_mul_field]
      calc
        coeff μ * iteratedDeriv j (unit μ) 0
            = (A ^ additiveFastDegree μ : ℂ) * (phase μ * iteratedDeriv j (unit μ) 0) := by
              simp only [coeff]
              ring
        _ = (A ^ additiveFastDegree μ : ℂ) * (‖iteratedDeriv j (unit μ) 0‖ : ℂ) := by
              rw [(hphase μ).2]
        _ = ((‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ : ℝ) : ℂ) := by
              rw [mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have hnorm : ‖iteratedDeriv j F 0‖ =
        ∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ := by
      rw [hderiv, ← Complex.ofReal_sum, Complex.norm_real]
      exact Real.norm_of_nonneg (Finset.sum_nonneg fun μ _ =>
        mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _))
    have hFraw : AnalyticOnNhd ℂ
        (∑ μ ∈ s, fun z : ℂ => coeff μ * unit μ z) (Metric.ball 0 (4 * Φ.stateRadius)) :=
      Finset.analyticOnNhd_sum s fun μ _hμ =>
        (analyticOnNhd_const (v := coeff μ)).mul (fastInputUnit_slice_analytic Φ hN hM x hx μ)
    have hFanalytic : AnalyticOnNhd ℂ F (Metric.ball 0 (4 * Φ.stateRadius)) :=
      hFraw.congr (s := Metric.ball 0 (4 * Φ.stateRadius))
        (Metric.isOpen_ball (x := 0) (ε := 4 * Φ.stateRadius)) fun z _ => by
        rw [Finset.sum_apply]
    have hsub : closure (Metric.ball (0 : ℂ) R) ⊆ Metric.ball 0 (4 * Φ.stateRadius) := by
      intro z hz
      have hzc : z ∈ Metric.closedBall 0 R := Metric.closure_ball_subset_closedBall hz
      have hzn : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hzc
      rw [Metric.mem_ball, dist_zero_right]
      exact hzn.trans_lt hRlt
    have hdc : DiffContOnCl ℂ F (Metric.ball 0 R) :=
      ((hFanalytic.mono hsub).differentiableOn).diffContOnCl
    have hC : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖F z‖ ≤ Real.exp (1 / 16) := by
      intro z hz
      have hzn : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hzdisk : ‖z‖ < 4 * Φ.stateRadius := by rw [hzn]; exact hRlt
      have hunit := fastInputUnit_disk_sum_le Φ hN hM x hx hzdisk
      have htri : ‖F z‖ ≤ ∑ μ ∈ s, ‖coeff μ * unit μ z‖ := norm_sum_le _ _
      have hpt : ∑ μ ∈ s, ‖coeff μ * unit μ z‖ =
          ∑ μ ∈ s, ‖unit μ z‖ * A ^ additiveFastDegree μ := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        have hsplit : ‖coeff μ * unit μ z‖ =
            ‖phase μ‖ * ‖(A : ℂ) ^ additiveFastDegree μ‖ * ‖unit μ z‖ := by
          simp only [coeff, norm_mul]
        rw [hsplit, (hphase μ).1, one_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hA.le, mul_comm]
      have hle : ∑ μ ∈ s, ‖unit μ z‖ * A ^ additiveFastDegree μ ≤
          ∑' μ, ‖unit μ z‖ * A ^ additiveFastDegree μ :=
        hunit.1.sum_le_tsum s fun μ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _)
      exact (htri.trans (le_of_eq hpt)).trans (hle.trans hunit.2)
    have hcauchy :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR hdc hC
    have hraw : ∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ ≤
        (j.factorial : ℝ) * Real.exp (1 / 16) / R ^ j := by
      rw [← hnorm]
      simpa using hcauchy
    have hsplit : ∑ μ ∈ s, term μ =
        (∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ) /
          (j.factorial : ℝ) := by
      calc
        ∑ μ ∈ s, term μ =
            ∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ /
              (j.factorial : ℝ) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          unfold term
          rw [norm_div, Complex.norm_natCast]
          ring
        _ = (∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ) /
              (j.factorial : ℝ) := by
          calc
            ∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ /
                (j.factorial : ℝ) =
                ∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ *
                  (j.factorial : ℝ)⁻¹ := by
              refine Finset.sum_congr rfl fun μ _ => ?_
              exact div_eq_mul_inv _ _
            _ = (∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ) *
                  (j.factorial : ℝ)⁻¹ := (Finset.sum_mul _ _ _).symm
            _ = (∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ) /
                  (j.factorial : ℝ) := (div_eq_mul_inv _ _).symm
    rw [hsplit]
    have hdiv : (∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ) /
          (j.factorial : ℝ) ≤
        ((j.factorial : ℝ) * Real.exp (1 / 16) / R ^ j) / (j.factorial : ℝ) :=
      div_le_div_of_nonneg_right hraw (Nat.cast_nonneg _)
    refine hdiv.trans ?_
    have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hfac, hR.ne']
    exact le_rfl
  refine ⟨summable_of_sum_le hterm0 hfin, Real.tsum_le_of_sum_le hterm0 hfin⟩

/-- An array power of a zero-constant series vanishes in degrees below that power. -/
private theorem fastArrayPow_low_degree {n : ℕ} (a : (Fin n → ℕ) → ℂ) (ha0 : a 0 = 0)
    (k : ℕ) (μ : Fin n → ℕ) (hμ : additiveFastDegree μ < k) : fastArrayPow a k μ = 0 := by
  classical
  induction k generalizing μ with
  | zero =>
    exact (Nat.not_lt_zero _ hμ).elim
  | succ k ih =>
    simp only [fastArrayPow]
    rw [fastCoefficientProduct_eq]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hp0 : (fun i => p.1 i) = 0
    · rw [hp0, ha0, zero_mul]
    · have hsplit : additiveFastDegree (fun i => p.1 i) +
          additiveFastDegree (fun i => p.2 i) = additiveFastDegree μ := by
        have hant := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        let e : (Fin n →₀ ℕ) ≃ (Fin n → ℕ) := Finsupp.equivFunOnFinite
        set d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
        have hdμ : e d = μ := Equiv.apply_symm_apply e μ
        have hsumi (α : Fin n →₀ ℕ) : additiveFastDegree (e α) = ∑ i, α i := by
          simp only [additiveFastDegree]
          congr 1
        have hcoe (α : Fin n →₀ ℕ) : (fun i => α i) = e α := by
          funext i
          rfl
        have hfun : p.1 + p.2 = d := by
          simpa [d] using hant
        rw [hcoe p.1, hcoe p.2, hsumi p.1, hsumi p.2, ← hdμ, hsumi d,
          ← Finset.sum_add_distrib]
        simp only [← Finsupp.add_apply]
        rw [hfun]
      have hpos : 1 ≤ additiveFastDegree (fun i => p.1 i) := by
        have hex : ∃ i, p.1 i ≠ 0 := by
          by_contra h
          push_neg at h
          apply hp0
          funext i
          exact h i
        obtain ⟨i, hi⟩ := hex
        have hle : p.1 i ≤ ∑ j, p.1 j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (p.1 j)) (Finset.mem_univ i)
        have hone : 1 ≤ p.1 i := Nat.one_le_iff_ne_zero.mpr hi
        dsimp [additiveFastDegree]
        exact hone.trans hle
      have hrest : additiveFastDegree (fun i => p.2 i) < k := by
        omega
      rw [ih _ hrest, mul_zero]

/-- Substituting the fast variables and the last variable splits a monomial into a fast monomial
times a power of the substituted polynomial. -/
private theorem fastSubstMonomial {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (m : Fin (n + 1) →₀ ℕ) :
    (m.prod fun i e =>
        (if h : i.val < n then MvPolynomial.X (⟨i.val, h⟩ : Fin n) else P) ^ e) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : Fin n =>
        m (Fin.castAdd 1 i)) (1 : ℂ) * P ^ m (Fin.last n) := by
  classical
  let g : Fin (n + 1) → MvPolynomial (Fin n) ℂ :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  have hprod : m.prod (fun i e => g i ^ e) = ∏ i, g i ^ m i := Finsupp.prod_pow m g
  rw [show m.prod (fun i e =>
      (if h : i.val < n then MvPolynomial.X (⟨i.val, h⟩ : Fin n) else P) ^ e) =
      m.prod (fun i e => g i ^ e) from rfl, hprod, Fin.prod_univ_castSucc]
  have hlast : g (Fin.last n) = P := by
    have hnot : ¬ (Fin.last n).val < n := by simp
    simp [g, hnot]
  rw [hlast]
  let κ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m (Fin.castAdd 1 i)
  have hpow : ∀ i : Fin n,
      g i.castSucc ^ m i.castSucc = (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ κ i := by
    intro i
    have hlt : i.castSucc.val < n := by simp
    have hcast : i.castSucc = Fin.castAdd 1 i := by
      apply Fin.ext
      simp
    simp only [g, hlt, dite_true, hcast]
    simp [κ, Finsupp.equivFunOnFinite]
  simp_rw [hpow]
  rw [MvPolynomial.monomial_eq]
  unfold κ
  simp [Finsupp.prod_pow, Finsupp.equivFunOnFinite]

/-- Sending the last variable of a finite fast polynomial to `P` multiplies each fast monomial by
the corresponding power of `P`. -/
private theorem fastEvalLast_coeff {n N : ℕ} (c : (Fin (n + 1) → ℕ) → ℂ)
    (P : MvPolynomial (Fin n) ℂ) (d : Fin n →₀ ℕ) :
    ((MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) =>
          if h : i.val < n then MvPolynomial.X (⟨i.val, h⟩ : Fin n) else P)
        (finiteFastPolynomial N c))).coeff d =
      ∑ ν ∈ (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
          (fun ν => (∑ i, (ν i).val) ≤ N),
        c (fun i => (ν i).val) *
          ((MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
                (fun i : Fin n => (ν (Fin.castAdd 1 i)).val)) (1 : ℂ)) *
              P ^ (ν (Fin.last n)).val).coeff d := by
  classical
  let g : Fin (n + 1) → MvPolynomial (Fin n) ℂ :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  let idx : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun ν => (∑ i, (ν i).val) ≤ N)
  let e (ν : Fin (n + 1) → Fin (N + 1)) : Fin (n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (ν i).val)
  have hpoly : finiteFastPolynomial N c =
      ∑ ν ∈ idx, MvPolynomial.monomial (e ν) (c (fun i => (ν i).val)) := by
    simp [finiteFastPolynomial, idx, e]
  rw [show (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin (n + 1) =>
        if h : i.val < n then MvPolynomial.X (⟨i.val, h⟩ : Fin n) else P)
      (finiteFastPolynomial N c)) =
      MvPolynomial.eval₂Hom MvPolynomial.C g (finiteFastPolynomial N c) from rfl]
  rw [hpoly, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun ν _hν => ?_
  rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.coeff_C_mul]
  unfold g
  rw [fastSubstMonomial]
  congr 1

/-- Up to the cutoff, a coefficient product against an array power is the coefficient of the
polynomial product. -/
private theorem fastCoefficientProduct_polyPow {n : ℕ} (a φ : (Fin n → ℕ) → ℂ)
    (N j : ℕ) (μ : Fin n → ℕ) (hμ : additiveFastDegree μ ≤ N) :
    mixedCoefficientProduct a (fastArrayPow φ j) μ =
      (finiteFastPolynomial N a * (finiteFastPolynomial N φ) ^ j).coeff
        (Finsupp.equivFunOnFinite.symm μ) := by
  classical
  set d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  rw [fastCoefficientProduct_eq, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hle1 : p.1 ≤ d := Finset.HasAntidiagonal.antidiagonal.fst_le hp
  have hle2 : p.2 ≤ d := Finset.HasAntidiagonal.antidiagonal.snd_le hp
  have hdeg1 : (∑ i, p.1 i) ≤ N := by
    have hsum : (∑ i, p.1 i) ≤ additiveFastDegree μ := by
      dsimp [additiveFastDegree]
      calc
        (∑ i, p.1 i) ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => hle1 i
        _ = ∑ i, μ i := by simp [d, Finsupp.equivFunOnFinite]
    exact hsum.trans hμ
  have hdeg2 : additiveFastDegree (fun i => p.2 i) ≤ N := by
    have hsum : (∑ i, p.2 i) ≤ additiveFastDegree μ := by
      dsimp [additiveFastDegree]
      calc
        (∑ i, p.2 i) ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => hle2 i
        _ = ∑ i, μ i := by simp [d, Finsupp.equivFunOnFinite]
    simpa [additiveFastDegree] using hsum.trans hμ
  have hp2 : Finsupp.equivFunOnFinite.symm (fun i => p.2 i) = p.2 := by
    have hfun : (fun i => p.2 i) = Finsupp.equivFunOnFinite p.2 := by
      funext i
      rfl
    rw [hfun]
    exact Equiv.symm_apply_apply _ _
  rw [fastFinitePolynomial_coeff, if_pos hdeg1]
  conv_rhs => rw [← hp2]
  rw [fastPolyPow_eq_arrayPow φ N j (fun i => p.2 i) hdeg2]

/-- A zero constant term makes the fast cutoff irrelevant for coefficients up to that cutoff. -/
private theorem fastPowCoeff_cutoff {n : ℕ} (a φ : (Fin n → ℕ) → ℂ) (hφ0 : φ 0 = 0)
    (N j : ℕ) (hj : j ≤ N) (μ : Fin n → ℕ) (hμ : additiveFastDegree μ ≤ N) :
    (finiteFastPolynomial (N - j) a * (finiteFastPolynomial N φ) ^ j).coeff
        (Finsupp.equivFunOnFinite.symm μ) =
      (finiteFastPolynomial N a * (finiteFastPolynomial N φ) ^ j).coeff
        (Finsupp.equivFunOnFinite.symm μ) := by
  classical
  set d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hle1 : p.1 ≤ d := Finset.HasAntidiagonal.antidiagonal.fst_le hp
  have hle2 : p.2 ≤ d := Finset.HasAntidiagonal.antidiagonal.snd_le hp
  have hdegμ : (∑ i, d i) = additiveFastDegree μ := by
    simp [d, additiveFastDegree, Finsupp.equivFunOnFinite]
  have hAB : (∑ i, p.1 i) + (∑ i, p.2 i) = additiveFastDegree μ := by
    have hant := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [← Finset.sum_add_distrib]
    simp only [← Finsupp.add_apply]
    rw [hant, hdegμ]
  have hdeg1 : (∑ i, p.1 i) ≤ N := by
    have hle : (∑ i, p.1 i) ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => hle1 i
    rw [hdegμ] at hle
    exact hle.trans hμ
  by_cases hsmall : (∑ i, p.1 i) ≤ N - j
  · rw [fastFinitePolynomial_coeff, fastFinitePolynomial_coeff, if_pos hsmall,
      if_pos hdeg1]
  · have hlow : (∑ i, p.2 i) < j := by
      have hA : N - j + 1 ≤ ∑ i, p.1 i := by omega
      omega
    have hdegB : additiveFastDegree (fun i => p.2 i) < j := by
      simpa [additiveFastDegree] using hlow
    have hdegBle : additiveFastDegree (fun i => p.2 i) ≤ N := by
      have hle : (∑ i, p.2 i) ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => hle2 i
      rw [hdegμ] at hle
      simpa [additiveFastDegree] using hle.trans hμ
    have hp2 : Finsupp.equivFunOnFinite.symm (fun i => p.2 i) = p.2 := by
      have hfun : (fun i => p.2 i) = Finsupp.equivFunOnFinite p.2 := by
        funext i
        rfl
      rw [hfun]
      exact Equiv.symm_apply_apply _ _
    have hpow : ((finiteFastPolynomial N φ) ^ j).coeff p.2 = 0 := by
      rw [← hp2, fastPolyPow_eq_arrayPow φ N j (fun i => p.2 i) hdegBle,
        fastArrayPow_low_degree φ hφ0 j (fun i => p.2 i) hdegB]
    rw [fastFinitePolynomial_coeff, fastFinitePolynomial_coeff, if_neg hsmall, if_pos hdeg1,
      hpow, zero_mul, mul_zero]

set_option maxHeartbeats 8000000 in
/-- Substituting the last variable splits the coefficient by the power of that variable. -/
private theorem fastEvalLast_by_power {n N : ℕ} (c : (Fin (n + 1) → ℕ) → ℂ)
    (P : MvPolynomial (Fin n) ℂ) (d : Fin n →₀ ℕ) :
    ((MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) =>
          if h : i.val < n then MvPolynomial.X (⟨i.val, h⟩ : Fin n) else P)
        (finiteFastPolynomial N c))).coeff d =
      ∑ j ∈ Finset.range (N + 1),
        (finiteFastPolynomial (N - j)
            (fun α : Fin n → ℕ =>
              c (fun i : Fin (n + 1) =>
                if h : i.val < n then α ⟨i.val, h⟩ else j)) *
          P ^ j).coeff d := by
  classical
  rw [fastEvalLast_coeff]
  let idx : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun ν => (∑ i, (ν i).val) ≤ N)
  let lastDeg (ν : Fin (n + 1) → Fin (N + 1)) : ℕ := (ν (Fin.last n)).val
  let κ (ν : Fin (n + 1) → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (ν (Fin.castAdd 1 i)).val)
  let term (ν : Fin (n + 1) → Fin (N + 1)) : ℂ :=
    c (fun i => (ν i).val) *
      ((MvPolynomial.monomial (κ ν) (1 : ℂ)) * P ^ (ν (Fin.last n)).val).coeff d
  have hmaps : ∀ ν ∈ idx, lastDeg ν ∈ Finset.range (N + 1) := by
    intro ν _hν
    exact Finset.mem_range.mpr (ν (Fin.last n)).isLt
  change ∑ ν ∈ idx, term ν = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := lastDeg) hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  let cslice : (Fin n → ℕ) → ℂ :=
    fun α => c (fun i : Fin (n + 1) => if h : i.val < n then α ⟨i.val, h⟩ else j)
  let slice := idx.filter (fun ν => lastDeg ν = j)
  let kept := slice.filter (fun ν => κ ν ≤ d)
  let adiag := Finset.HasAntidiagonal.antidiagonal d
  let good := adiag.filter (fun p => (∑ i, p.1 i) ≤ N - j)
  let νOf (p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) : Fin (n + 1) → Fin (N + 1) :=
    fun i => if h : i.val < n then
      ⟨min (p.1 ⟨i.val, h⟩) N, Nat.lt_succ_of_le (min_le_right _ _)⟩
    else
      ⟨j, Nat.lt_succ_of_le hjN⟩
  change ∑ ν ∈ slice, term ν =
    (finiteFastPolynomial (N - j) cslice * P ^ j).coeff d
  have hpoly :
      (finiteFastPolynomial (N - j) cslice * P ^ j).coeff d =
        ∑ p ∈ good, cslice (fun i => p.1 i) * (P ^ j).coeff p.2 := by
    rw [MvPolynomial.coeff_mul]
    have hcut :
        ∑ p ∈ good,
            (finiteFastPolynomial (N - j) cslice).coeff p.1 * (P ^ j).coeff p.2 =
          ∑ p ∈ adiag,
            (finiteFastPolynomial (N - j) cslice).coeff p.1 * (P ^ j).coeff p.2 :=
      Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => by
        have hbig : ¬ (∑ i, p.1 i) ≤ N - j := by
          intro hle
          exact hnot (Finset.mem_filter.mpr ⟨hp, hle⟩)
        rw [fastFinitePolynomial_coeff, if_neg hbig, zero_mul]
    rw [← hcut]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [fastFinitePolynomial_coeff, if_pos (Finset.mem_filter.mp hp).2]
  rw [hpoly]
  have hdrop : ∑ ν ∈ slice, term ν = ∑ ν ∈ kept, term ν := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro ν hν hnot
    have hlast : (ν (Fin.last n)).val = j := by
      simpa [lastDeg] using (Finset.mem_filter.mp hν).2
    have hnle : ¬ κ ν ≤ d := by
      intro hle
      exact hnot (Finset.mem_filter.mpr ⟨hν, hle⟩)
    unfold term
    rw [hlast, MvPolynomial.coeff_monomial_mul', if_neg hnle, mul_zero]
  rw [hdrop]
  have hκOf (p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ))
      (hgood : (∑ i, p.1 i) ≤ N - j) : κ (νOf p) = p.1 := by
    ext i
    have hlt : (Fin.castAdd 1 i).val < n := by simp
    have hcoe : (κ (νOf p)) i = (νOf p (Fin.castAdd 1 i)).val := by
      simp only [κ, Finsupp.coe_equivFunOnFinite_symm]
    rw [hcoe]
    unfold νOf
    rw [dif_pos hlt]
    have hle : p.1 i ≤ N := by
      calc
        p.1 i ≤ ∑ k, p.1 k :=
          Finset.single_le_sum (fun k _ => Nat.zero_le (p.1 k)) (Finset.mem_univ i)
        _ ≤ N - j := hgood
        _ ≤ N := Nat.sub_le _ _
    exact min_eq_left hle
  have hsplit (ν : Fin (n + 1) → Fin (N + 1)) :
      (∑ i : Fin n, (ν (Fin.castAdd 1 i)).val) + (ν (Fin.last n)).val =
        ∑ i, (ν i).val := by
    have hcast : ∀ i : Fin n, Fin.castAdd 1 i = i.castSucc := by
      intro i
      apply Fin.ext
      simp
    have hvals : ∀ i : Fin n, (ν (Fin.castAdd 1 i)).val = (ν i.castSucc).val := by
      intro i
      rw [hcast i]
    simp_rw [hvals]
    exact (Fin.sum_univ_castSucc (fun i => (ν i).val)).symm
  refine Finset.sum_nbij'
    (fun ν => (κ ν, d - κ ν))
    νOf
    ?_ ?_ ?_ ?_ ?_
  · intro ν hν
    have hleκ : κ ν ≤ d := (Finset.mem_filter.mp hν).2
    have hslice := (Finset.mem_filter.mp hν).1
    have hidxν := (Finset.mem_filter.mp hslice).1
    have hlast : (ν (Fin.last n)).val = j := by
      simpa [lastDeg] using (Finset.mem_filter.mp hslice).2
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext i
      rw [Finsupp.add_apply, Finsupp.tsub_apply]
      exact add_tsub_cancel_of_le (hleκ i)
    · have hsumκ : (∑ i, (κ ν) i) = ∑ i : Fin n, (ν (Fin.castAdd 1 i)).val := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [κ, Finsupp.coe_equivFunOnFinite_symm]
      have hfast : (∑ i, (κ ν) i) + j ≤ N := by
        calc
          (∑ i, (κ ν) i) + j =
              (∑ i : Fin n, (ν (Fin.castAdd 1 i)).val) + (ν (Fin.last n)).val := by
            rw [hsumκ, hlast]
          _ = ∑ i, (ν i).val := hsplit ν
          _ ≤ N := (Finset.mem_filter.mp hidxν).2
      exact (le_tsub_iff_right hjN).2 hfast
  · intro p hp
    have hgood : (∑ i, p.1 i) ≤ N - j := (Finset.mem_filter.mp hp).2
    have hκeq : κ (νOf p) = p.1 := hκOf p hgood
    have hleP : p.1 ≤ d :=
      Finset.HasAntidiagonal.antidiagonal.fst_le (Finset.mem_filter.mp hp).1
    have hlastv : (νOf p (Fin.last n)).val = j := by
      have hnot : ¬ (Fin.last n).val < n := by simp
      unfold νOf
      rw [dif_neg hnot]
    have hsumν : (∑ i, (νOf p i).val) = (∑ i, p.1 i) + j := by
      calc
        (∑ i, (νOf p i).val) =
            (∑ i : Fin n, (νOf p (Fin.castAdd 1 i)).val) + (νOf p (Fin.last n)).val :=
          (hsplit (νOf p)).symm
        _ = (∑ i, p.1 i) + j := by
          rw [hlastv]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          have hκi : (κ (νOf p)) i = (νOf p (Fin.castAdd 1 i)).val := by
            simp only [κ, Finsupp.coe_equivFunOnFinite_symm]
          rw [← hκi, hκeq]
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hle : (∑ i, p.1 i) + j ≤ (N - j) + j := add_le_add_left hgood j
        simpa [hsumν, Nat.sub_add_cancel hjN] using hle
      · simpa [lastDeg] using hlastv
    · rw [hκeq]
      exact hleP
  · intro ν hν
    have hslice := (Finset.mem_filter.mp hν).1
    have hlast : (ν (Fin.last n)).val = j := by
      simpa [lastDeg] using (Finset.mem_filter.mp hslice).2
    funext i
    apply Fin.ext
    by_cases hlt : i.val < n
    · unfold νOf
      rw [dif_pos hlt]
      have hκv : (κ ν) ⟨i.val, hlt⟩ = (ν i).val := by
        simp only [κ, Finsupp.coe_equivFunOnFinite_symm]
        have hEq : Fin.castAdd 1 ⟨i.val, hlt⟩ = i := by
          apply Fin.ext
          simp
        rw [hEq]
      rw [hκv]
      exact min_eq_left (Nat.lt_succ_iff.mp (ν i).isLt)
    · have hbound : i.val < n + 1 := i.isLt
      have hvali : i.val = n := by omega
      have hi : i = Fin.last n := by
        apply Fin.ext
        simp [Fin.val_last, hvali]
      rw [hi]
      unfold νOf
      have hnot : ¬ (Fin.last n).val < n := by simp
      rw [dif_neg hnot]
      simpa using hlast.symm
  · intro p hp
    have hgood : (∑ i, p.1 i) ≤ N - j := (Finset.mem_filter.mp hp).2
    have hκeq : κ (νOf p) = p.1 := hκOf p hgood
    have hadd : p.1 + p.2 = d :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
    have hsub : d - p.1 = p.2 := by
      ext i
      rw [Finsupp.tsub_apply]
      have hi : p.1 i + p.2 i = d i := by
        rw [← Finsupp.add_apply, hadd]
      omega
    rw [hκeq, hsub]
  · intro ν hν
    have hslice := (Finset.mem_filter.mp hν).1
    have hlast : (ν (Fin.last n)).val = j := by
      simpa [lastDeg] using (Finset.mem_filter.mp hslice).2
    have hleκ : κ ν ≤ d := (Finset.mem_filter.mp hν).2
    have hcfun : (fun i => (ν i).val) =
        fun i => if h : i.val < n then (κ ν) ⟨i.val, h⟩ else j := by
      funext i
      by_cases hlt : i.val < n
      · rw [dif_pos hlt]
        simp only [κ, Finsupp.coe_equivFunOnFinite_symm]
        have hEq : Fin.castAdd 1 ⟨i.val, hlt⟩ = i := by
          apply Fin.ext
          simp
        rw [hEq]
      · rw [dif_neg hlt]
        have hbound : i.val < n + 1 := i.isLt
        have hvali : i.val = n := by omega
        have hi : i = Fin.last n := by
          apply Fin.ext
          simp [Fin.val_last, hvali]
        rw [hi, hlast]
    unfold term cslice
    rw [hcfun, hlast, MvPolynomial.coeff_monomial_mul', if_pos hleκ, one_mul]

/-- A zero constant term makes state composition the sum of its Taylor slices. -/
private theorem fastStateComposition_eq_sum (F : MixedFastIndex S → ℂ → ℂ)
    (φ : MixedFastIndex S → ℂ) (hφ0 : φ 0 = 0) (μ : MixedFastIndex S) :
    mixedStateComposition S F φ μ =
      ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
        mixedCoefficientProduct
          (fun κ => iteratedDeriv j (F κ) 0 / (j.factorial : ℂ))
          (fastArrayPow φ j) μ := by
  classical
  let nFast := S.left.count + S.right.count
  let Ndeg := additiveFastDegree μ
  let c : (Fin (nFast + 1) → ℕ) → ℂ :=
    fun ν => iteratedDeriv (ν (Fin.last nFast)) (F (fun i => ν (Fin.castAdd 1 i))) 0 /
      ((ν (Fin.last nFast)).factorial : ℂ)
  have htaylor : mixedStateTaylorPolynomial S F Ndeg = finiteFastPolynomial Ndeg c := by
    unfold mixedStateTaylorPolynomial
    congr 1
  unfold mixedStateComposition
  dsimp only
  rw [htaylor]
  rw [fastEvalLast_by_power c (finiteFastPolynomial Ndeg φ)
    (Finsupp.equivFunOnFinite.symm μ)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjN : j ≤ Ndeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hslice :
      (fun α : Fin nFast → ℕ =>
        c (fun i : Fin (nFast + 1) =>
          if h : i.val < nFast then α ⟨i.val, h⟩ else j)) =
        fun κ => iteratedDeriv j (F κ) 0 / (j.factorial : ℂ) := by
    funext α
    have hfast : (fun i : Fin nFast =>
        (fun t : Fin (nFast + 1) =>
          if h : t.val < nFast then α ⟨t.val, h⟩ else j) (Fin.castAdd 1 i)) = α := by
      funext i
      have hlt : (Fin.castAdd 1 i).val < nFast := by simp
      change (if h : (Fin.castAdd 1 i).val < nFast then
        α ⟨(Fin.castAdd 1 i).val, h⟩ else j) = α i
      rw [dif_pos hlt]
      have hEq : (⟨(Fin.castAdd 1 i).val, hlt⟩ : Fin nFast) = i := by
        apply Fin.ext
        simp
      rw [hEq]
    have hord :
        (fun t : Fin (nFast + 1) =>
          if h : t.val < nFast then α ⟨t.val, h⟩ else j) (Fin.last nFast) = j := by
      have hnot : ¬ (Fin.last nFast).val < nFast := by simp
      change (if h : (Fin.last nFast).val < nFast then
        α ⟨(Fin.last nFast).val, h⟩ else j) = j
      rw [dif_neg hnot]
    unfold c
    rw [hfast, hord]
  rw [hslice]
  rw [fastPowCoeff_cutoff (fun κ => iteratedDeriv j (F κ) 0 / (j.factorial : ℂ))
    φ hφ0 Ndeg j hjN μ le_rfl]
  rw [← fastCoefficientProduct_polyPow
    (fun κ => iteratedDeriv j (F κ) 0 / (j.factorial : ℂ)) φ Ndeg j μ le_rfl]

set_option maxHeartbeats 8000000 in
/-- The input unit composed with the graph has weighted sum at most `exp (1 / 16) * (4 / 3)`. -/
private theorem fastComposedUnit_sum_le (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) :
    Summable (fun μ : MixedFastIndex S =>
        ‖mixedStateComposition S
            (fun κ z => mixedInputUnit (Φ.chart N M hN hM).inputLog x z κ)
            (fun κ => (Φ.chart N M hN hM).graph κ x) μ‖ *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) ∧
      (∑' μ, ‖mixedStateComposition S
            (fun κ z => mixedInputUnit (Φ.chart N M hN hM).inputLog x z κ)
            (fun κ => (Φ.chart N M hN hM).graph κ x) μ‖ *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) ≤
        Real.exp (1 / 16) * (4 / 3) := by
  classical
  let χ := Φ.chart N M hN hM
  let A : ℝ := 4 * Φ.amplitude
  have hA : 0 < A := mul_pos (by norm_num) Φ.amplitude_positive
  let R : ℝ := Φ.stateRadius / 4
  have hR : 0 < R := div_pos Φ.state_positive (by norm_num)
  have hRlt : R < 4 * Φ.stateRadius := by
    simp only [R]
    have hpos : 0 < Φ.stateRadius := Φ.state_positive
    linarith
  let F : MixedFastIndex S → ℂ → ℂ := fun κ z => mixedInputUnit χ.inputLog x z κ
  let φ : MixedFastIndex S → ℂ := fun κ => χ.graph κ x
  have hφ0 : φ 0 = 0 := χ.graph_zero x
  have hgraph := fastGraph_sum_le Φ hN hM x hx
  let σ : ℝ := ∑' μ, ‖φ μ‖ * A ^ additiveFastDegree μ
  have hσlt : σ < Φ.stateRadius / 16 := by
    simpa [σ, φ, A, χ] using hgraph.2
  have hσsum : Summable (fun μ : MixedFastIndex S => ‖φ μ‖ * A ^ additiveFastDegree μ) := by
    simpa [φ, A, χ] using hgraph.1
  have hσ0 : 0 ≤ σ := tsum_nonneg fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _)
  have hr4 : σ / R < 1 / 4 := by
    rw [div_lt_iff₀ hR]
    have hR4 : (1 / 4) * R = Φ.stateRadius / 16 := by
      have hcomm : (1 / 4) * R = R * (1 / 4) := mul_comm _ _
      rw [hcomm]
      simp only [R]
      field_simp [Φ.state_positive.ne']
      ring
    rw [hR4]
    exact hσlt
  have hr0 : 0 ≤ σ / R := div_nonneg hσ0 hR.le
  have hr1 : σ / R < 1 := hr4.trans (by norm_num)
  have hposGap : 0 < 1 - σ / R := by linarith
  have hthree : (3 : ℝ) / 4 < 1 - σ / R := by linarith
  have hinv : (1 - σ / R)⁻¹ < 4 / 3 := by
    have h34 : (0 : ℝ) < 3 / 4 := by norm_num
    have hlt : (1 - σ / R)⁻¹ < ((3 : ℝ) / 4)⁻¹ :=
      inv_strictAntiOn (Set.mem_Ioi.mpr h34) (Set.mem_Ioi.mpr hposGap) hthree
    have h43 : ((3 : ℝ) / 4)⁻¹ = 4 / 3 := by norm_num
    rw [h43] at hlt
    exact hlt
  have hexp : Real.exp (1 / 16) * (4 / 3) < 2 := by
    have hexp' :=
      Real.exp_lt_two_add_div_two_sub (x := (1 : ℝ) / 16) (by norm_num) (by norm_num)
    have hnum : (2 + (1 : ℝ) / 16) / (2 - 1 / 16) * (4 / 3) < 2 := by norm_num
    exact (mul_lt_mul_of_pos_right hexp' (by norm_num : (0 : ℝ) < 4 / 3)).trans hnum
  have hB : Real.exp (1 / 16) * (1 - σ / R)⁻¹ < 2 :=
    (mul_lt_mul_of_pos_left hinv (Real.exp_pos _)).trans hexp
  let taylor (j : ℕ) : MixedFastIndex S → ℂ :=
    fun κ => iteratedDeriv j (F κ) 0 / (j.factorial : ℂ)
  let comp (μ : MixedFastIndex S) : ℂ := mixedStateComposition S F φ μ
  let term (μ : MixedFastIndex S) : ℝ := ‖comp μ‖ * A ^ additiveFastDegree μ
  have hterm0 : ∀ μ, 0 ≤ term μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _)
  have hpiece (j : ℕ) :
      Summable (fun μ : MixedFastIndex S =>
          ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ *
            A ^ additiveFastDegree μ) ∧
        (∑' μ, ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ *
            A ^ additiveFastDegree μ) ≤
          Real.exp (1 / 16) * (σ / R) ^ j := by
    have htaylor := fastInputUnit_taylor_sum_le Φ hN hM x hx hR hRlt j
    have hpow := fastArrayPow_weighted_le φ hA.le j hσsum
    have hprod := fastCoefficientProduct_sum_le (taylor j) (fastArrayPow φ j) hA.le
      (by simpa [taylor, F, χ] using htaylor.1) hpow.1
    have hleft : (∑' μ, ‖taylor j μ‖ * A ^ additiveFastDegree μ) ≤
        Real.exp (1 / 16) / R ^ j := by
      simpa [taylor, F, χ, A] using htaylor.2
    have hright : (∑' μ, ‖fastArrayPow φ j μ‖ * A ^ additiveFastDegree μ) ≤ σ ^ j := by
      simpa [σ] using hpow.2
    have hmul := mul_le_mul hleft hright
      (tsum_nonneg fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _))
      (div_nonneg (Real.exp_nonneg _) (pow_nonneg hR.le _))
    have hre : Real.exp (1 / 16) / R ^ j * σ ^ j =
        Real.exp (1 / 16) * (σ / R) ^ j := by
      calc
        Real.exp (1 / 16) / R ^ j * σ ^ j
            = Real.exp (1 / 16) * (R ^ j)⁻¹ * σ ^ j := by
              rw [div_eq_mul_inv]
          _ = Real.exp (1 / 16) * ((R ^ j)⁻¹ * σ ^ j) := by
              rw [mul_assoc]
          _ = Real.exp (1 / 16) * (σ ^ j * (R ^ j)⁻¹) := by
              rw [mul_comm ((R ^ j)⁻¹) (σ ^ j)]
          _ = Real.exp (1 / 16) * (σ ^ j / R ^ j) := by
              rw [← div_eq_mul_inv]
          _ = Real.exp (1 / 16) * (σ / R) ^ j := by
              rw [← div_pow]
    exact ⟨hprod.1, hprod.2.trans (hmul.trans_eq hre)⟩
  have hgeom (K : ℕ) : ∑ j ∈ Finset.range K, (σ / R) ^ j ≤ (1 - σ / R)⁻¹ := by
    have hs := summable_geometric_of_lt_one hr0 hr1
    have hle := hs.sum_le_tsum (Finset.range K) fun j _ => pow_nonneg hr0 j
    rwa [tsum_geometric_of_lt_one hr0 hr1] at hle
  have hfin : ∀ s : Finset (MixedFastIndex S), ∑ μ ∈ s, term μ ≤
      Real.exp (1 / 16) * (1 - σ / R)⁻¹ := by
    intro s
    let K := s.sup (fun μ => additiveFastDegree μ) + 1
    let piece (j : ℕ) (μ : MixedFastIndex S) : ℝ :=
      ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ * A ^ additiveFastDegree μ
    have hwide : ∀ μ ∈ s, Finset.range (additiveFastDegree μ + 1) ⊆ Finset.range K := by
      intro μ hμ
      exact Finset.range_mono (Nat.succ_le_succ (Finset.le_sup hμ))
    calc
      ∑ μ ∈ s, term μ ≤ ∑ μ ∈ s, ∑ j ∈ Finset.range K, piece j μ := by
        refine Finset.sum_le_sum fun μ hμ => ?_
        have hsumμ : comp μ =
            ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
              mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ := by
          simpa [comp, taylor, F, φ] using fastStateComposition_eq_sum F φ hφ0 μ
        unfold term
        rw [hsumμ]
        calc
          ‖∑ j ∈ Finset.range (additiveFastDegree μ + 1),
              mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ *
              A ^ additiveFastDegree μ ≤
            (∑ j ∈ Finset.range (additiveFastDegree μ + 1),
              ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖) *
              A ^ additiveFastDegree μ :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hA.le _)
          _ = ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
              ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ *
                A ^ additiveFastDegree μ :=
            Finset.sum_mul _ _ _
          _ = ∑ j ∈ Finset.range (additiveFastDegree μ + 1), piece j μ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold piece
            rfl
          _ ≤ ∑ j ∈ Finset.range K, piece j μ :=
            Finset.sum_le_sum_of_subset_of_nonneg (hwide μ hμ)
              fun j _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _)
      _ = ∑ j ∈ Finset.range K, ∑ μ ∈ s, piece j μ := Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range K, ∑' μ, piece j μ := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (hpiece j).1.sum_le_tsum s fun μ _ =>
          mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _)
      _ ≤ ∑ j ∈ Finset.range K, Real.exp (1 / 16) * (σ / R) ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        simpa [piece] using (hpiece j).2
      _ = Real.exp (1 / 16) * ∑ j ∈ Finset.range K, (σ / R) ^ j :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (1 / 16) * (1 - σ / R)⁻¹ :=
        mul_le_mul_of_nonneg_left (hgeom K) (Real.exp_nonneg _)
  refine ⟨summable_of_sum_le hterm0 hfin, ?_⟩
  exact (Real.tsum_le_of_sum_le hterm0 hfin).trans
    (le_of_lt (mul_lt_mul_of_pos_left hinv (Real.exp_pos _)))

/-- A positive rational factor forces a natural coordinate below a fixed multiple of the cutoff. -/
private theorem fastNat_le_of_rat_mul_lt {q : ℚ} (hq : 0 < q) {N n : ℕ}
    (h : q * (n : ℚ) < (N : ℚ)) : n ≤ N * q.den := by
  have hnum : 1 ≤ (q.num : ℚ) := by
    have : 0 < q.num := Rat.num_pos.mpr hq
    exact_mod_cast this
  have h2 : (n : ℚ) ≤ (q * (n : ℚ)) * (q.den : ℚ) := by
    calc
      (n : ℚ) = 1 * (n : ℚ) := by ring
      _ ≤ (q.num : ℚ) * (n : ℚ) := by nlinarith
      _ = (q * (q.den : ℚ)) * (n : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (q * (n : ℚ)) * (q.den : ℚ) := by ring
  have h3 : (q * (n : ℚ)) * (q.den : ℚ) ≤ (N : ℚ) * (q.den : ℚ) := by
    nlinarith
  have h4 : (n : ℚ) ≤ ((N * q.den : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast h4

/-- The box of fast indices whose coordinates stay below a coordinatewise bound is finite. -/
private theorem fastIndexBox_finite {k : ℕ} (bound : Fin k → ℕ) :
    {μ : Fin k → ℕ | ∀ i, μ i ≤ bound i}.Finite := by
  have : Finite {μ : Fin k → ℕ | ∀ i, μ i ≤ bound i} :=
    Finite.of_injective
      (fun ⟨μ, hμ⟩ i => (⟨μ i, Nat.lt_succ_of_le (hμ i)⟩ : Fin (bound i + 1)))
      (fun ⟨μ₁, _⟩ ⟨μ₂, _⟩ h => Subtype.ext (funext fun i => Fin.ext_iff.mp (congr_fun h i)))
  exact Set.toFinite _

/-- Both layer charges below a cutoff bound every fast coordinate, so that window is finite. -/
private theorem fastJointWindow_finite (hS : S.damped = true) (N : ℕ) :
    {μ : MixedFastIndex S | mixedChartLeftCharge S μ < N ∧
      mixedChartRightCharge S μ < N}.Finite := by
  obtain ⟨hLeft, hRight⟩ := S.damped_rates hS
  let bound : Fin (S.left.count + S.right.count) → ℕ :=
    Fin.addCases (fun j => N * (S.left.intercept j).den) (fun j => N * (S.right.intercept j).den)
  have hsub : {μ : MixedFastIndex S | mixedChartLeftCharge S μ < N ∧
      mixedChartRightCharge S μ < N} ⊆ {μ : MixedFastIndex S | ∀ i, μ i ≤ bound i} := by
    intro μ hμ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [bound, Fin.addCases_left]
      have hterm : S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ) ≤
          mixedChartLeftCharge S μ := by
        change S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ) ≤
          ∑ k, S.left.intercept k * (μ (Fin.castAdd S.right.count k) : ℚ)
        exact Finset.single_le_sum
          (fun k _ => mul_nonneg (le_of_lt (hLeft k).2.1) (Nat.cast_nonneg _))
          (Finset.mem_univ j)
      exact fastNat_le_of_rat_mul_lt (hLeft j).2.1 (lt_of_le_of_lt hterm hμ.1)
    · simp only [bound, Fin.addCases_right]
      have hterm : S.right.intercept j * (μ (Fin.natAdd S.left.count j) : ℚ) ≤
          mixedChartRightCharge S μ := by
        change S.right.intercept j * (μ (Fin.natAdd S.left.count j) : ℚ) ≤
          ∑ k, S.right.intercept k * (μ (Fin.natAdd S.left.count k) : ℚ)
        exact Finset.single_le_sum
          (fun k _ => mul_nonneg (le_of_lt (hRight k).2.1) (Nat.cast_nonneg _))
          (Finset.mem_univ j)
      exact fastNat_le_of_rat_mul_lt (hRight j).2.1 (lt_of_le_of_lt hterm hμ.2)
  exact (fastIndexBox_finite bound).subset hsub

set_option maxHeartbeats 8000000 in
open Classical in
/-- On the joint charge window the linear fiber is controlled by the composed input unit. -/
private theorem fastFiberOne_window_sum_le (hS : S.damped = true)
    (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) :
    Summable (fun μ : MixedFastIndex S =>
        (if mixedChartLeftCharge S μ < N ∧ mixedChartRightCharge S μ < N then
          ‖(Φ.chart N M hN hM).fiber 1 μ x‖ else 0) *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) ∧
      (∑' μ, (if mixedChartLeftCharge S μ < N ∧ mixedChartRightCharge S μ < N then
          ‖(Φ.chart N M hN hM).fiber 1 μ x‖ else 0) *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) ≤
        (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
  classical
  let χ := Φ.chart N M hN hM
  let A : ℝ := 4 * Φ.amplitude
  have hA : 0 ≤ A := mul_nonneg (by norm_num) Φ.amplitude_positive.le
  let b : MixedFastIndex S → ℂ := fun μ =>
    mixedStateComposition S (fun κ z => mixedInputUnit χ.inputLog x z κ)
      (fun κ => χ.graph κ x) μ
  let f : MixedFastIndex S → ℂ := fun μ => χ.fiber 1 μ x
  let inJ : MixedFastIndex S → Prop := fun μ =>
    mixedChartLeftCharge S μ < N ∧ mixedChartRightCharge S μ < N
  let bJ : MixedFastIndex S → ℂ := fun μ => if inJ μ then b μ else 0
  let fJ : MixedFastIndex S → ℂ := fun μ => if inJ μ then f μ else 0
  let c : MixedFastIndex S → ℂ := fun μ => if μ = 0 then 0 else b μ
  let cJ : MixedFastIndex S → ℂ := fun μ => if μ = 0 then 0 else bJ μ
  have hcomp := fastComposedUnit_sum_le Φ hN hM x hx
  have hsumb : Summable (fun μ => ‖b μ‖ * A ^ additiveFastDegree μ) := by
    simpa [b, A, χ] using hcomp.1
  have hSB : (∑' μ, ‖b μ‖ * A ^ additiveFastDegree μ) ≤
      Real.exp (1 / 16) * (4 / 3) := by
    simpa [b, A, χ] using hcomp.2
  have hb0 : b 0 = 1 := by
    simpa [b, χ] using fastComposedUnit_zero Φ hN hM x
  have hC : Real.exp (1 / 16) * (4 / 3) < 2 := by
    have hexp' :=
      Real.exp_lt_two_add_div_two_sub (x := (1 : ℝ) / 16) (by norm_num) (by norm_num)
    have hnum : (2 + (1 : ℝ) / 16) / (2 - 1 / 16) * (4 / 3) < 2 := by norm_num
    exact (mul_lt_mul_of_pos_right hexp' (by norm_num : (0 : ℝ) < 4 / 3)).trans hnum
  have hmono {ν μ : MixedFastIndex S} (hνμ : ν ≤ μ) :
      mixedChartLeftCharge S ν ≤ mixedChartLeftCharge S μ ∧
        mixedChartRightCharge S ν ≤ mixedChartRightCharge S μ := by
    obtain ⟨hLeft, hRight⟩ := S.damped_rates hS
    constructor
    · change (∑ j, S.left.intercept j * (ν (Fin.castAdd S.right.count j) : ℚ)) ≤
        ∑ j, S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ)
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (hνμ (Fin.castAdd S.right.count j)))
        (le_of_lt (hLeft j).2.1)
    · change (∑ j, S.right.intercept j * (ν (Fin.natAdd S.left.count j) : ℚ)) ≤
        ∑ j, S.right.intercept j * (μ (Fin.natAdd S.left.count j) : ℚ)
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (hνμ (Fin.natAdd S.left.count j)))
        (le_of_lt (hRight j).2.1)
  have hdown {ν μ : MixedFastIndex S} (hνμ : ν ≤ μ) (hμ : inJ μ) : inJ ν :=
    ⟨lt_of_le_of_lt (hmono hνμ).1 hμ.1, lt_of_le_of_lt (hmono hνμ).2 hμ.2⟩
  have hzero : inJ 0 := by
    have hL : mixedChartLeftCharge S (0 : MixedFastIndex S) = 0 := by
      simp [mixedChartLeftCharge, mixedLeftCost]
    have hR : mixedChartRightCharge S (0 : MixedFastIndex S) = 0 := by
      simp [mixedChartRightCharge, mixedRightCost]
    have hpos : (0 : ℚ) < N := by exact_mod_cast (Nat.succ_le_iff.mp hN)
    exact ⟨by rw [hL]; exact hpos, by rw [hR]; exact hpos⟩
  have hpair {μ : MixedFastIndex S} (hμ : inJ μ)
      {p : (Fin (S.left.count + S.right.count) →₀ ℕ) ×
           (Fin (S.left.count + S.right.count) →₀ ℕ)}
      (hp : p ∈ Finset.HasAntidiagonal.antidiagonal
        (Finsupp.equivFunOnFinite.symm μ)) :
      inJ (fun i => p.1 i) ∧ inJ (fun i => p.2 i) := by
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hcoe : ∀ i, (Finsupp.equivFunOnFinite.symm μ) i = μ i :=
      congrFun (Finsupp.coe_equivFunOnFinite_symm μ)
    have hle1 : (fun i => p.1 i) ≤ μ := by
      intro i
      have hi : p.1 i + p.2 i = (Finsupp.equivFunOnFinite.symm μ) i :=
        congrArg (fun t => t i) hsum
      have hle : p.1 i ≤ p.1 i + p.2 i := Nat.le_add_right _ _
      rw [hi, hcoe i] at hle
      exact hle
    have hle2 : (fun i => p.2 i) ≤ μ := by
      intro i
      have hi : p.1 i + p.2 i = (Finsupp.equivFunOnFinite.symm μ) i :=
        congrArg (fun t => t i) hsum
      have hle : p.2 i ≤ p.1 i + p.2 i := Nat.le_add_left _ _
      rw [hi, hcoe i] at hle
      exact hle
    exact ⟨hdown hle1 hμ, hdown hle2 hμ⟩
  have hsplit (μ) : b μ = (if μ = 0 then (1 : ℂ) else 0) + c μ := by
    by_cases hμ : μ = 0
    · simp [c, hμ, hb0]
    · simp [c, hμ]
  have heq (μ) (hμ : inJ μ) :
      f μ + mixedCoefficientProduct c f μ = if μ = 0 then 1 else 0 := by
    have hlin := χ.linear_normalization μ x hx hμ.1 hμ.2
    have hbf : mixedCoefficientProduct b f μ = if μ = 0 then 1 else 0 := by
      simpa [b, f, χ] using hlin
    have hbc : (fun ν => (if ν = 0 then (1 : ℂ) else 0) + c ν) = b := by
      funext ν
      exact (hsplit ν).symm
    rw [← hbc, fastCoefficientProduct_add_left, fastCoefficientProduct_one_left] at hbf
    exact hbf
  have hcEq (μ) (hμ : inJ μ) :
      mixedCoefficientProduct cJ fJ μ = mixedCoefficientProduct c f μ := by
    rw [fastCoefficientProduct_eq, fastCoefficientProduct_eq]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2⟩ := hpair hμ hp
    have hc1 : cJ (fun i => p.1 i) = c (fun i => p.1 i) := by
      by_cases h0 : (fun i => p.1 i) = 0
      · rw [h0]
        simp [cJ, c]
      · unfold cJ c
        rw [ite_eq_right h0, ite_eq_right h0]
        simp [bJ, h1]
    have hf2 : fJ (fun i => p.2 i) = f (fun i => p.2 i) := by
      simp [fJ, h2]
    rw [hc1, hf2]
  have hnorm (μ) (hμ : inJ μ) : ‖f μ‖ ≤
      ‖(if μ = 0 then (1 : ℂ) else 0)‖ + ‖mixedCoefficientProduct cJ fJ μ‖ := by
    calc
      ‖f μ‖ = ‖(f μ + mixedCoefficientProduct c f μ) - mixedCoefficientProduct c f μ‖ := by
        congr 1
        ring
      _ ≤ ‖f μ + mixedCoefficientProduct c f μ‖ + ‖mixedCoefficientProduct c f μ‖ :=
        norm_sub_le _ _
      _ = ‖(if μ = 0 then (1 : ℂ) else 0)‖ + ‖mixedCoefficientProduct cJ fJ μ‖ := by
        rw [heq μ hμ, hcEq μ hμ]
  have hnormJ (μ) : ‖fJ μ‖ = if inJ μ then ‖f μ‖ else 0 := by
    by_cases hμ : inJ μ
    · simp [fJ, hμ]
    · simp [fJ, hμ]
  have hterm (μ) : ‖fJ μ‖ * A ^ additiveFastDegree μ ≤
      (if μ = 0 then (1 : ℝ) else 0) +
        ‖mixedCoefficientProduct cJ fJ μ‖ * A ^ additiveFastDegree μ := by
    by_cases hμ : inJ μ
    · have hif : ‖(if μ = 0 then (1 : ℂ) else 0)‖ * A ^ additiveFastDegree μ =
          if μ = 0 then (1 : ℝ) else 0 := by
        by_cases h0 : μ = 0
        · simp [h0, additiveFastDegree]
        · simp [h0]
      calc
        ‖fJ μ‖ * A ^ additiveFastDegree μ = ‖f μ‖ * A ^ additiveFastDegree μ := by
          simp [fJ, hμ]
        _ ≤ (‖(if μ = 0 then (1 : ℂ) else 0)‖ +
              ‖mixedCoefficientProduct cJ fJ μ‖) * A ^ additiveFastDegree μ :=
          mul_le_mul_of_nonneg_right (hnorm μ hμ) (pow_nonneg hA _)
        _ = ‖(if μ = 0 then (1 : ℂ) else 0)‖ * A ^ additiveFastDegree μ +
              ‖mixedCoefficientProduct cJ fJ μ‖ * A ^ additiveFastDegree μ := by ring
        _ = (if μ = 0 then (1 : ℝ) else 0) +
              ‖mixedCoefficientProduct cJ fJ μ‖ * A ^ additiveFastDegree μ := by rw [hif]
    · have hμ0 : μ ≠ 0 := by
        intro h0
        exact hμ (by simpa [h0] using hzero)
      rw [hnormJ, if_neg hμ, zero_mul, if_neg hμ0]
      exact add_nonneg le_rfl (mul_nonneg (norm_nonneg _) (pow_nonneg hA _))
  have hfinJ := fastJointWindow_finite hS N
  have hsumf : Summable (fun μ => ‖fJ μ‖ * A ^ additiveFastDegree μ) := by
    refine summable_of_ne_finset_zero (s := hfinJ.toFinset) ?_
    intro μ hμ
    have hnot : ¬ inJ μ := by
      intro hJ
      exact hμ ((hfinJ.mem_toFinset).mpr hJ)
    simp [fJ, hnot]
  have hbJle (μ) : ‖bJ μ‖ * A ^ additiveFastDegree μ ≤ ‖b μ‖ * A ^ additiveFastDegree μ := by
    by_cases hμ : inJ μ
    · simp [bJ, hμ]
    · simp [bJ, hμ]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
  have hsumbJ : Summable (fun μ => ‖bJ μ‖ * A ^ additiveFastDegree μ) :=
    hsumb.of_nonneg_of_le (fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA _)) hbJle
  have hSBJ : (∑' μ, ‖bJ μ‖ * A ^ additiveFastDegree μ) ≤
      Real.exp (1 / 16) * (4 / 3) :=
    (hsumbJ.tsum_le_tsum hbJle hsumb).trans hSB
  have hsumc := fastRemovedConst_sum_le bJ hA hsumbJ
  set SB : ℝ := ∑' μ, ‖bJ μ‖ * A ^ additiveFastDegree μ
  set SF : ℝ := ∑' μ, ‖fJ μ‖ * A ^ additiveFastDegree μ
  set SC : ℝ := ∑' μ, ‖cJ μ‖ * A ^ additiveFastDegree μ
  have hfupd : Summable (Function.update (fun μ => ‖bJ μ‖ * A ^ additiveFastDegree μ) 0 0) := by
    refine hsumbJ.of_nonneg_of_le ?_ ?_
    · intro μ
      by_cases hμ : μ = 0
      · rw [Function.update_apply, if_pos hμ]
      · rw [Function.update_apply, if_neg hμ]
        exact mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
    · intro μ
      by_cases hμ : μ = 0
      · rw [Function.update_apply, if_pos hμ]
        exact mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
      · rw [Function.update_apply, if_neg hμ]
  have hraw :=
    Summable.tsum_eq_add_tsum_ite'
      (f := fun μ : MixedFastIndex S => ‖bJ μ‖ * A ^ additiveFastDegree μ) 0 hfupd
  have hdeg0 : additiveFastDegree (0 : MixedFastIndex S) = 0 := by
    simp [additiveFastDegree]
  have hnorm0 : ‖bJ 0‖ = 1 := by
    simp [bJ, hzero, hb0]
  have hcst (μ) : ‖cJ μ‖ * A ^ additiveFastDegree μ =
      if μ = 0 then 0 else ‖bJ μ‖ * A ^ additiveFastDegree μ := by
    by_cases hμ : μ = 0
    · simp [cJ, hμ]
    · simp [cJ, hμ]
  have hSC : SC = ∑' μ, if μ = 0 then 0 else ‖bJ μ‖ * A ^ additiveFastDegree μ := by
    have hfun : (fun μ => ‖cJ μ‖ * A ^ additiveFastDegree μ) =
        fun μ => if μ = 0 then 0 else ‖bJ μ‖ * A ^ additiveFastDegree μ := by
      funext μ
      exact hcst μ
    unfold SC
    rw [hfun]
  have hgap : SB = 1 + SC := by
    unfold SB
    rw [hraw, hdeg0, pow_zero, hnorm0, one_mul, ← hSC]
  have hprodsum := fastCoefficientProduct_sum_le cJ fJ hA hsumc.1 hsumf
  have hdelta : HasSum (fun μ : MixedFastIndex S => if μ = 0 then (1 : ℝ) else 0) 1 :=
    hasSum_ite_eq 0 1
  have hRHS : Summable (fun μ => (if μ = 0 then (1 : ℝ) else 0) +
      ‖mixedCoefficientProduct cJ fJ μ‖ * A ^ additiveFastDegree μ) :=
    hdelta.summable.add hprodsum.1
  have hSF : SF ≤ 1 + SC * SF := by
    have hle := hsumf.tsum_le_tsum hterm hRHS
    have hclosed : (∑' μ, ((if μ = 0 then (1 : ℝ) else 0) +
        ‖mixedCoefficientProduct cJ fJ μ‖ * A ^ additiveFastDegree μ)) =
        1 + ∑' μ, ‖mixedCoefficientProduct cJ fJ μ‖ * A ^ additiveFastDegree μ := by
      rw [hdelta.summable.tsum_add hprodsum.1, hdelta.tsum_eq]
    rw [hclosed] at hle
    have hprodle : (∑' μ, ‖mixedCoefficientProduct cJ fJ μ‖ * A ^ additiveFastDegree μ) ≤
        SC * SF := by
      unfold SC SF
      exact hprodsum.2
    calc
      SF ≤ 1 + ∑' μ, ‖mixedCoefficientProduct cJ fJ μ‖ * A ^ additiveFastDegree μ := by
        unfold SF
        exact hle
      _ ≤ 1 + SC * SF := by
        rw [add_comm (1 : ℝ), add_comm (1 : ℝ) (SC * SF)]
        exact add_le_add_left hprodle 1
  have hpos : 0 < 2 - SB := by
    have hSBle : SB ≤ Real.exp (1 / 16) * (4 / 3) := by
      simpa [SB] using hSBJ
    linarith [hSBle, hC]
  have hmul : (2 - SB) * SF ≤ 1 := by
    have hrest : SF - SC * SF ≤ 1 := by linarith [hSF]
    calc
      (2 - SB) * SF = (1 - SC) * SF := by
        rw [hgap]
        ring
      _ = SF - SC * SF := by ring
      _ ≤ 1 := hrest
  have hSF_le : SF ≤ (2 - SB)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀' hpos).2 hmul
  have hSBle : SB ≤ Real.exp (1 / 16) * (4 / 3) := by
    simpa [SB] using hSBJ
  have hposC : 0 < 2 - Real.exp (1 / 16) * (4 / 3) := by linarith [hC]
  have horder : 2 - Real.exp (1 / 16) * (4 / 3) ≤ 2 - SB := by linarith [hSBle]
  have hfinal : SF ≤ (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ :=
    hSF_le.trans (inv_anti₀ hposC horder)
  have hmatch : (fun μ => (if inJ μ then ‖f μ‖ else 0) * A ^ additiveFastDegree μ) =
      fun μ => ‖fJ μ‖ * A ^ additiveFastDegree μ := by
    funext μ
    rw [hnormJ]
  have hsumGoal : Summable (fun μ =>
      (if inJ μ then ‖f μ‖ else 0) * A ^ additiveFastDegree μ) := by
    rw [hmatch]
    exact hsumf
  have hleGoal : (∑' μ, (if inJ μ then ‖f μ‖ else 0) * A ^ additiveFastDegree μ) ≤
      (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
    rw [hmatch]
    simpa [SF] using hfinal
  exact ⟨hsumGoal, hleGoal⟩

/-- A nonzero chart imbalance is at least one lattice step. -/
private theorem fastImbalance_norm_ge (μ : MixedFastIndex S)
    (hμ : mixedChartImbalance S μ ≠ 0) :
    (fastOmega S : ℝ) ≤ ‖(mixedChartImbalance S μ : ℂ)‖ := by
  obtain ⟨q, hq⟩ := mixedChartImbalance_mem_omega S μ
  have hq0 : q ≠ 0 := by
    intro hz
    apply hμ
    rw [hq, hz, Int.cast_zero, mul_zero]
  have habs : (1 : ℝ) ≤ |(q : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq0
    exact_mod_cast h1
  have hpos : 0 < (fastOmega S : ℝ) := fastOmega_pos S
  have hreal : (mixedChartImbalance S μ : ℝ) = (fastOmega S : ℝ) * (q : ℝ) := by
    exact_mod_cast hq
  rw [Complex.norm_ratCast, hreal, abs_mul, abs_of_pos hpos]
  exact le_mul_of_one_le_right hpos.le habs

/-- Off balance, the linear fiber is the coefficient product of the graph derivative against itself,
divided by an imbalance of size at least one lattice step. -/
private theorem fastFiberOne_offBalance_norm_le (Φ : MixedFastChartLibrary S) {N M : ℕ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) (μ : MixedFastIndex S)
    (hleft : mixedChartLeftCharge S μ < N) (himb : mixedChartImbalance S μ ≠ 0) :
    ‖(Φ.chart N M hN hM).fiber 1 μ x‖ ≤
      ‖mixedCoefficientProduct
          (fun ν => mixedStateComposition S
              (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
              (fun κ => (Φ.chart N M hN hM).graph κ x) ν -
            (Φ.chart N M hN hM).beta ν x)
          (fun ν => (Φ.chart N M hN hM).fiber 1 ν x) μ‖ *
        (fastOmega S : ℝ)⁻¹ := by
  let χ := Φ.chart N M hN hM
  let divisor : ℂ := mixedChartImbalance S μ
  let product : ℂ :=
    mixedCoefficientProduct
      (fun ν => mixedStateComposition S (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
        (fun κ => χ.graph κ x) ν - χ.beta ν x)
      (fun ν => χ.fiber 1 ν x) μ
  have heq := χ.linear_equation μ x hx hleft
  have hgap := fastImbalance_norm_ge μ himb
  have hpos : 0 < ‖divisor‖ := lt_of_lt_of_le (fastOmega_pos S) hgap
  have hmul : ‖divisor‖ * ‖χ.fiber 1 μ x‖ = ‖product‖ := by
    have h := congrArg norm heq
    simpa [divisor, product, norm_mul] using h
  have hcoeff : ‖χ.fiber 1 μ x‖ = ‖product‖ / ‖divisor‖ := by
    rw [eq_div_iff hpos.ne', mul_comm]
    exact hmul
  calc
    ‖χ.fiber 1 μ x‖ = ‖product‖ / ‖divisor‖ := hcoeff
    _ ≤ ‖product‖ / (fastOmega S : ℝ) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (fastOmega_pos S) hgap
    _ = ‖product‖ * (fastOmega S : ℝ)⁻¹ := by rw [div_eq_mul_inv]

/-- Lattice separation of the retained ratio is the chart pole margin at scalar zero. -/
private theorem fastChart_poleMargin_of_separated (ν : ℝ) (c : ℂ) (δ : ℝ)
    (η : ComplexSpace S.ordinaryDimension)
    (hsep : (fastPoleLattices S ν).Separated c δ) :
    mixedChartPoleMargin S (fastFiberOrder ν) ((c, (0 : ℂ), η)) δ := by
  intro μ l hl hlM
  exact fastPoleMargin_of_separated S ν c δ hsep μ l hl hlM

/-- At every state inside the state disk the field coefficients, weighted by an amplitude inside the
profile radius, sum to the same bound as at state zero. -/
private theorem fastChartField_state_sum_le (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    {v : ℂ} (hv : ‖v‖ < S.stateRadius)
    {A : ℝ} (hA0 : 0 ≤ A) (hA : 2 * A < S.profileRadius) :
    Summable (fun μ : MixedFastIndex S =>
        ‖mixedChartField S η μ v‖ * A ^ additiveFastDegree μ) ∧
      (∑' μ, ‖mixedChartField S η μ v‖ * A ^ additiveFastDegree μ) ≤
        S.field.bound * (1 - 2 * A / S.profileRadius)⁻¹ ^
          (S.left.count + S.right.count) := by
  have hR := S.profileRadius_positive
  set q : ℝ := 2 * A / S.profileRadius
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (by norm_num) hA0) hR.le
  have hq1 : q < 1 := by
    dsimp [q]
    rw [div_lt_one hR]
    exact hA
  have hcenter : (S.stateCenter : ℂ) = 0 := by
    rw [S.damped_center h]
    simp
  have hvC : ‖v - (S.stateCenter : ℂ)‖ < S.stateRadius := by
    rw [hcenter, sub_zero]
    exact hv
  have hterm : ∀ μ : MixedFastIndex S,
      ‖mixedChartField S η μ v‖ * A ^ additiveFastDegree μ ≤
        S.field.bound * q ^ additiveFastDegree μ := by
    intro μ
    have hf := fastChartField_norm_le S hη hvC μ
    have hpow : (2 / S.profileRadius) ^ additiveFastDegree μ * A ^ additiveFastDegree μ =
        q ^ additiveFastDegree μ := by
      rw [← mul_pow]
      congr 1
      dsimp [q]
      field_simp
    calc
      ‖mixedChartField S η μ v‖ * A ^ additiveFastDegree μ ≤
          (S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree μ) *
            A ^ additiveFastDegree μ :=
        mul_le_mul_of_nonneg_right hf (pow_nonneg hA0 _)
      _ = S.field.bound * q ^ additiveFastDegree μ := by
        rw [mul_assoc, hpow]
  have hnonneg : ∀ μ : MixedFastIndex S,
      0 ≤ ‖mixedChartField S η μ v‖ * A ^ additiveFastDegree μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA0 _)
  have hgeom := fastDegree_geometric_summable (S.left.count + S.right.count) hq0 hq1
  have hmaj : Summable (fun μ : MixedFastIndex S =>
      S.field.bound * q ^ additiveFastDegree μ) := hgeom.mul_left S.field.bound
  have hsum : Summable (fun μ : MixedFastIndex S =>
      ‖mixedChartField S η μ v‖ * A ^ additiveFastDegree μ) :=
    hmaj.of_nonneg_of_le hnonneg hterm
  refine ⟨hsum, ?_⟩
  have hle := hsum.tsum_le_tsum hterm hmaj
  have hclosed : (∑' μ : MixedFastIndex S, S.field.bound * q ^ additiveFastDegree μ) =
      S.field.bound * (1 - q)⁻¹ ^ (S.left.count + S.right.count) := by
    rw [tsum_mul_left, fastDegree_geometric_tsum _ hq0 hq1]
  rw [hclosed] at hle
  simpa [q] using hle

private theorem fastRowAppendSliceContinuous (n p : ℕ) (η : ComplexSpace p) :
    Continuous (fun x : ComplexSpace n => Fin.append x η) := by
  let L : ComplexSpace n →L[ℂ] ComplexSpace (n + p) :=
    ContinuousLinearMap.pi (Fin.addCases
      (fun i => (ContinuousLinearMap.proj i : ComplexSpace n →L[ℂ] ℂ))
      (fun _ => 0))
  have happend (x : ComplexSpace n) : Fin.append x η = L x + Fin.append 0 η := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [Fin.append_left, Fin.append_right, L]
  have heq : (fun x : ComplexSpace n => Fin.append x η) =
      fun x => L x + Fin.append 0 η := funext happend
  rw [heq]
  exact L.continuous.add continuous_const

private theorem fastRowAppendSliceAnalytic (n p : ℕ) (η : ComplexSpace p) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace n => Fin.append x η) Set.univ := by
  intro x _
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [Fin.append_left]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) a).analyticAt x
  · simp only [Fin.append_right]
    exact analyticAt_const

private theorem fastRowFderivAppendFixed {n p : ℕ}
    {f : ComplexSpace (n + p) → ℂ} (η : ComplexSpace p) (x : ComplexSpace n)
    (i : Fin n) (hf : DifferentiableAt ℂ f (Fin.append x η)) :
    fderiv ℂ (fun y => f (Fin.append y η)) x (Pi.single i (1 : ℂ)) =
      fderiv ℂ f (Fin.append x η) (Pi.single (Fin.castAdd p i) 1) := by
  let L : ComplexSpace n →L[ℂ] ComplexSpace (n + p) :=
    ContinuousLinearMap.pi (Fin.addCases
      (fun j => (ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ))
      (fun _ => 0))
  have happend (y : ComplexSpace n) : Fin.append y η = L y + Fin.append 0 η := by
    ext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
      simp [Fin.append_left, Fin.append_right, L]
  have hmap : HasFDerivAt (fun y : ComplexSpace n => Fin.append y η) L x := by
    have heq : (fun y : ComplexSpace n => Fin.append y η) =
        fun y => L y + Fin.append 0 η := funext happend
    rw [heq]
    exact L.hasFDerivAt.add_const (Fin.append 0 η)
  have hcomp := hf.hasFDerivAt.comp x hmap
  rw [show (fun y => f (Fin.append y η)) = f ∘ (fun y => Fin.append y η) from rfl,
    hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hsingle : L (Pi.single i (1 : ℂ)) = Pi.single (Fin.castAdd p i) 1 := by
    ext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · by_cases hik : k = i
      · subst k
        simp [L, Fin.append_left]
      · have hne : Fin.castAdd p k ≠ Fin.castAdd p i :=
          fun heq => hik (Fin.castAdd_inj.mp heq)
        simp [L, Fin.append_left, hik, hne]
    · have hne : Fin.natAdd n k ≠ Fin.castAdd p i := by
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv
        omega
      simp [L, Fin.append_right, hne]
  rw [hsingle]

private theorem fastRowComplexProfileJetAnalytic {n : ℕ} {U : Set (ComplexSpace n)}
    {f : ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ word : List (Fin n), AnalyticOnNhd ℂ (complexProfileJet word f) U := by
  intro word
  induction word with
  | nil => exact hf
  | cons i word ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (complexProfileJet word f)) U := ih.fderiv
      exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).comp_analyticOnNhd hderiv

private theorem fastRowComplexProfileJetAppendSlice {n p : ℕ}
    {f : ComplexSpace (n + p) → ℂ} {U : Set (ComplexSpace (n + p))}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (η : ComplexSpace p) :
    ∀ (word : List (Fin n)) (x : ComplexSpace n), Fin.append x η ∈ U →
      complexProfileJet word (fun y => f (Fin.append y η)) x =
        complexProfileJet (word.map (Fin.castAdd p)) f (Fin.append x η) := by
  intro word
  induction word with
  | nil => intro x hx; rfl
  | cons i word ih =>
      intro x hx
      let V : Set (ComplexSpace n) := {y | Fin.append y η ∈ U}
      have hV : IsOpen V := hU.preimage (fastRowAppendSliceContinuous n p η)
      have htail : AnalyticOnNhd ℂ
          (complexProfileJet (word.map (Fin.castAdd p)) f) U :=
        fastRowComplexProfileJetAnalytic hf (word.map (Fin.castAdd p))
      have hev : complexProfileJet word (fun y => f (Fin.append y η)) =ᶠ[𝓝 x]
          fun y => complexProfileJet (word.map (Fin.castAdd p)) f (Fin.append y η) := by
        filter_upwards [hV.mem_nhds hx] with y hy
        exact ih y hy
      change fderiv ℂ (complexProfileJet word (fun y => f (Fin.append y η))) x
          (Pi.single i (1 : ℂ)) =
        fderiv ℂ (complexProfileJet (word.map (Fin.castAdd p)) f)
          (Fin.append x η) (Pi.single (Fin.castAdd p i) (1 : ℂ))
      rw [hev.fderiv_eq]
      exact fastRowFderivAppendFixed η x i
        ((htail (Fin.append x η) hx).differentiableAt)

private theorem fastRowAppendZeroRight (n : ℕ) (x : ComplexSpace n) :
    Fin.append x (0 : ComplexSpace 0) = x := by
  have h0 : (0 : ComplexSpace 0) = Fin.elim0 := Subsingleton.elim _ _
  rw [h0, Fin.append_elim0]
  funext i
  simp

private theorem fastRowProfileTaylorCoefficientZero {n : ℕ} (μ : Fin n → ℕ)
    (f : ComplexSpace n → ℂ) :
    profileTaylorCoefficient (p := 0) μ f 0 =
      complexProfileJet ((List.finRange n).flatMap fun i => List.replicate (μ i) i) f 0 /
        ∏ i : Fin n, ((μ i).factorial : ℂ) := by
  unfold profileTaylorCoefficient
  have hslice : (fun x : ComplexSpace n => f (Fin.append x (0 : ComplexSpace 0))) = f := by
    funext x
    rw [fastRowAppendZeroRight n x]
  rw [hslice]

private theorem fastRowFastCoordinatesAppend {l r : ℕ} (x : ComplexSpace (l + r)) :
    Fin.append (fun i : Fin l => x (Fin.castAdd r i))
      (fun i : Fin r => x (Fin.natAdd l i)) = x := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]

private theorem fastRowFastZeroAppend {l r : ℕ} :
    Fin.append (0 : ComplexSpace l) (0 : ComplexSpace r) =
      (0 : ComplexSpace (l + r)) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]

/-- In the damped model every field row is analytic in the state on the state disk. -/
private theorem fastChartField_state_analytic (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) (κ : MixedFastIndex S) :
    AnalyticOnNhd ℂ (mixedChartField S η κ) (Metric.ball 0 S.stateRadius) := by
  let n := S.left.count + S.right.count
  let word := (List.finRange n).flatMap fun i => List.replicate (κ i) i
  let fullWord := word.map (Fin.castAdd 1)
  let denominator := ∏ i : Fin n, ((κ i).factorial : ℂ)
  let slice : ComplexSpace (n + 1) → ℂ := fun y => S.field.value (Fin.append y η)
  let U : Set (ComplexSpace (n + 1)) := {y | Fin.append y η ∈ S.field.domain}
  let statePoint : ℂ → ComplexSpace (n + 1) :=
    fun v => Fin.append (0 : ComplexSpace n) (fun _ : Fin 1 => v)
  let profileSlice : ℂ → ComplexSpace n → ℂ := fun v E =>
    S.field.value (Fin.append (Fin.append
      (Fin.append (fun i => E (Fin.castAdd S.right.count i))
        (fun i => E (Fin.natAdd S.left.count i)))
      (fun _ : Fin 1 => v)) η)
  have hUopen : IsOpen U := by
    exact S.field.domain_open.preimage
      (fastRowAppendSliceContinuous (n + 1) S.ordinaryDimension η)
  have hsliceAnalytic : AnalyticOnNhd ℂ slice U := by
    exact S.field.analytic.comp
      ((fastRowAppendSliceAnalytic (n + 1) S.ordinaryDimension η).mono (Set.subset_univ _))
      (by intro y hy; exact hy)
  have hjetAnalytic : AnalyticOnNhd ℂ (complexProfileJet fullWord slice) U :=
    fastRowComplexProfileJetAnalytic hsliceAnalytic fullWord
  have hstatePointAnalytic : AnalyticOnNhd ℂ statePoint (Metric.ball 0 S.stateRadius) := by
    intro v hv
    refine AnalyticAt.pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact analyticAt_const
    · simp only [Fin.append_right]
      exact analyticAt_id
  have hstatePointMem : ∀ v ∈ Metric.ball (0 : ℂ) S.stateRadius, statePoint v ∈ U := by
    intro v hv
    have hv' : ‖v - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      have hc : S.stateCenter = 0 := S.damped_center h
      simpa [hc, Metric.mem_ball, dist_eq_norm] using hv
    have hroom := S.larger_room (0 : ComplexSpace S.left.count)
      (0 : ComplexSpace S.right.count) v η
      (by simpa using S.profileRadius_positive)
      (by simpa using S.profileRadius_positive) hv' hη
    have hzero := fastRowFastZeroAppend (l := S.left.count) (r := S.right.count)
    have hpoint : Fin.append (Fin.append (Fin.append (0 : ComplexSpace S.left.count)
        (0 : ComplexSpace S.right.count)) (fun _ : Fin 1 => v)) η =
      Fin.append (statePoint v) η := by
      rw [hzero]
    change Fin.append (statePoint v) η ∈ S.field.domain
    rw [← hpoint]
    exact hroom
  have hcomposed : AnalyticOnNhd ℂ
      (fun v => complexProfileJet fullWord slice (statePoint v))
      (Metric.ball 0 S.stateRadius) := hjetAnalytic.comp hstatePointAnalytic hstatePointMem
  have hresult : AnalyticOnNhd ℂ
      (fun v => complexProfileJet fullWord slice (statePoint v) / denominator)
      (Metric.ball 0 S.stateRadius) := hcomposed.div_const (c := denominator)
  apply hresult.congr Metric.isOpen_ball
  intro v hv
  have hjet := fastRowComplexProfileJetAppendSlice hUopen hsliceAnalytic
      (fun _ : Fin 1 => v) word (0 : ComplexSpace n) (hstatePointMem v hv)
  have hprofileSlice : profileSlice v =
      (fun E : ComplexSpace n => slice (Fin.append E (fun _ : Fin 1 => v))) := by
    funext E
    dsimp [profileSlice, slice]
    rw [fastRowFastCoordinatesAppend E]
  have hcoeff : mixedChartField S η κ v =
      complexProfileJet fullWord slice (statePoint v) / denominator := by
    change profileTaylorCoefficient (p := 0) κ (profileSlice v) 0 = _
    rw [fastRowProfileTaylorCoefficientZero]
    rw [hprofileSlice]
    simpa [word, fullWord, denominator, statePoint] using
      congrArg (fun z : ℂ => z / denominator) hjet
  exact hcoeff.symm

/-- A state Taylor coefficient of a field row is the field bound times geometric factors in the
profile radius and the state radius. -/
private theorem fastChartField_taylor_norm_le (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    (κ : MixedFastIndex S) (j : ℕ) :
    ‖iteratedDeriv j (mixedChartField S η κ) 0 / (j.factorial : ℂ)‖ ≤
      S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree κ *
        (2 / S.stateRadius) ^ j := by
  have hRs := S.stateRadius_positive
  have hcenter : (S.stateCenter : ℂ) = 0 := by
    rw [S.damped_center h]
    simp
  set C := S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree κ
  have hr : 0 < S.stateRadius / 2 := by positivity
  have hRlt : S.stateRadius / 2 < S.stateRadius := by linarith
  have han := fastChartField_state_analytic h hη κ
  have hsub : closure (Metric.ball (0 : ℂ) (S.stateRadius / 2)) ⊆
      Metric.ball 0 S.stateRadius := by
    intro z hz
    have hzc : z ∈ Metric.closedBall 0 (S.stateRadius / 2) :=
      Metric.closure_ball_subset_closedBall hz
    have hzn : ‖z‖ ≤ S.stateRadius / 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hzc
    rw [Metric.mem_ball, dist_zero_right]
    exact hzn.trans_lt hRlt
  have hdc : DiffContOnCl ℂ (mixedChartField S η κ) (Metric.ball 0 (S.stateRadius / 2)) :=
    ((han.mono hsub).differentiableOn).diffContOnCl
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) (S.stateRadius / 2),
      ‖mixedChartField S η κ z‖ ≤ C := by
    intro z hz
    have hzn : ‖z‖ = S.stateRadius / 2 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hv : ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      rw [hcenter, sub_zero, hzn]
      exact hRlt
    exact fastChartField_norm_le S hη hv κ
  have hcauchy :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hdc hsphere
  have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hfac]
  calc
    _ ≤ (j.factorial : ℝ) * C / (S.stateRadius / 2) ^ j := hcauchy
    _ = C * (2 / S.stateRadius) ^ j * (j.factorial : ℝ) := by
      rw [div_pow, div_pow]
      field_simp

/-- The state Taylor coefficients of the field, weighted by an amplitude inside the profile radius,
sum to the state-zero majorant divided by a power of the state radius. -/
private theorem fastChartField_taylor_sum_le (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    {A : ℝ} (hA0 : 0 ≤ A) (hA : 2 * A < S.profileRadius) (j : ℕ) :
    Summable (fun μ : MixedFastIndex S =>
        ‖iteratedDeriv j (mixedChartField S η μ) 0 / (j.factorial : ℂ)‖ *
          A ^ additiveFastDegree μ) ∧
      (∑' μ, ‖iteratedDeriv j (mixedChartField S η μ) 0 / (j.factorial : ℂ)‖ *
          A ^ additiveFastDegree μ) ≤
        S.field.bound * (2 / S.stateRadius) ^ j *
          (1 - 2 * A / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) := by
  have hR := S.profileRadius_positive
  set q : ℝ := 2 * A / S.profileRadius
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (by norm_num) hA0) hR.le
  have hq1 : q < 1 := by
    dsimp [q]
    rw [div_lt_one hR]
    exact hA
  have hterm : ∀ μ : MixedFastIndex S,
      ‖iteratedDeriv j (mixedChartField S η μ) 0 / (j.factorial : ℂ)‖ *
          A ^ additiveFastDegree μ ≤
        S.field.bound * (2 / S.stateRadius) ^ j * q ^ additiveFastDegree μ := by
    intro μ
    have hf := fastChartField_taylor_norm_le h hη μ j
    have hpow : (2 / S.profileRadius) ^ additiveFastDegree μ * A ^ additiveFastDegree μ =
        q ^ additiveFastDegree μ := by
      rw [← mul_pow]
      congr 1
      dsimp [q]
      field_simp
    calc
      ‖iteratedDeriv j (mixedChartField S η μ) 0 / (j.factorial : ℂ)‖ *
          A ^ additiveFastDegree μ ≤
          (S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree μ *
              (2 / S.stateRadius) ^ j) * A ^ additiveFastDegree μ :=
        mul_le_mul_of_nonneg_right hf (pow_nonneg hA0 _)
      _ = S.field.bound * (2 / S.stateRadius) ^ j *
          ((2 / S.profileRadius) ^ additiveFastDegree μ * A ^ additiveFastDegree μ) := by
        ring
      _ = S.field.bound * (2 / S.stateRadius) ^ j * q ^ additiveFastDegree μ := by
        rw [hpow]
  have hnonneg : ∀ μ : MixedFastIndex S, 0 ≤
      ‖iteratedDeriv j (mixedChartField S η μ) 0 / (j.factorial : ℂ)‖ *
        A ^ additiveFastDegree μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA0 _)
  have hgeom := fastDegree_geometric_summable (S.left.count + S.right.count) hq0 hq1
  have hmaj : Summable (fun μ : MixedFastIndex S =>
      S.field.bound * (2 / S.stateRadius) ^ j * q ^ additiveFastDegree μ) :=
    hgeom.mul_left _
  have hsum : Summable (fun μ : MixedFastIndex S =>
      ‖iteratedDeriv j (mixedChartField S η μ) 0 / (j.factorial : ℂ)‖ *
        A ^ additiveFastDegree μ) :=
    hmaj.of_nonneg_of_le hnonneg hterm
  refine ⟨hsum, ?_⟩
  have hle := hsum.tsum_le_tsum hterm hmaj
  have hclosed :
      (∑' μ : MixedFastIndex S,
        S.field.bound * (2 / S.stateRadius) ^ j * q ^ additiveFastDegree μ) =
      S.field.bound * (2 / S.stateRadius) ^ j *
        (1 - q)⁻¹ ^ (S.left.count + S.right.count) := by
    rw [tsum_mul_left, fastDegree_geometric_tsum _ hq0 hq1]
  rw [hclosed] at hle
  simpa [q] using hle

private theorem fastNat_succ_le_two_pow (j : ℕ) : j + 1 ≤ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hpow : 1 ≤ 2 ^ j := one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2)
      calc
        j + 1 + 1 ≤ 2 ^ j + 1 := add_le_add_left ih 1
        _ ≤ 2 ^ j + 2 ^ j := add_le_add_right hpow (2 ^ j)
        _ = 2 * 2 ^ j := by rw [two_mul]
        _ = 2 ^ (j + 1) := by rw [pow_succ, mul_comm]

/-- The Taylor coefficient of a derivative is the next coefficient times its order. -/
private theorem fastDerivIter_div_factorial (f : ℂ → ℂ) (j : ℕ) :
    iteratedDeriv j (deriv f) 0 / (j.factorial : ℂ) =
      ((j + 1 : ℕ) : ℂ) *
        (iteratedDeriv (j + 1) f 0 / ((j + 1).factorial : ℂ)) := by
  have hiter : iteratedDeriv j (deriv f) = iteratedDeriv (j + 1) f :=
    (iteratedDeriv_succ' (f := f) (n := j)).symm
  rw [hiter]
  have hfac : ((j + 1).factorial : ℂ) =
      ((j + 1 : ℕ) : ℂ) * (j.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  rw [hfac]
  field_simp

/-- A state Taylor coefficient of a field derivative carries one extra state radius. -/
private theorem fastChartField_derivTaylor_norm_le (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    (κ : MixedFastIndex S) (j : ℕ) :
    ‖iteratedDeriv j (fun v => deriv (mixedChartField S η κ) v) 0 / (j.factorial : ℂ)‖ ≤
      ((j + 1 : ℕ) : ℝ) *
        (S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree κ *
          (2 / S.stateRadius) ^ (j + 1)) := by
  rw [fastDerivIter_div_factorial, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (fastChartField_taylor_norm_le h hη κ (j + 1))
    (Nat.cast_nonneg _)

/-- The state Taylor coefficients of the field derivative sum with one extra state radius and a
linear factor in the order. -/
private theorem fastChartField_derivTaylor_sum_le (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    {A : ℝ} (hA0 : 0 ≤ A) (hA : 2 * A < S.profileRadius) (j : ℕ) :
    Summable (fun μ : MixedFastIndex S =>
        ‖iteratedDeriv j (fun v => deriv (mixedChartField S η μ) v) 0 /
            (j.factorial : ℂ)‖ * A ^ additiveFastDegree μ) ∧
      (∑' μ, ‖iteratedDeriv j (fun v => deriv (mixedChartField S η μ) v) 0 /
            (j.factorial : ℂ)‖ * A ^ additiveFastDegree μ) ≤
        ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) *
          (1 - 2 * A / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) := by
  have hR := S.profileRadius_positive
  set q : ℝ := 2 * A / S.profileRadius
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (by norm_num) hA0) hR.le
  have hq1 : q < 1 := by
    dsimp [q]
    rw [div_lt_one hR]
    exact hA
  have hterm : ∀ μ : MixedFastIndex S,
      ‖iteratedDeriv j (fun v => deriv (mixedChartField S η μ) v) 0 / (j.factorial : ℂ)‖ *
          A ^ additiveFastDegree μ ≤
        ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) *
          q ^ additiveFastDegree μ := by
    intro μ
    have hf := fastChartField_derivTaylor_norm_le h hη μ j
    have hpow : (2 / S.profileRadius) ^ additiveFastDegree μ * A ^ additiveFastDegree μ =
        q ^ additiveFastDegree μ := by
      rw [← mul_pow]
      congr 1
      dsimp [q]
      field_simp
    calc
      ‖iteratedDeriv j (fun v => deriv (mixedChartField S η μ) v) 0 / (j.factorial : ℂ)‖ *
          A ^ additiveFastDegree μ ≤
          (((j + 1 : ℕ) : ℝ) *
              (S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree μ *
                (2 / S.stateRadius) ^ (j + 1))) * A ^ additiveFastDegree μ :=
        mul_le_mul_of_nonneg_right hf (pow_nonneg hA0 _)
      _ = ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) *
          ((2 / S.profileRadius) ^ additiveFastDegree μ * A ^ additiveFastDegree μ) := by
        ring
      _ = ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) *
          q ^ additiveFastDegree μ := by
        rw [hpow]
  have hnonneg : ∀ μ : MixedFastIndex S, 0 ≤
      ‖iteratedDeriv j (fun v => deriv (mixedChartField S η μ) v) 0 / (j.factorial : ℂ)‖ *
        A ^ additiveFastDegree μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA0 _)
  have hgeom := fastDegree_geometric_summable (S.left.count + S.right.count) hq0 hq1
  have hmaj : Summable (fun μ : MixedFastIndex S =>
      ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) *
        q ^ additiveFastDegree μ) := hgeom.mul_left _
  have hsum : Summable (fun μ : MixedFastIndex S =>
      ‖iteratedDeriv j (fun v => deriv (mixedChartField S η μ) v) 0 / (j.factorial : ℂ)‖ *
        A ^ additiveFastDegree μ) := hmaj.of_nonneg_of_le hnonneg hterm
  refine ⟨hsum, ?_⟩
  have hle := hsum.tsum_le_tsum hterm hmaj
  have hclosed :
      (∑' μ : MixedFastIndex S, ((j + 1 : ℕ) : ℝ) * S.field.bound *
          (2 / S.stateRadius) ^ (j + 1) * q ^ additiveFastDegree μ) =
        ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) *
          (1 - q)⁻¹ ^ (S.left.count + S.right.count) := by
    rw [tsum_mul_left, fastDegree_geometric_tsum _ hq0 hq1]
  rw [hclosed] at hle
  simpa [q] using hle

set_option maxHeartbeats 8000000 in
/-- The state composition of the field derivative along the output graph has a weighted sum
independent of the clock ratio. -/
private theorem fastChartDerivComposition_sum_le (h : S.damped = true)
    (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) :
    Summable (fun μ : MixedFastIndex S =>
        ‖mixedStateComposition S (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
            (fun κ => (Φ.chart N M hN hM).graph κ x) μ‖ *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) ∧
      (∑' μ, ‖mixedStateComposition S (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
            (fun κ => (Φ.chart N M hN hM).graph κ x) μ‖ *
          (4 * Φ.amplitude) ^ additiveFastDegree μ) ≤
        S.field.bound * (2 / S.stateRadius) *
          (1 - 8 * Φ.amplitude / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) *
          (4 / 3) := by
  classical
  let χ := Φ.chart N M hN hM
  let A : ℝ := 4 * Φ.amplitude
  have hA : 0 < A := mul_pos (by norm_num) Φ.amplitude_positive
  have hwide : 2 * A < S.profileRadius := by
    simp only [A]
    linarith [Φ.amplitude_inside]
  have hparam4 : ‖x.2.2 - complexify S.parameterCenter‖ < 4 * Φ.parameterRadius := by
    have hx' := hx
    simp only [mixedFastChartDomain, Set.mem_ofPred_eq] at hx'
    exact hx'.2.2.2.1
  have hparam : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    hparam4.trans (by linarith [Φ.parameter_inside, Φ.parameter_positive])
  let F : MixedFastIndex S → ℂ → ℂ := fun κ v => deriv (mixedChartField S x.2.2 κ) v
  let φ : MixedFastIndex S → ℂ := fun κ => χ.graph κ x
  have hφ0 : φ 0 = 0 := χ.graph_zero x
  have hgraph := fastGraph_sum_le Φ hN hM x hx
  let σ : ℝ := ∑' μ, ‖φ μ‖ * A ^ additiveFastDegree μ
  have hσlt : σ < Φ.stateRadius / 16 := by
    simpa [σ, φ, A, χ] using hgraph.2
  have hσsum : Summable (fun μ : MixedFastIndex S => ‖φ μ‖ * A ^ additiveFastDegree μ) := by
    simpa [φ, A, χ] using hgraph.1
  have hσ0 : 0 ≤ σ := tsum_nonneg fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _)
  have hRs := S.stateRadius_positive
  have hσS : σ < S.stateRadius / 16 := by
    have hinside : 16 * Φ.stateRadius < S.stateRadius := Φ.state_inside
    calc
      σ < Φ.stateRadius / 16 := hσlt
      _ = (16 * Φ.stateRadius) / 256 := by ring
      _ < S.stateRadius / 256 := div_lt_div_of_pos_right hinside (by norm_num)
      _ ≤ S.stateRadius / 16 := by
        rw [div_le_div_iff_of_pos_left hRs (by norm_num) (by norm_num)]
        norm_num
  let r : ℝ := 4 * σ / S.stateRadius
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) hσ0) hRs.le
  have hr14 : r < 1 / 4 := by
    dsimp [r]
    rw [div_lt_iff₀ hRs]
    have hlt : 4 * σ < 4 * (S.stateRadius / 16) :=
      mul_lt_mul_of_pos_left hσS (by norm_num)
    have hrew : 4 * (S.stateRadius / 16) = (1 / 4) * S.stateRadius := by ring
    linarith
  have hr1 : r < 1 := hr14.trans (by norm_num)
  have hposGap : 0 < 1 - r := by linarith
  have hthree : (3 : ℝ) / 4 < 1 - r := by linarith
  have hinv : (1 - r)⁻¹ < 4 / 3 := by
    have h34 : (0 : ℝ) < 3 / 4 := by norm_num
    have hlt : (1 - r)⁻¹ < ((3 : ℝ) / 4)⁻¹ :=
      inv_strictAntiOn (Set.mem_Ioi.mpr h34) (Set.mem_Ioi.mpr hposGap) hthree
    have h43 : ((3 : ℝ) / 4)⁻¹ = 4 / 3 := by norm_num
    rw [h43] at hlt
    exact hlt
  let G : ℝ := (1 - 2 * A / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count)
  have hden : 0 < 1 - 2 * A / S.profileRadius := by
    have hlt : 2 * A / S.profileRadius < 1 := by
      rw [div_lt_one S.profileRadius_positive]
      exact hwide
    linarith
  have hG0 : 0 ≤ G := by
    dsimp [G]
    exact pow_nonneg (inv_nonneg.mpr hden.le) _
  let C0 : ℝ := S.field.bound * (2 / S.stateRadius) * G
  have hC0 : 0 ≤ C0 :=
    mul_nonneg (mul_nonneg S.field.bound_positive.le (div_nonneg (by norm_num) hRs.le)) hG0
  let taylor (j : ℕ) : MixedFastIndex S → ℂ :=
    fun κ => iteratedDeriv j (F κ) 0 / (j.factorial : ℂ)
  let comp (μ : MixedFastIndex S) : ℂ := mixedStateComposition S F φ μ
  let term (μ : MixedFastIndex S) : ℝ := ‖comp μ‖ * A ^ additiveFastDegree μ
  have hterm0 : ∀ μ, 0 ≤ term μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _)
  have hpiece (j : ℕ) :
      Summable (fun μ : MixedFastIndex S =>
          ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ *
            A ^ additiveFastDegree μ) ∧
        (∑' μ, ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ *
            A ^ additiveFastDegree μ) ≤
          C0 * r ^ j := by
    have htaylor := fastChartField_derivTaylor_sum_le h hparam hA.le hwide j
    have hpow := fastArrayPow_weighted_le φ hA.le j hσsum
    have hprod := fastCoefficientProduct_sum_le (taylor j) (fastArrayPow φ j) hA.le
      (by simpa [taylor, F] using htaylor.1) hpow.1
    have hleft : (∑' μ, ‖taylor j μ‖ * A ^ additiveFastDegree μ) ≤
        ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) * G := by
      simpa [taylor, F, A, G] using htaylor.2
    have hright : (∑' μ, ‖fastArrayPow φ j μ‖ * A ^ additiveFastDegree μ) ≤ σ ^ j := by
      simpa [σ] using hpow.2
    have hleft0 : 0 ≤ ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) * G :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) S.field.bound_positive.le)
        (pow_nonneg (div_nonneg (by norm_num) hRs.le) _)) hG0
    have hmul := mul_le_mul hleft hright
      (tsum_nonneg fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _))
      hleft0
    have hre : ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) * G * σ ^ j =
        C0 * (((j + 1 : ℕ) : ℝ) * (2 * σ / S.stateRadius) ^ j) := by
      calc
        ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) * G * σ ^ j =
            S.field.bound * (2 / S.stateRadius) * G *
              (((j + 1 : ℕ) : ℝ) * ((2 / S.stateRadius) ^ j * σ ^ j)) := by ring
        _ = C0 * (((j + 1 : ℕ) : ℝ) * (2 * σ / S.stateRadius) ^ j) := by
            rw [← mul_pow, show (2 / S.stateRadius) * σ = 2 * σ / S.stateRadius by ring]
    have htwo : C0 * (((j + 1 : ℕ) : ℝ) * (2 * σ / S.stateRadius) ^ j) ≤ C0 * r ^ j := by
      have hnat : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j := by
        exact_mod_cast fastNat_succ_le_two_pow j
      have hρ0 : 0 ≤ 2 * σ / S.stateRadius := div_nonneg (mul_nonneg (by norm_num) hσ0) hRs.le
      have hleρ : ((j + 1 : ℕ) : ℝ) * (2 * σ / S.stateRadius) ^ j ≤
          (2 * (2 * σ / S.stateRadius)) ^ j := by
        calc
          ((j + 1 : ℕ) : ℝ) * (2 * σ / S.stateRadius) ^ j ≤
              (2 : ℝ) ^ j * (2 * σ / S.stateRadius) ^ j :=
            mul_le_mul_of_nonneg_right hnat (pow_nonneg hρ0 _)
          _ = (2 * (2 * σ / S.stateRadius)) ^ j := by rw [← mul_pow]
      have hrw : 2 * (2 * σ / S.stateRadius) = r := by
        simp only [r]
        ring
      rw [hrw] at hleρ
      exact mul_le_mul_of_nonneg_left hleρ hC0
    exact ⟨hprod.1, hprod.2.trans ((hmul.trans_eq hre).trans htwo)⟩
  have hgeom (K : ℕ) : ∑ j ∈ Finset.range K, r ^ j ≤ (1 - r)⁻¹ := by
    have hs := summable_geometric_of_lt_one hr0 hr1
    have hle := hs.sum_le_tsum (Finset.range K) fun j _ => pow_nonneg hr0 j
    rwa [tsum_geometric_of_lt_one hr0 hr1] at hle
  have hfin : ∀ s : Finset (MixedFastIndex S), ∑ μ ∈ s, term μ ≤ C0 * (4 / 3) := by
    intro s
    let K := s.sup (fun μ => additiveFastDegree μ) + 1
    let piece (j : ℕ) (μ : MixedFastIndex S) : ℝ :=
      ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ * A ^ additiveFastDegree μ
    have hwideK : ∀ μ ∈ s, Finset.range (additiveFastDegree μ + 1) ⊆ Finset.range K := by
      intro μ hμ
      exact Finset.range_mono (Nat.succ_le_succ (Finset.le_sup hμ))
    calc
      ∑ μ ∈ s, term μ ≤ ∑ μ ∈ s, ∑ j ∈ Finset.range K, piece j μ := by
        refine Finset.sum_le_sum fun μ hμ => ?_
        have hsumμ : comp μ =
            ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
              mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ := by
          simpa [comp, taylor, F, φ] using fastStateComposition_eq_sum F φ hφ0 μ
        unfold term
        rw [hsumμ]
        calc
          ‖∑ j ∈ Finset.range (additiveFastDegree μ + 1),
              mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ *
              A ^ additiveFastDegree μ ≤
            (∑ j ∈ Finset.range (additiveFastDegree μ + 1),
              ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖) *
              A ^ additiveFastDegree μ :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hA.le _)
          _ = ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
              ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ *
                A ^ additiveFastDegree μ :=
            Finset.sum_mul _ _ _
          _ = ∑ j ∈ Finset.range (additiveFastDegree μ + 1), piece j μ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold piece
            rfl
          _ ≤ ∑ j ∈ Finset.range K, piece j μ :=
            Finset.sum_le_sum_of_subset_of_nonneg (hwideK μ hμ)
              fun j _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _)
      _ = ∑ j ∈ Finset.range K, ∑ μ ∈ s, piece j μ := Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range K, ∑' μ, piece j μ := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (hpiece j).1.sum_le_tsum s fun μ _ =>
          mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _)
      _ ≤ ∑ j ∈ Finset.range K, C0 * r ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        simpa [piece] using (hpiece j).2
      _ = C0 * ∑ j ∈ Finset.range K, r ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ C0 * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left (hgeom K) hC0
      _ ≤ C0 * (4 / 3) := mul_le_mul_of_nonneg_left (le_of_lt hinv) hC0
  have hgoal : C0 * (4 / 3) =
      S.field.bound * (2 / S.stateRadius) * G * (4 / 3) := by
    simp only [C0]
  have hbase : 1 - 2 * A / S.profileRadius = 1 - 8 * Φ.amplitude / S.profileRadius := by
    simp only [A]
    ring
  refine ⟨summable_of_sum_le hterm0 hfin, ?_⟩
  have htsum := (Real.tsum_le_of_sum_le hterm0 hfin).trans_eq (by rw [hgoal])
  simp only [G, hbase] at htsum
  simpa only [term, comp, F, φ, χ, A] using htsum

/-- A nonzero fast index has positive degree. -/
private theorem fastDegree_pos {n : ℕ} {μ : Fin n → ℕ} (hμ : μ ≠ 0) :
    1 ≤ additiveFastDegree μ := by
  have hne : additiveFastDegree μ ≠ 0 := by
    intro h0
    apply hμ
    ext i
    have hsum : ∑ j, μ j = 0 := by simpa [additiveFastDegree] using h0
    have hi : μ i ≤ ∑ j, μ j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)
    rw [hsum] at hi
    exact Nat.eq_zero_of_le_zero hi
  exact Nat.pos_of_ne_zero hne

/-- Vanishing at the zero index lets a smaller weight keep only the factor `t`. -/
private theorem fastWeighted_vanishConst_scale_le {n : ℕ} (a : (Fin n → ℕ) → ℂ)
    {A : ℝ} (hA : 0 ≤ A) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha0 : a 0 = 0)
    (hsum : Summable (fun μ : Fin n → ℕ => ‖a μ‖ * A ^ additiveFastDegree μ)) :
    Summable (fun μ : Fin n → ℕ => ‖a μ‖ * (t * A) ^ additiveFastDegree μ) ∧
      (∑' μ, ‖a μ‖ * (t * A) ^ additiveFastDegree μ) ≤
        t * ∑' μ, ‖a μ‖ * A ^ additiveFastDegree μ := by
  classical
  have hterm : ∀ μ, ‖a μ‖ * (t * A) ^ additiveFastDegree μ ≤
      t * (‖a μ‖ * A ^ additiveFastDegree μ) := by
    intro μ
    by_cases hμ : μ = 0
    · rw [hμ, ha0]
      simp only [norm_zero, zero_mul, mul_zero]
      exact le_rfl
    · have hdeg : 1 ≤ additiveFastDegree μ := fastDegree_pos hμ
      have hpow : t ^ additiveFastDegree μ ≤ t := by
        simpa [pow_one] using pow_le_pow_of_le_one ht0 ht1 hdeg
      calc
        ‖a μ‖ * (t * A) ^ additiveFastDegree μ =
            ‖a μ‖ * (t ^ additiveFastDegree μ * A ^ additiveFastDegree μ) := by
              rw [mul_pow]
        _ = ‖a μ‖ * t ^ additiveFastDegree μ * A ^ additiveFastDegree μ := by ring
        _ ≤ ‖a μ‖ * t * A ^ additiveFastDegree μ := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (pow_nonneg hA _)
        _ = t * (‖a μ‖ * A ^ additiveFastDegree μ) := by ring
  have hnonneg : ∀ μ, 0 ≤ ‖a μ‖ * (t * A) ^ additiveFastDegree μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg (mul_nonneg ht0 hA) _)
  have hmaj : Summable (fun μ : Fin n → ℕ => t * (‖a μ‖ * A ^ additiveFastDegree μ)) :=
    hsum.mul_left t
  have hs := hmaj.of_nonneg_of_le hnonneg hterm
  refine ⟨hs, ?_⟩
  have hle := hs.tsum_le_tsum hterm hmaj
  rwa [tsum_mul_left] at hle

/-- The field derivative composed along the output graph has zero constant term. -/
private theorem fastChartDerivComposition_zero
    (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) :
    mixedStateComposition S (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
      (fun κ => (Φ.chart N M hN hM).graph κ x) 0 = 0 := by
  let χ := Φ.chart N M hN hM
  have hleft : mixedChartLeftCharge S (0 : MixedFastIndex S) < N := by
    have hzero : mixedChartLeftCharge S (0 : MixedFastIndex S) = 0 := by
      simp only [mixedChartLeftCharge, mixedLeftCost, Pi.zero_apply, Nat.cast_zero, mul_zero,
        Finset.sum_const_zero]
    rw [hzero]
    exact_mod_cast (Nat.succ_le_iff.mp hN)
  have himb : mixedChartImbalance S (0 : MixedFastIndex S) = 0 := by
    simp only [mixedChartImbalance, mixedChartLeftCharge, mixedChartRightCharge, mixedLeftCost,
      mixedRightCost, Pi.zero_apply, Nat.cast_zero, mul_zero, Finset.sum_const_zero, sub_self]
  have hout := χ.beta_output 0 x hx hleft himb
  rw [← hout]
  exact χ.beta_support 0 x (Or.inr (Or.inr rfl))

set_option maxHeartbeats 8000000 in
/-- Below one lattice step, the graph derivative minus beta stays under half a lattice step. -/
private theorem fastLinearLog_scale_sum_le (h : S.damped = true)
    (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (htω : t * (S.field.bound * (2 / S.stateRadius) *
        (1 - 8 * Φ.amplitude / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) *
        (4 / 3) + 1 / 4) ≤ (fastOmega S : ℝ) / 2) :
    Summable (fun μ : MixedFastIndex S =>
        ‖mixedStateComposition S (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
            (fun κ => (Φ.chart N M hN hM).graph κ x) μ -
          (Φ.chart N M hN hM).beta μ x‖ *
          (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) ∧
      (∑' μ, ‖mixedStateComposition S (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
            (fun κ => (Φ.chart N M hN hM).graph κ x) μ -
          (Φ.chart N M hN hM).beta μ x‖ *
          (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) <
        (fastOmega S : ℝ) / 2 := by
  let χ := Φ.chart N M hN hM
  let A0 : ℝ := 4 * Φ.amplitude
  have hA0 : 0 ≤ A0 := mul_nonneg (by norm_num) Φ.amplitude_positive.le
  let C : ℝ := S.field.bound * (2 / S.stateRadius) *
    (1 - 8 * Φ.amplitude / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) * (4 / 3)
  let comp : MixedFastIndex S → ℂ :=
    fun μ => mixedStateComposition S (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
      (fun κ => χ.graph κ x) μ
  let beta : MixedFastIndex S → ℂ := fun μ => χ.beta μ x
  have hcomp0 : comp 0 = 0 := by
    simpa [comp, χ] using fastChartDerivComposition_zero Φ hN hM x hx
  have hbeta0 : beta 0 = 0 := by
    simpa [beta, χ] using χ.beta_support 0 x (Or.inr (Or.inr rfl))
  have hcompLarge := fastChartDerivComposition_sum_le h Φ hN hM x hx
  have hbetaLarge := fastBeta_sum_le Φ hN hM x hx
  have hcompS := fastWeighted_vanishConst_scale_le comp hA0 ht0.le ht1 hcomp0
    (by simpa [comp, χ, A0] using hcompLarge.1)
  have hbetaS := fastWeighted_vanishConst_scale_le beta hA0 ht0.le ht1 hbeta0
    (by simpa [beta, χ, A0] using hbetaLarge.1)
  have hcompLe : (∑' μ, ‖comp μ‖ * (t * A0) ^ additiveFastDegree μ) ≤ t * C := by
    have hlarge : (∑' μ, ‖comp μ‖ * A0 ^ additiveFastDegree μ) ≤ C := by
      simpa [comp, χ, A0, C] using hcompLarge.2
    exact hcompS.2.trans (mul_le_mul_of_nonneg_left hlarge ht0.le)
  have hbetaLe : (∑' μ, ‖beta μ‖ * (t * A0) ^ additiveFastDegree μ) < t * (1 / 4) := by
    have hlarge : (∑' μ, ‖beta μ‖ * A0 ^ additiveFastDegree μ) < 1 / 4 := by
      simpa [beta, χ, A0] using hbetaLarge.2
    exact (hbetaS.2.trans_lt (mul_lt_mul_of_pos_left hlarge ht0))
  let term : MixedFastIndex S → ℝ :=
    fun μ => ‖comp μ - beta μ‖ * (t * A0) ^ additiveFastDegree μ
  have hpiece : ∀ μ, term μ ≤ ‖comp μ‖ * (t * A0) ^ additiveFastDegree μ +
      ‖beta μ‖ * (t * A0) ^ additiveFastDegree μ := by
    intro μ
    calc
      term μ ≤ (‖comp μ‖ + ‖beta μ‖) * (t * A0) ^ additiveFastDegree μ := by
        unfold term
        exact mul_le_mul_of_nonneg_right (norm_sub_le _ _)
          (pow_nonneg (mul_nonneg ht0.le hA0) _)
      _ = ‖comp μ‖ * (t * A0) ^ additiveFastDegree μ +
          ‖beta μ‖ * (t * A0) ^ additiveFastDegree μ := by ring
  have hnonneg : ∀ μ, 0 ≤ term μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg (mul_nonneg ht0.le hA0) _)
  have hsumAdd := hcompS.1.add hbetaS.1
  have hsum := hsumAdd.of_nonneg_of_le hnonneg hpiece
  refine ⟨by simpa [term, comp, beta, χ, A0] using hsum, ?_⟩
  have hle := hsum.tsum_le_tsum hpiece hsumAdd
  have hadd := hcompS.1.tsum_add hbetaS.1
  have hbound : (∑' μ, term μ) ≤
      (∑' μ, ‖comp μ‖ * (t * A0) ^ additiveFastDegree μ) +
        (∑' μ, ‖beta μ‖ * (t * A0) ^ additiveFastDegree μ) := by
    have hle' := hle
    rwa [hadd] at hle'
  have hsumLt : (∑' μ, term μ) < t * C + t * (1 / 4) := by
    exact hbound.trans_lt (add_lt_add_of_le_of_lt hcompLe hbetaLe)
  have hpack : t * C + t * (1 / 4) = t * (C + 1 / 4) := by ring
  have hgoal : t * (C + 1 / 4) ≤ (fastOmega S : ℝ) / 2 := by
    simpa [C] using htω
  have htsum : (∑' μ, term μ) < (fastOmega S : ℝ) / 2 :=
    hsumLt.trans_le (hpack.symm ▸ hgoal)
  simpa [term, comp, beta, χ, A0] using htsum

/-- A nonnegative series summed at a large weight remains summable at every smaller weight. -/
private theorem fastNonneg_scale_mono {n : ℕ} (f : (Fin n → ℕ) → ℝ)
    {A : ℝ} (hA : 0 ≤ A) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hf : ∀ μ, 0 ≤ f μ)
    (hsum : Summable (fun μ : Fin n → ℕ => f μ * A ^ additiveFastDegree μ)) :
    Summable (fun μ : Fin n → ℕ => f μ * (t * A) ^ additiveFastDegree μ) ∧
      (∑' μ, f μ * (t * A) ^ additiveFastDegree μ) ≤
        ∑' μ, f μ * A ^ additiveFastDegree μ := by
  have hterm : ∀ μ, f μ * (t * A) ^ additiveFastDegree μ ≤ f μ * A ^ additiveFastDegree μ := by
    intro μ
    have hpow : t ^ additiveFastDegree μ ≤ 1 := pow_le_one₀ ht0 ht1
    calc
      f μ * (t * A) ^ additiveFastDegree μ =
          f μ * (t ^ additiveFastDegree μ * A ^ additiveFastDegree μ) := by rw [mul_pow]
      _ ≤ f μ * (1 * A ^ additiveFastDegree μ) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (pow_nonneg hA _)) (hf μ)
      _ = f μ * A ^ additiveFastDegree μ := by ring
  have hnonneg : ∀ μ, 0 ≤ f μ * (t * A) ^ additiveFastDegree μ :=
    fun μ => mul_nonneg (hf μ) (pow_nonneg (mul_nonneg ht0 hA) _)
  have hs := hsum.of_nonneg_of_le hnonneg hterm
  exact ⟨hs, hs.tsum_le_tsum hterm hsum⟩

/-- The joint-window fiber sum does not grow when the weight shrinks. -/
private theorem fastFiberOne_window_scale_sum_le (hS : S.damped = true)
    (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Summable (fun μ : MixedFastIndex S =>
        (if mixedChartLeftCharge S μ < N ∧ mixedChartRightCharge S μ < N then
          ‖(Φ.chart N M hN hM).fiber 1 μ x‖ else 0) *
          (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) ∧
      (∑' μ, (if mixedChartLeftCharge S μ < N ∧ mixedChartRightCharge S μ < N then
          ‖(Φ.chart N M hN hM).fiber 1 μ x‖ else 0) *
          (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) ≤
        (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
  classical
  let A0 : ℝ := 4 * Φ.amplitude
  have hA0 : 0 ≤ A0 := mul_nonneg (by norm_num) Φ.amplitude_positive.le
  let f : MixedFastIndex S → ℝ := fun μ =>
    if mixedChartLeftCharge S μ < N ∧ mixedChartRightCharge S μ < N then
      ‖(Φ.chart N M hN hM).fiber 1 μ x‖ else 0
  have hf : ∀ μ, 0 ≤ f μ := by
    intro μ
    by_cases hμ : mixedChartLeftCharge S μ < N ∧ mixedChartRightCharge S μ < N
    · simp only [f, if_pos hμ, norm_nonneg]
    · simp only [f, if_neg hμ, le_rfl]
  have hlarge := fastFiberOne_window_sum_le hS Φ hN hM x hx
  have hscale := fastNonneg_scale_mono f hA0 ht0 ht1 hf
    (by simpa [f, A0] using hlarge.1)
  refine ⟨by simpa [f, A0] using hscale.1, ?_⟩
  have hle : (∑' μ, f μ * (t * A0) ^ additiveFastDegree μ) ≤
      ∑' μ, f μ * A0 ^ additiveFastDegree μ := hscale.2
  have hbig : (∑' μ, f μ * A0 ^ additiveFastDegree μ) ≤
      (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
    simpa [f, A0] using hlarge.2
  exact (hle.trans hbig)

/-- Two fast polynomials of one degree agree when their coefficients agree up to that degree. -/
private theorem fastFinitePoly_congr_deg {n N : ℕ} {a b : (Fin n → ℕ) → ℂ}
    (hab : ∀ κ, additiveFastDegree κ ≤ N → a κ = b κ) :
    finiteFastPolynomial N a = finiteFastPolynomial N b := by
  unfold finiteFastPolynomial
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [hab _ (Finset.mem_filter.mp hκ).2]

/-- A coefficient product depends on the right factor only up to the output degree. -/
private theorem fastCoefficientProduct_congr_right {n : ℕ} (a b c : (Fin n → ℕ) → ℂ)
    (μ : Fin n → ℕ) (hbc : ∀ κ, additiveFastDegree κ ≤ additiveFastDegree μ → b κ = c κ) :
    mixedCoefficientProduct a b μ = mixedCoefficientProduct a c μ := by
  unfold mixedCoefficientProduct
  rw [fastFinitePoly_congr_deg hbc]

/-- The indices of degree at most `K` form a finite set. -/
private theorem fastDegreeBall_finite {n : ℕ} (K : ℕ) :
    {μ : Fin n → ℕ | additiveFastDegree μ ≤ K}.Finite := by
  have hsub : {μ : Fin n → ℕ | additiveFastDegree μ ≤ K} ⊆
      {μ : Fin n → ℕ | ∀ i, μ i ≤ K} := by
    intro μ hμ i
    have hi : μ i ≤ ∑ j, μ j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)
    have hdeg : ∑ j, μ j ≤ K := by simpa [additiveFastDegree] using hμ
    exact hi.trans hdeg
  exact (fastIndexBox_finite (fun _ => K)).subset hsub

set_option maxHeartbeats 8000000 in
/-- Off the joint window, the linear fiber is at most the window sum. -/
private theorem fastFiberOne_offWindow_sum_le (hS : S.damped = true)
    (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (htω : t * (S.field.bound * (2 / S.stateRadius) *
        (1 - 8 * Φ.amplitude / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) *
        (4 / 3) + 1 / 4) ≤ (fastOmega S : ℝ) / 2) :
    Summable (fun μ : MixedFastIndex S =>
        (if mixedChartLeftCharge S μ < N ∧ ¬ mixedChartRightCharge S μ < N then
          ‖(Φ.chart N M hN hM).fiber 1 μ x‖ else 0) *
          (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) ∧
      (∑' μ, (if mixedChartLeftCharge S μ < N ∧ ¬ mixedChartRightCharge S μ < N then
          ‖(Φ.chart N M hN hM).fiber 1 μ x‖ else 0) *
          (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) ≤
        (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
  classical
  let χ := Φ.chart N M hN hM
  let A : ℝ := t * (4 * Φ.amplitude)
  have hA : 0 ≤ A := mul_nonneg ht0.le (mul_nonneg (by norm_num) Φ.amplitude_positive.le)
  have hω : (0 : ℝ) < fastOmega S := fastOmega_pos S
  let H : MixedFastIndex S → ℂ := fun μ =>
    mixedStateComposition S (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
      (fun κ => χ.graph κ x) μ - χ.beta μ x
  let f : MixedFastIndex S → ℂ := fun μ => χ.fiber 1 μ x
  let off : MixedFastIndex S → Prop := fun μ =>
    mixedChartLeftCharge S μ < N ∧ ¬ mixedChartRightCharge S μ < N
  let win : MixedFastIndex S → Prop := fun μ =>
    mixedChartLeftCharge S μ < N ∧ mixedChartRightCharge S μ < N
  let offTerm : MixedFastIndex S → ℝ := fun μ =>
    (if off μ then ‖f μ‖ else 0) * A ^ additiveFastDegree μ
  let winTerm : MixedFastIndex S → ℝ := fun μ =>
    (if win μ then ‖f μ‖ else 0) * A ^ additiveFastDegree μ
  have hlog := fastLinearLog_scale_sum_le hS Φ hN hM x hx ht0 ht1 htω
  have hwin := fastFiberOne_window_scale_sum_le hS Φ hN hM x hx ht0.le ht1
  let B : ℝ := ∑' μ, ‖H μ‖ * A ^ additiveFastDegree μ
  have hBsum : Summable (fun μ => ‖H μ‖ * A ^ additiveFastDegree μ) := by
    simpa [H, χ, A] using hlog.1
  have hB : B < (fastOmega S : ℝ) / 2 := by
    simpa [B, H, χ, A] using hlog.2
  have hB0 : 0 ≤ B := tsum_nonneg fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
  let W : ℝ := ∑' μ, winTerm μ
  have hWsum : Summable winTerm := by
    simpa [winTerm, win, f, χ, A] using hwin.1
  have hW : W ≤ (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
    simpa [W, winTerm, win, f, χ, A] using hwin.2
  have hρ : B * (fastOmega S : ℝ)⁻¹ < 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_right hB (inv_pos.mpr hω)
    have hhalf : (fastOmega S : ℝ) / 2 * (fastOmega S : ℝ)⁻¹ = 1 / 2 := by field_simp
    rwa [hhalf] at hmul
  have hρ0 : 0 ≤ B * (fastOmega S : ℝ)⁻¹ := mul_nonneg hB0 (inv_nonneg.mpr hω.le)
  have htrunc : ∀ K : ℕ,
      ∑ μ ∈ ((fastDegreeBall_finite K).toFinset.filter off),
        ‖f μ‖ * A ^ additiveFastDegree μ ≤
        (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
    intro K
    let ball : Finset (MixedFastIndex S) := (fastDegreeBall_finite K).toFinset
    let sK := ball.filter off
    let fK : MixedFastIndex S → ℂ := fun μ =>
      if additiveFastDegree μ ≤ K then f μ else 0
    have hsumfK : Summable (fun μ => ‖fK μ‖ * A ^ additiveFastDegree μ) :=
      summable_of_ne_finset_zero (s := ball) fun μ hμ => by
        have hdeg : ¬ additiveFastDegree μ ≤ K := by
          intro hle
          apply hμ
          exact (fastDegreeBall_finite K).mem_toFinset.mpr hle
        simp only [fK]
        rw [ite_eq_right hdeg]
        simp
    let sumF : ℝ := ∑' μ, ‖fK μ‖ * A ^ additiveFastDegree μ
    have hsumFeq : sumF = ∑ μ ∈ ball, ‖fK μ‖ * A ^ additiveFastDegree μ :=
      (hasSum_sum_of_ne_finset_zero (s := ball) fun μ hμ => by
        have hdeg : ¬ additiveFastDegree μ ≤ K := by
          intro hle
          apply hμ
          exact (fastDegreeBall_finite K).mem_toFinset.mpr hle
        simp only [fK]
        rw [ite_eq_right hdeg]
        simp).tsum_eq
    let gK : MixedFastIndex S → ℝ := fun μ =>
      if off μ ∧ additiveFastDegree μ ≤ K then ‖f μ‖ * A ^ additiveFastDegree μ else 0
    have hsumgK : Summable gK :=
      summable_of_ne_finset_zero (s := sK) fun μ hμ => by
        have hnot : ¬ (off μ ∧ additiveFastDegree μ ≤ K) := by
          intro h
          apply hμ
          refine Finset.mem_filter.mpr ⟨(fastDegreeBall_finite K).mem_toFinset.mpr h.2, h.1⟩
        unfold gK
        rw [ite_eq_right hnot]
    have hgKeq : (∑' μ, gK μ) = ∑ μ ∈ sK, ‖f μ‖ * A ^ additiveFastDegree μ := by
      have hhas : HasSum gK (∑ μ ∈ sK, gK μ) :=
        hasSum_sum_of_ne_finset_zero (s := sK) fun μ hμ => by
          have hnot : ¬ (off μ ∧ additiveFastDegree μ ≤ K) := by
            intro h
            apply hμ
            refine Finset.mem_filter.mpr ⟨(fastDegreeBall_finite K).mem_toFinset.mpr h.2, h.1⟩
          unfold gK
          rw [ite_eq_right hnot]
      have hfun : (fun μ => if off μ ∧ additiveFastDegree μ ≤ K then
          ‖f μ‖ * A ^ additiveFastDegree μ else 0) = gK := rfl
      have hsum_eq : ∑ μ ∈ sK, gK μ = ∑ μ ∈ sK, ‖f μ‖ * A ^ additiveFastDegree μ := by
        refine Finset.sum_congr rfl fun μ hμ => ?_
        have hmem := Finset.mem_filter.mp hμ
        have hdeg : additiveFastDegree μ ≤ K := (fastDegreeBall_finite K).mem_toFinset.mp hmem.1
        simp only [gK, hmem.2, hdeg, and_self, ite_true]
      rw [← hsum_eq]
      exact hhas.tsum_eq
    have hpoint : ∀ μ, ‖fK μ‖ * A ^ additiveFastDegree μ ≤ winTerm μ + gK μ := by
      intro μ
      by_cases hdeg : additiveFastDegree μ ≤ K
      · have hfK : fK μ = f μ := by
          simp only [fK]
          rw [ite_eq_left hdeg]
        rw [hfK]
        by_cases hleft : mixedChartLeftCharge S μ < N
        · by_cases hright : mixedChartRightCharge S μ < N
          · have hwinμ : win μ := ⟨hleft, hright⟩
            have hnotoff : ¬ (off μ ∧ additiveFastDegree μ ≤ K) := fun h => h.1.2 hright
            have hwinEq : winTerm μ = ‖f μ‖ * A ^ additiveFastDegree μ := by
              simp only [winTerm, win]
              rw [ite_eq_left hwinμ]
            have hg0 : gK μ = 0 := by
              simp only [gK]
              rw [ite_eq_right hnotoff]
            rw [hwinEq, hg0, add_zero]
          · have hoffμ : off μ := ⟨hleft, hright⟩
            have hnotwin : ¬ win μ := fun h => hright h.2
            have hwin0 : winTerm μ = 0 := by
              unfold winTerm win
              rw [ite_eq_right hnotwin, zero_mul]
            have hgEq : gK μ = ‖f μ‖ * A ^ additiveFastDegree μ := by
              simp only [gK]
              rw [ite_eq_left ⟨hoffμ, hdeg⟩]
            rw [hwin0, hgEq, zero_add]
        · have hf0 : f μ = 0 := χ.fiber_support 1 μ x hleft
          have hnotwin : ¬ win μ := fun h => hleft h.1
          have hnotoff : ¬ (off μ ∧ additiveFastDegree μ ≤ K) := fun h => hleft h.1.1
          have hwin0 : winTerm μ = 0 := by
            unfold winTerm win
            rw [ite_eq_right hnotwin, zero_mul]
          have hg0 : gK μ = 0 := by
            simp only [gK]
            rw [ite_eq_right hnotoff]
          rw [hf0, hwin0, hg0, norm_zero, zero_mul, add_zero]
      · have hfK0 : fK μ = 0 := by
          simp only [fK]
          rw [ite_eq_right hdeg]
        have hnotoff : ¬ (off μ ∧ additiveFastDegree μ ≤ K) := fun h => hdeg h.2
        have hg0 : gK μ = 0 := by
          simp only [gK]
          rw [ite_eq_right hnotoff]
        have hnn : 0 ≤ winTerm μ := by
          simp only [winTerm]
          by_cases hw : win μ
          · rw [ite_eq_left hw]
            exact mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
          · rw [ite_eq_right hw, zero_mul]
        rw [hfK0, hg0, norm_zero, zero_mul, add_zero]
        exact hnn
    have hsplit : sumF ≤ W + ∑ μ ∈ sK, ‖f μ‖ * A ^ additiveFastDegree μ := by
      have hadd := hWsum.add hsumgK
      have hle := hsumfK.tsum_le_tsum hpoint hadd
      rw [hWsum.tsum_add hsumgK, hgKeq] at hle
      simpa [sumF, W] using hle
    have hprod := fastCoefficientProduct_sum_le H fK hA hBsum hsumfK
    have hSK : ∑ μ ∈ sK, ‖f μ‖ * A ^ additiveFastDegree μ ≤
        (B * sumF) * (fastOmega S : ℝ)⁻¹ := by
      have hpt : ∀ μ ∈ sK, ‖f μ‖ * A ^ additiveFastDegree μ ≤
          (‖mixedCoefficientProduct H fK μ‖ * A ^ additiveFastDegree μ) *
            (fastOmega S : ℝ)⁻¹ := by
        intro μ hμ
        have hmem := Finset.mem_filter.mp hμ
        have hdeg : additiveFastDegree μ ≤ K := (fastDegreeBall_finite K).mem_toFinset.mp hmem.1
        have hleft : mixedChartLeftCharge S μ < N := hmem.2.1
        have hright : ¬ mixedChartRightCharge S μ < N := hmem.2.2
        have himb : mixedChartImbalance S μ ≠ 0 := by
          intro hz
          have hge : N ≤ mixedChartRightCharge S μ := not_lt.mp hright
          have heq : mixedChartRightCharge S μ = mixedChartLeftCharge S μ := by
            have hsub0 : mixedChartRightCharge S μ - mixedChartLeftCharge S μ = 0 := by
              simpa [mixedChartImbalance] using hz
            exact sub_eq_zero.mp hsub0
          have hbad : N ≤ mixedChartLeftCharge S μ := heq ▸ hge
          exact not_lt_of_ge hbad hleft
        have hnorm := fastFiberOne_offBalance_norm_le Φ hN hM x hx μ hleft himb
        have hagree : ∀ κ, additiveFastDegree κ ≤ additiveFastDegree μ → f κ = fK κ := by
          intro κ hκ
          have hle : additiveFastDegree κ ≤ K := hκ.trans hdeg
          simp only [fK]
          rw [ite_eq_left hle]
        have hsame : mixedCoefficientProduct H f μ = mixedCoefficientProduct H fK μ :=
          fastCoefficientProduct_congr_right H f fK μ hagree
        have hprod_le : ‖f μ‖ ≤ ‖mixedCoefficientProduct H fK μ‖ * (fastOmega S : ℝ)⁻¹ := by
          simpa [H, f, χ, hsame] using hnorm
        calc
          ‖f μ‖ * A ^ additiveFastDegree μ ≤
              (‖mixedCoefficientProduct H fK μ‖ * (fastOmega S : ℝ)⁻¹) *
                A ^ additiveFastDegree μ :=
            mul_le_mul_of_nonneg_right hprod_le (pow_nonneg hA _)
          _ = (‖mixedCoefficientProduct H fK μ‖ * A ^ additiveFastDegree μ) *
                (fastOmega S : ℝ)⁻¹ := by ring
      calc
        ∑ μ ∈ sK, ‖f μ‖ * A ^ additiveFastDegree μ ≤
            ∑ μ ∈ sK, (‖mixedCoefficientProduct H fK μ‖ * A ^ additiveFastDegree μ) *
              (fastOmega S : ℝ)⁻¹ := Finset.sum_le_sum hpt
        _ = (∑ μ ∈ sK, ‖mixedCoefficientProduct H fK μ‖ * A ^ additiveFastDegree μ) *
              (fastOmega S : ℝ)⁻¹ := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑' μ, ‖mixedCoefficientProduct H fK μ‖ * A ^ additiveFastDegree μ) *
              (fastOmega S : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (hprod.1.sum_le_tsum sK fun μ _ =>
              mul_nonneg (norm_nonneg _) (pow_nonneg hA _))
            (inv_nonneg.mpr hω.le)
        _ ≤ (B * sumF) * (fastOmega S : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hω.le)
          have hclosed : (∑' μ, ‖mixedCoefficientProduct H fK μ‖ * A ^ additiveFastDegree μ) ≤
              B * sumF := by
            simpa [B, sumF] using hprod.2
          exact hclosed
    have hrec : ∑ μ ∈ sK, ‖f μ‖ * A ^ additiveFastDegree μ ≤
        (B * (fastOmega S : ℝ)⁻¹) * (W + ∑ μ ∈ sK, ‖f μ‖ * A ^ additiveFastDegree μ) := by
      have hSK' := hSK
      have hmul : (B * sumF) * (fastOmega S : ℝ)⁻¹ =
          (B * (fastOmega S : ℝ)⁻¹) * sumF := by ring
      rw [hmul] at hSK'
      exact hSK'.trans (mul_le_mul_of_nonneg_left hsplit hρ0)
    set Sfix : ℝ := ∑ μ ∈ sK, ‖f μ‖ * A ^ additiveFastDegree μ
    have hfac : Sfix * (1 - B * (fastOmega S : ℝ)⁻¹) ≤
        (B * (fastOmega S : ℝ)⁻¹) * W := by
      have hlin : Sfix ≤ (B * (fastOmega S : ℝ)⁻¹) * W +
          (B * (fastOmega S : ℝ)⁻¹) * Sfix := by
        simpa [Sfix, mul_add] using hrec
      linarith
    have hpos : 0 < 1 - B * (fastOmega S : ℝ)⁻¹ := by linarith [hρ]
    have hdiv : Sfix ≤ ((B * (fastOmega S : ℝ)⁻¹) * W) / (1 - B * (fastOmega S : ℝ)⁻¹) :=
      (le_div_iff₀ hpos).mpr hfac
    have hratio : (B * (fastOmega S : ℝ)⁻¹) / (1 - B * (fastOmega S : ℝ)⁻¹) ≤ 1 := by
      have hlt : B * (fastOmega S : ℝ)⁻¹ < 1 - B * (fastOmega S : ℝ)⁻¹ := by linarith [hρ]
      rw [div_le_one hpos]
      exact le_of_lt hlt
    have hrew : ((B * (fastOmega S : ℝ)⁻¹) * W) / (1 - B * (fastOmega S : ℝ)⁻¹) =
        ((B * (fastOmega S : ℝ)⁻¹) / (1 - B * (fastOmega S : ℝ)⁻¹)) * W := by
      field_simp
    have hW0 : 0 ≤ W := tsum_nonneg fun μ => by
      simp only [winTerm]
      by_cases hμ : win μ
      · rw [ite_eq_left hμ]
        exact mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
      · rw [ite_eq_right hμ, zero_mul]
    have hsmall : ((B * (fastOmega S : ℝ)⁻¹) * W) / (1 - B * (fastOmega S : ℝ)⁻¹) ≤ W := by
      rw [hrew]
      exact (mul_le_mul_of_nonneg_right hratio hW0).trans_eq (by ring)
    exact hdiv.trans (hsmall.trans hW)
  have hoffTerm_nn : ∀ μ, 0 ≤ offTerm μ := by
    intro μ
    unfold offTerm
    by_cases hμ : off μ
    · rw [ite_eq_left hμ]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
    · rw [ite_eq_right hμ, zero_mul]
  have hpartial : ∀ s : Finset (MixedFastIndex S), ∑ μ ∈ s, offTerm μ ≤
      (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
    intro s
    let K := s.sup (fun μ => additiveFastDegree μ)
    let ball : Finset (MixedFastIndex S) := (fastDegreeBall_finite K).toFinset
    let sK := ball.filter off
    have hsub : s.filter off ⊆ sK := by
      intro μ hμ
      have hmem := Finset.mem_filter.mp hμ
      refine Finset.mem_filter.mpr ⟨?_, hmem.2⟩
      exact (fastDegreeBall_finite K).mem_toFinset.mpr
        (Finset.le_sup (f := fun ν => additiveFastDegree ν) hmem.1)
    have hnonneg : ∀ μ ∈ sK, μ ∉ s.filter off → 0 ≤ ‖f μ‖ * A ^ additiveFastDegree μ :=
      fun μ _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hA _)
    have hsum_eq : ∑ μ ∈ s, offTerm μ =
        ∑ μ ∈ s.filter off, ‖f μ‖ * A ^ additiveFastDegree μ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ _ => ?_
      unfold offTerm off
      simp only [ite_mul, zero_mul]
    rw [hsum_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg).trans (htrunc K)
  refine ⟨by simpa [offTerm, off, f, χ, A] using summable_of_sum_le hoffTerm_nn hpartial,
    by simpa [offTerm, off, f, χ, A] using Real.tsum_le_of_sum_le hoffTerm_nn hpartial⟩

set_option maxHeartbeats 8000000 in
/-- The linear fiber at the contracted weight is at most twice the window sum. -/
private theorem fastFiberOne_sum_le (hS : S.damped = true)
    (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (htω : t * (S.field.bound * (2 / S.stateRadius) *
        (1 - 8 * Φ.amplitude / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) *
        (4 / 3) + 1 / 4) ≤ (fastOmega S : ℝ) / 2) :
    Summable (fun μ : MixedFastIndex S =>
        ‖(Φ.chart N M hN hM).fiber 1 μ x‖ *
          (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) ∧
      (∑' μ, ‖(Φ.chart N M hN hM).fiber 1 μ x‖ *
          (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) ≤
        2 * (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
  classical
  let χ := Φ.chart N M hN hM
  let A : ℝ := t * (4 * Φ.amplitude)
  let f : MixedFastIndex S → ℂ := fun μ => χ.fiber 1 μ x
  let term : MixedFastIndex S → ℝ := fun μ => ‖f μ‖ * A ^ additiveFastDegree μ
  let winTerm : MixedFastIndex S → ℝ := fun μ =>
    (if mixedChartLeftCharge S μ < N ∧ mixedChartRightCharge S μ < N then ‖f μ‖ else 0) *
      A ^ additiveFastDegree μ
  let offTerm : MixedFastIndex S → ℝ := fun μ =>
    (if mixedChartLeftCharge S μ < N ∧ ¬ mixedChartRightCharge S μ < N then ‖f μ‖ else 0) *
      A ^ additiveFastDegree μ
  have hwin := fastFiberOne_window_scale_sum_le hS Φ hN hM x hx ht0.le ht1
  have hoff := fastFiberOne_offWindow_sum_le hS Φ hN hM x hx ht0 ht1 htω
  have hWsum : Summable winTerm := by
    simpa [winTerm, f, χ, A] using hwin.1
  have hOsum : Summable offTerm := by
    simpa [offTerm, f, χ, A] using hoff.1
  have hWle : (∑' μ, winTerm μ) ≤ (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
    simpa [winTerm, f, χ, A] using hwin.2
  have hOle : (∑' μ, offTerm μ) ≤ (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
    simpa [offTerm, f, χ, A] using hoff.2
  have hpoint : ∀ μ, winTerm μ + offTerm μ = term μ := by
    intro μ
    by_cases hleft : mixedChartLeftCharge S μ < N
    · by_cases hright : mixedChartRightCharge S μ < N
      · have hnotoff :
            ¬ (mixedChartLeftCharge S μ < N ∧ ¬ mixedChartRightCharge S μ < N) :=
          fun h => h.2 hright
        unfold term winTerm offTerm
        rw [ite_eq_left ⟨hleft, hright⟩, ite_eq_right hnotoff, zero_mul, add_zero]
      · have hnotwin :
            ¬ (mixedChartLeftCharge S μ < N ∧ mixedChartRightCharge S μ < N) :=
          fun h => hright h.2
        have hoffμ : mixedChartLeftCharge S μ < N ∧ ¬ mixedChartRightCharge S μ < N :=
          ⟨hleft, hright⟩
        unfold term winTerm offTerm
        rw [ite_eq_right hnotwin, ite_eq_left hoffμ, zero_mul, zero_add]
    · have hz : f μ = 0 := by
        simpa [f, χ] using χ.fiber_support 1 μ x hleft
      have hnotwin : ¬ (mixedChartLeftCharge S μ < N ∧ mixedChartRightCharge S μ < N) :=
        fun h => hleft h.1
      have hnotoff :
          ¬ (mixedChartLeftCharge S μ < N ∧ ¬ mixedChartRightCharge S μ < N) :=
        fun h => hleft h.1
      unfold term winTerm offTerm
      rw [hz, ite_eq_right hnotwin, ite_eq_right hnotoff, norm_zero]
      simp only [zero_mul, zero_add]
  have hterm : Summable term :=
    (summable_congr hpoint).mp (hWsum.add hOsum)
  have hle : (∑' μ, term μ) ≤ 2 * (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
    calc
      (∑' μ, term μ) = ∑' μ, (winTerm μ + offTerm μ) :=
        tsum_congr fun μ => (hpoint μ).symm
      _ = (∑' μ, winTerm μ) + ∑' μ, offTerm μ := hWsum.tsum_add hOsum
      _ ≤ (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ +
          (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := add_le_add hWle hOle
      _ = 2 * (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by ring
  refine ⟨by simpa [term, f, χ, A] using hterm,
    by simpa [term, f, χ, A] using hle⟩

set_option maxHeartbeats 8000000 in
/-- The output layer of the linear fiber is at most twice the window sum. -/
private theorem fastLayerEval_fiberOne_le (hS : S.damped = true)
    (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (htω : t * (S.field.bound * (2 / S.stateRadius) *
        (1 - 8 * Φ.amplitude / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) *
        (4 / 3) + 1 / 4) ≤ (fastOmega S : ℝ) / 2)
    (amp : ComplexSpace (S.left.count + S.right.count))
    (hamp : ∀ i, ‖amp i‖ ≤ t * (4 * Φ.amplitude)) (Dv : ℂ) (hDv : ‖Dv‖ ≤ 1) :
    ‖fastLayerEval S false (fun μ => (Φ.chart N M hN hM).fiber 1 μ x) amp Dv‖ ≤
      2 * (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
  let χ := Φ.chart N M hN hM
  have hA : 0 ≤ t * (4 * Φ.amplitude) :=
    mul_nonneg ht0.le (mul_nonneg (by norm_num) Φ.amplitude_positive.le)
  have hfiber := fastFiberOne_sum_le hS Φ hN hM x hx ht0 ht1 htω
  have hterm : ∀ μ,
      ‖χ.fiber 1 μ x * fastMonomial amp μ * Dv ^ fastDampingSteps S false μ‖ ≤
        ‖χ.fiber 1 μ x‖ * (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ := by
    intro μ
    have hm := norm_fastMonomial_le_of_le amp μ hamp
    have hpow : ‖Dv ^ fastDampingSteps S false μ‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hDv
    rw [norm_mul, norm_mul]
    have hprod : ‖χ.fiber 1 μ x‖ * ‖fastMonomial amp μ‖ ≤
        ‖χ.fiber 1 μ x‖ * (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ :=
      mul_le_mul_of_nonneg_left hm (norm_nonneg _)
    have hbound := mul_le_mul hprod hpow (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (pow_nonneg hA _))
    simpa [mul_one] using hbound
  have hsum : Summable (fun μ =>
      ‖χ.fiber 1 μ x‖ * (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) := by
    simpa [χ] using hfiber.1
  have hle : (∑' μ, ‖χ.fiber 1 μ x‖ * (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) ≤
      2 * (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
    simpa [χ] using hfiber.2
  unfold fastLayerEval
  exact (tsum_of_norm_bounded hsum.hasSum hterm).trans hle

set_option maxHeartbeats 8000000 in
/-- Scalar Taylor coefficients of the linear fiber are at most twice the window sum over `R ^ j`. -/
private theorem fastFiberOne_taylor_sum_le (hS : S.damped = true)
    (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (c : ℂ) (η : ComplexSpace S.ordinaryDimension) {R : ℝ} (hR : 0 < R)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ R →
      ((c, z, η) : MixedChartParameter S) ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (htω : t * (S.field.bound * (2 / S.stateRadius) *
        (1 - 8 * Φ.amplitude / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) *
        (4 / 3) + 1 / 4) ≤ (fastOmega S : ℝ) / 2) (j : ℕ) :
    Summable (fun μ : MixedFastIndex S =>
        ‖iteratedDeriv j (fun z : ℂ => (Φ.chart N M hN hM).fiber 1 μ (c, z, η)) 0 /
            (j.factorial : ℂ)‖ * (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) ∧
      (∑' μ, ‖iteratedDeriv j
            (fun z : ℂ => (Φ.chart N M hN hM).fiber 1 μ (c, z, η)) 0 /
          (j.factorial : ℂ)‖ * (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) ≤
        2 * (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ / R ^ j := by
  classical
  let χ := Φ.chart N M hN hM
  let A : ℝ := t * (4 * Φ.amplitude)
  have hA : 0 < A := mul_pos ht0 (mul_pos (by norm_num) Φ.amplitude_positive)
  let bound : ℝ := 2 * (2 - Real.exp (1 / 16) * (4 / 3))⁻¹
  let unit : MixedFastIndex S → ℂ → ℂ :=
    fun μ z => χ.fiber 1 μ ((c, z, η) : MixedChartParameter S)
  let term : MixedFastIndex S → ℝ := fun μ =>
    ‖iteratedDeriv j (unit μ) 0 / (j.factorial : ℂ)‖ * A ^ additiveFastDegree μ
  have hterm0 : ∀ μ, 0 ≤ term μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _)
  have hslice : ∀ (z : ℂ) (μ : MixedFastIndex S), ‖z‖ ≤ R →
      AnalyticAt ℂ (fun w : ℂ => χ.fiber 1 μ ((c, w, η) : MixedChartParameter S)) z := by
    intro z μ hz
    have hpair : AnalyticAt ℂ (fun p : ℂ × ComplexSpace S.ordinaryDimension =>
        χ.fiber 1 μ ((c, p) : MixedChartParameter S)) (z, η) :=
      AnalyticAt.curry_right
        (χ.fiber_analytic 1 (le_rfl : 1 ≤ 1) hM μ ((c, z, η) : MixedChartParameter S)
          (hdisk z hz))
    have hline : AnalyticAt ℂ (fun w : ℂ => (w, η)) z :=
      (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) z).prod (analyticAt_const (v := η))
    have hcomp : AnalyticAt ℂ
        ((fun p : ℂ × ComplexSpace S.ordinaryDimension =>
            χ.fiber 1 μ ((c, p) : MixedChartParameter S)) ∘ fun w : ℂ => (w, η)) z :=
      AnalyticAt.comp hpair hline
    rw [Function.comp_def] at hcomp
    exact hcomp
  have hfin : ∀ s : Finset (MixedFastIndex S), ∑ μ ∈ s, term μ ≤ bound / R ^ j := by
    intro s
    let phase : MixedFastIndex S → ℂ := fun μ =>
      Classical.choose (fastUnitPhase (iteratedDeriv j (unit μ) 0))
    have hphase : ∀ μ, ‖phase μ‖ = 1 ∧
        phase μ * iteratedDeriv j (unit μ) 0 = (‖iteratedDeriv j (unit μ) 0‖ : ℂ) :=
      fun μ => Classical.choose_spec (fastUnitPhase (iteratedDeriv j (unit μ) 0))
    let coeff : MixedFastIndex S → ℂ := fun μ => phase μ * (A ^ additiveFastDegree μ : ℂ)
    let F : ℂ → ℂ := fun z => ∑ μ ∈ s, coeff μ * unit μ z
    have hpiece : ∀ μ, ∀ z, ‖z‖ ≤ R →
        AnalyticAt ℂ (fun w => coeff μ * unit μ w) z := by
      intro μ z hz
      have hunit : AnalyticAt ℂ (unit μ) z := by
        simpa [unit] using hslice z μ hz
      exact (analyticAt_const (v := coeff μ)).mul hunit
    have hcd : ∀ μ ∈ s, ContDiffAt ℂ j (fun z : ℂ => coeff μ * unit μ z) 0 := by
      intro μ _hμ
      have h0 : ‖(0 : ℂ)‖ ≤ R := by
        rw [norm_zero]
        exact hR.le
      exact (hpiece μ 0 h0).contDiffAt (n := j)
    have hderiv : iteratedDeriv j F 0 =
        ∑ μ ∈ s, ((‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ : ℝ) : ℂ) := by
      have hfun := iteratedDeriv_fun_sum (f := fun μ z => coeff μ * unit μ z) hcd
      have hFeq : F = fun z => ∑ μ ∈ s, coeff μ * unit μ z := rfl
      rw [hFeq, hfun]
      refine Finset.sum_congr rfl fun μ _hμ => ?_
      rw [iteratedDeriv_const_mul_field]
      calc
        coeff μ * iteratedDeriv j (unit μ) 0
            = (A ^ additiveFastDegree μ : ℂ) * (phase μ * iteratedDeriv j (unit μ) 0) := by
              simp only [coeff]
              ring
        _ = (A ^ additiveFastDegree μ : ℂ) * (‖iteratedDeriv j (unit μ) 0‖ : ℂ) := by
              rw [(hphase μ).2]
        _ = ((‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ : ℝ) : ℂ) := by
              rw [mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have hnorm : ‖iteratedDeriv j F 0‖ =
        ∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ := by
      rw [hderiv, ← Complex.ofReal_sum, Complex.norm_real]
      exact Real.norm_of_nonneg (Finset.sum_nonneg fun μ _ =>
        mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _))
    have hdc : DiffContOnCl ℂ F (Metric.ball 0 R) := by
      refine DiffContOnCl.mk_ball ?_ ?_
      · intro z hz
        have hlt : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
        have hraw : DifferentiableAt ℂ (fun w => ∑ μ ∈ s, coeff μ * unit μ w) z :=
          DifferentiableAt.fun_sum (fun μ _ => (hpiece μ z hlt.le).differentiableAt)
        have hdat : DifferentiableAt ℂ F z := by simpa [F] using hraw
        exact hdat.differentiableWithinAt
      · have hraw : ContinuousOn (fun w => ∑ μ ∈ s, coeff μ * unit μ w)
            (Metric.closedBall (0 : ℂ) R) :=
          continuousOn_finsetSum s fun μ _ w hw => by
            have hwle : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
            exact (hpiece μ w hwle).continuousAt.continuousWithinAt
        simpa [F] using hraw
    have hC : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖F z‖ ≤ bound := by
      intro z hz
      have hzn : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hx := hdisk z (le_of_eq hzn)
      have hfiber := fastFiberOne_sum_le hS Φ hN hM ((c, z, η) : MixedChartParameter S) hx
        ht0 ht1 htω
      have hsummable : Summable (fun μ => ‖unit μ z‖ * A ^ additiveFastDegree μ) := by
        simpa [unit, χ, A] using hfiber.1
      have hsumle : (∑' μ, ‖unit μ z‖ * A ^ additiveFastDegree μ) ≤ bound := by
        simpa [unit, χ, A, bound] using hfiber.2
      have htri : ‖F z‖ ≤ ∑ μ ∈ s, ‖coeff μ * unit μ z‖ := norm_sum_le _ _
      have hpt : ∑ μ ∈ s, ‖coeff μ * unit μ z‖ =
          ∑ μ ∈ s, ‖unit μ z‖ * A ^ additiveFastDegree μ := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        have hsplit : ‖coeff μ * unit μ z‖ =
            ‖phase μ‖ * ‖(A : ℂ) ^ additiveFastDegree μ‖ * ‖unit μ z‖ := by
          simp only [coeff, norm_mul]
        rw [hsplit, (hphase μ).1, one_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hA.le, mul_comm]
      have hle : ∑ μ ∈ s, ‖unit μ z‖ * A ^ additiveFastDegree μ ≤
          ∑' μ, ‖unit μ z‖ * A ^ additiveFastDegree μ :=
        hsummable.sum_le_tsum s fun μ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _)
      exact (htri.trans (le_of_eq hpt)).trans (hle.trans hsumle)
    have hcauchy :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR hdc hC
    have hraw : ∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ ≤
        (j.factorial : ℝ) * bound / R ^ j := by
      rw [← hnorm]
      simpa using hcauchy
    have hsplit : ∑ μ ∈ s, term μ =
        (∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ) /
          (j.factorial : ℝ) := by
      calc
        ∑ μ ∈ s, term μ =
            ∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ /
              (j.factorial : ℝ) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          unfold term
          rw [norm_div, Complex.norm_natCast]
          ring
        _ = (∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ) /
              (j.factorial : ℝ) := by
          calc
            ∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ /
                (j.factorial : ℝ) =
                ∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ *
                  (j.factorial : ℝ)⁻¹ := by
              refine Finset.sum_congr rfl fun μ _ => ?_
              exact div_eq_mul_inv _ _
            _ = (∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ) *
                  (j.factorial : ℝ)⁻¹ := (Finset.sum_mul _ _ _).symm
            _ = (∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ) /
                  (j.factorial : ℝ) := (div_eq_mul_inv _ _).symm
    rw [hsplit]
    have hdiv : (∑ μ ∈ s, ‖iteratedDeriv j (unit μ) 0‖ * A ^ additiveFastDegree μ) /
          (j.factorial : ℝ) ≤
        ((j.factorial : ℝ) * bound / R ^ j) / (j.factorial : ℝ) :=
      div_le_div_of_nonneg_right hraw (Nat.cast_nonneg _)
    refine hdiv.trans ?_
    have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hfac, hR.ne']
    exact le_rfl
  refine ⟨summable_of_sum_le hterm0 hfin, ?_⟩
  simpa [term, unit, bound, χ, A] using Real.tsum_le_of_sum_le hterm0 hfin

set_option maxHeartbeats 8000000 in
/-- The linear fiber composed along beta is at most four times the window constant on a disk of radius at least one half. -/
private theorem fastFiberOne_betaComposition_sum_le (hS : S.damped = true)
    (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    {R : ℝ} (hR : 0 < R) (hRge : (1 : ℝ) / 2 ≤ R)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ R →
      ((x.1, z, x.2.2) : MixedChartParameter S) ∈
        mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (htω : t * (S.field.bound * (2 / S.stateRadius) *
        (1 - 8 * Φ.amplitude / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) *
        (4 / 3) + 1 / 4) ≤ (fastOmega S : ℝ) / 2) :
    Summable (fun μ : MixedFastIndex S =>
        ‖mixedStateComposition S (fun κ z => (Φ.chart N M hN hM).fiber 1 κ (x.1, z, x.2.2))
            (fun κ => (Φ.chart N M hN hM).beta κ x) μ‖ *
          (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) ∧
      (∑' μ, ‖mixedStateComposition S
            (fun κ z => (Φ.chart N M hN hM).fiber 1 κ (x.1, z, x.2.2))
            (fun κ => (Φ.chart N M hN hM).beta κ x) μ‖ *
          (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) ≤
        4 * (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
  classical
  let χ := Φ.chart N M hN hM
  let A : ℝ := t * (4 * Φ.amplitude)
  have hA : 0 < A := mul_pos ht0 (mul_pos (by norm_num) Φ.amplitude_positive)
  let bound : ℝ := 2 * (2 - Real.exp (1 / 16) * (4 / 3))⁻¹
  have hgap2 : Real.exp (1 / 16) * (4 / 3) < 2 := by
    have hexp' :=
      Real.exp_lt_two_add_div_two_sub (x := (1 : ℝ) / 16) (by norm_num) (by norm_num)
    have hnum : (2 + (1 : ℝ) / 16) / (2 - 1 / 16) * (4 / 3) < 2 := by norm_num
    exact (mul_lt_mul_of_pos_right hexp' (by norm_num : (0 : ℝ) < 4 / 3)).trans hnum
  have hden : 0 < 2 - Real.exp (1 / 16) * (4 / 3) := by linarith
  have hbound : 0 < bound := by
    simp only [bound]
    exact mul_pos (by norm_num) (inv_pos.mpr hden)
  let F : MixedFastIndex S → ℂ → ℂ := fun κ z => χ.fiber 1 κ (x.1, z, x.2.2)
  let φ : MixedFastIndex S → ℂ := fun κ => χ.beta κ x
  have hφ0 : φ 0 = 0 := χ.beta_support 0 x (by right; right; rfl)
  have hbeta := fastBeta_sum_le Φ hN hM x hx
  let A0 : ℝ := 4 * Φ.amplitude
  have hA0 : 0 ≤ A0 := mul_nonneg (by norm_num) Φ.amplitude_positive.le
  let fβ : MixedFastIndex S → ℝ := fun μ => ‖φ μ‖
  have hscale := fastNonneg_scale_mono fβ hA0 ht0.le ht1 (fun _ => norm_nonneg _)
    (by simpa [fβ, φ, χ, A0] using hbeta.1)
  let σ : ℝ := ∑' μ, ‖φ μ‖ * A ^ additiveFastDegree μ
  have hσsum : Summable (fun μ : MixedFastIndex S => ‖φ μ‖ * A ^ additiveFastDegree μ) := by
    simpa [φ, fβ, χ, A, A0] using hscale.1
  have hfull : (∑' μ, ‖χ.beta μ x‖ * A0 ^ additiveFastDegree μ) < 1 / 4 := by
    simpa [χ, A0] using hbeta.2
  have hσle : σ ≤ ∑' μ, ‖χ.beta μ x‖ * A0 ^ additiveFastDegree μ := by
    simpa [σ, φ, fβ, χ, A, A0] using hscale.2
  have hσlt : σ < 1 / 4 := hσle.trans_lt hfull
  have hσ0 : 0 ≤ σ := tsum_nonneg fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _)
  have hr0 : 0 ≤ σ / R := div_nonneg hσ0 hR.le
  have hrhalf : σ / R < 1 / 2 := by
    rw [div_lt_iff₀ hR]
    exact hσlt.trans_le <| by
      calc
        (1 : ℝ) / 4 = (1 / 2) * ((1 : ℝ) / 2) := by ring
        _ ≤ (1 / 2) * R := mul_le_mul_of_nonneg_left hRge (by norm_num)
  have hr1 : σ / R < 1 := hrhalf.trans (by norm_num)
  have hposGap : 0 < 1 - σ / R := by linarith
  have hhalfGap : (1 : ℝ) / 2 < 1 - σ / R := by linarith
  have hinv : (1 - σ / R)⁻¹ < 2 := by
    have h12 : (0 : ℝ) < 1 / 2 := by norm_num
    have hlt : (1 - σ / R)⁻¹ < ((1 : ℝ) / 2)⁻¹ :=
      inv_strictAntiOn (Set.mem_Ioi.mpr h12) (Set.mem_Ioi.mpr hposGap) hhalfGap
    have htwo : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
    rw [htwo] at hlt
    exact hlt
  let taylor (j : ℕ) : MixedFastIndex S → ℂ :=
    fun κ => iteratedDeriv j (F κ) 0 / (j.factorial : ℂ)
  let comp (μ : MixedFastIndex S) : ℂ := mixedStateComposition S F φ μ
  let term (μ : MixedFastIndex S) : ℝ := ‖comp μ‖ * A ^ additiveFastDegree μ
  have hterm0 : ∀ μ, 0 ≤ term μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _)
  have hpiece (j : ℕ) :
      Summable (fun μ : MixedFastIndex S =>
          ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ *
            A ^ additiveFastDegree μ) ∧
        (∑' μ, ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ *
            A ^ additiveFastDegree μ) ≤
          bound * (σ / R) ^ j := by
    have htaylor := fastFiberOne_taylor_sum_le hS Φ hN hM x.1 x.2.2 hR hdisk ht0 ht1 htω j
    have hpow := fastArrayPow_weighted_le φ hA.le j hσsum
    have hprod := fastCoefficientProduct_sum_le (taylor j) (fastArrayPow φ j) hA.le
      (by simpa [taylor, F, χ, A] using htaylor.1) hpow.1
    have hleft : (∑' μ, ‖taylor j μ‖ * A ^ additiveFastDegree μ) ≤ bound / R ^ j := by
      simpa [taylor, F, χ, A, bound] using htaylor.2
    have hright : (∑' μ, ‖fastArrayPow φ j μ‖ * A ^ additiveFastDegree μ) ≤ σ ^ j := by
      simpa [σ] using hpow.2
    have hmul := mul_le_mul hleft hright
      (tsum_nonneg fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _))
      (div_nonneg hbound.le (pow_nonneg hR.le _))
    have hre : bound / R ^ j * σ ^ j = bound * (σ / R) ^ j := by
      calc
        bound / R ^ j * σ ^ j = bound * (R ^ j)⁻¹ * σ ^ j := by
          rw [div_eq_mul_inv]
        _ = bound * ((R ^ j)⁻¹ * σ ^ j) := by
          rw [mul_assoc]
        _ = bound * (σ ^ j * (R ^ j)⁻¹) := by
          rw [mul_comm ((R ^ j)⁻¹) (σ ^ j)]
        _ = bound * (σ ^ j / R ^ j) := by
          rw [← div_eq_mul_inv]
        _ = bound * (σ / R) ^ j := by
          rw [← div_pow]
    exact ⟨hprod.1, hprod.2.trans (hmul.trans_eq hre)⟩
  have hgeom (K : ℕ) : ∑ j ∈ Finset.range K, (σ / R) ^ j ≤ (1 - σ / R)⁻¹ := by
    have hs := summable_geometric_of_lt_one hr0 hr1
    have hle := hs.sum_le_tsum (Finset.range K) fun j _ => pow_nonneg hr0 j
    rwa [tsum_geometric_of_lt_one hr0 hr1] at hle
  have hfin : ∀ s : Finset (MixedFastIndex S), ∑ μ ∈ s, term μ ≤
      bound * (1 - σ / R)⁻¹ := by
    intro s
    let K := s.sup (fun μ => additiveFastDegree μ) + 1
    let piece (j : ℕ) (μ : MixedFastIndex S) : ℝ :=
      ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ * A ^ additiveFastDegree μ
    have hwide : ∀ μ ∈ s, Finset.range (additiveFastDegree μ + 1) ⊆ Finset.range K := by
      intro μ hμ
      exact Finset.range_mono (Nat.succ_le_succ (Finset.le_sup hμ))
    calc
      ∑ μ ∈ s, term μ ≤ ∑ μ ∈ s, ∑ j ∈ Finset.range K, piece j μ := by
        refine Finset.sum_le_sum fun μ hμ => ?_
        have hsumμ : comp μ =
            ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
              mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ := by
          simpa [comp, taylor, F, φ] using fastStateComposition_eq_sum F φ hφ0 μ
        unfold term
        rw [hsumμ]
        calc
          ‖∑ j ∈ Finset.range (additiveFastDegree μ + 1),
              mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ *
              A ^ additiveFastDegree μ ≤
            (∑ j ∈ Finset.range (additiveFastDegree μ + 1),
              ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖) *
              A ^ additiveFastDegree μ :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hA.le _)
          _ = ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
              ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ *
                A ^ additiveFastDegree μ :=
            Finset.sum_mul _ _ _
          _ = ∑ j ∈ Finset.range (additiveFastDegree μ + 1), piece j μ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold piece
            rfl
          _ ≤ ∑ j ∈ Finset.range K, piece j μ :=
            Finset.sum_le_sum_of_subset_of_nonneg (hwide μ hμ)
              fun j _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _)
      _ = ∑ j ∈ Finset.range K, ∑ μ ∈ s, piece j μ := Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range K, ∑' μ, piece j μ := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (hpiece j).1.sum_le_tsum s fun μ _ =>
          mul_nonneg (norm_nonneg _) (pow_nonneg hA.le _)
      _ ≤ ∑ j ∈ Finset.range K, bound * (σ / R) ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        simpa [piece] using (hpiece j).2
      _ = bound * ∑ j ∈ Finset.range K, (σ / R) ^ j :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ bound * (1 - σ / R)⁻¹ :=
        mul_le_mul_of_nonneg_left (hgeom K) hbound.le
  refine ⟨summable_of_sum_le hterm0 hfin, ?_⟩
  have htsum : (∑' μ, term μ) ≤ bound * (1 - σ / R)⁻¹ :=
    Real.tsum_le_of_sum_le hterm0 hfin
  have hlt : bound * (1 - σ / R)⁻¹ < bound * 2 :=
    mul_lt_mul_of_pos_left hinv hbound
  have hle : (∑' μ, term μ) ≤ bound * 2 := htsum.trans (le_of_lt hlt)
  have htwo : bound * 2 = 4 * (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
    simp only [bound]
    ring
  rw [htwo] at hle
  simpa [term, comp, F, φ, χ, A] using hle

set_option maxHeartbeats 8000000 in
/-- The output layer of the linear fiber composed along beta is at most four times the window constant. -/
private theorem fastLayerEval_fiberBeta_le (hS : S.damped = true)
    (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    {R : ℝ} (hR : 0 < R) (hRge : (1 : ℝ) / 2 ≤ R)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ R →
      ((x.1, z, x.2.2) : MixedChartParameter S) ∈
        mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (htω : t * (S.field.bound * (2 / S.stateRadius) *
        (1 - 8 * Φ.amplitude / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) *
        (4 / 3) + 1 / 4) ≤ (fastOmega S : ℝ) / 2)
    (amp : ComplexSpace (S.left.count + S.right.count))
    (hamp : ∀ i, ‖amp i‖ ≤ t * (4 * Φ.amplitude)) (Dv : ℂ) (hDv : ‖Dv‖ ≤ 1) :
    ‖fastLayerEval S false (fun μ =>
        mixedStateComposition S (fun κ z => (Φ.chart N M hN hM).fiber 1 κ (x.1, z, x.2.2))
          (fun κ => (Φ.chart N M hN hM).beta κ x) μ) amp Dv‖ ≤
      4 * (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
  let χ := Φ.chart N M hN hM
  let comp : MixedFastIndex S → ℂ := fun μ =>
    mixedStateComposition S (fun κ z => χ.fiber 1 κ (x.1, z, x.2.2)) (fun κ => χ.beta κ x) μ
  have hA : 0 ≤ t * (4 * Φ.amplitude) :=
    mul_nonneg ht0.le (mul_nonneg (by norm_num) Φ.amplitude_positive.le)
  have hcomp := fastFiberOne_betaComposition_sum_le hS Φ hN hM x hx hR hRge hdisk ht0 ht1 htω
  have hterm : ∀ μ,
      ‖comp μ * fastMonomial amp μ * Dv ^ fastDampingSteps S false μ‖ ≤
        ‖comp μ‖ * (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ := by
    intro μ
    have hm := norm_fastMonomial_le_of_le amp μ hamp
    have hpow : ‖Dv ^ fastDampingSteps S false μ‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hDv
    rw [norm_mul, norm_mul]
    have hprod : ‖comp μ‖ * ‖fastMonomial amp μ‖ ≤
        ‖comp μ‖ * (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ :=
      mul_le_mul_of_nonneg_left hm (norm_nonneg _)
    have hbound := mul_le_mul hprod hpow (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (pow_nonneg hA _))
    simpa [mul_one] using hbound
  have hsum : Summable (fun μ =>
      ‖comp μ‖ * (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) := by
    simpa [comp, χ] using hcomp.1
  have hle : (∑' μ, ‖comp μ‖ * (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) ≤
      4 * (2 - Real.exp (1 / 16) * (4 / 3))⁻¹ := by
    simpa [comp, χ] using hcomp.2
  unfold fastLayerEval
  exact (tsum_of_norm_bounded hsum.hasSum hterm).trans hle

/-- In the damped model the field vanishes at zero fast profiles, so its
fast-constant row has no state Taylor coefficients. -/
private theorem fastChartField_zero_row (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) (j : ℕ) :
    iteratedDeriv j (mixedChartField S η 0) 0 = 0 := by
  have hzero (v : ℂ) (hv : ‖v‖ < S.stateRadius) :
      mixedChartField S η 0 v = 0 := by
    have hcenter := S.damped_center h
    have hstate : ‖v - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      simpa [hcenter] using hv
    have hvan := S.fast_vanishing (0 : ComplexSpace S.left.count)
      (0 : ComplexSpace S.right.count) v η
      (by simpa using S.profileRadius_positive)
      (by simpa using S.profileRadius_positive) hstate hη
      (by simp) (by simp)
    have hword :
        List.flatMap (fun _ : Fin (S.left.count + S.right.count) =>
          ([] : List (Fin (S.left.count + S.right.count))))
          (List.finRange (S.left.count + S.right.count)) = [] := by
      induction List.finRange (S.left.count + S.right.count) with
      | nil => rfl
      | cons i is ih => simp [ih]
    have hAppend0 {n : ℕ} (x : ComplexSpace n) (y : ComplexSpace 0) :
        Fin.append x y = x := by
      have hy : y = Fin.elim0 := Subsingleton.elim _ _
      rw [hy, Fin.append_elim0]
      funext i
      simp
    have hprofilesZero :
        Fin.append (0 : ComplexSpace S.left.count) (0 : ComplexSpace S.right.count) =
          (0 : ComplexSpace (S.left.count + S.right.count)) := by
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    have hprofilesFun :
        Fin.append (fun _ : Fin S.left.count => (0 : ℂ))
          (fun _ : Fin S.right.count => (0 : ℂ)) =
          (0 : ComplexSpace (S.left.count + S.right.count)) := by
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    simpa [mixedChartField, profileTaylorCoefficient, complexProfileJet, hword, hAppend0,
      hprofilesZero, hprofilesFun] using hvan
  have hiter : ∀ n : ℕ, ∀ z : ℂ, ‖z‖ < S.stateRadius →
      iteratedDeriv n (mixedChartField S η 0) z = 0 := by
    intro n
    induction n with
    | zero =>
      intro z hz
      simpa using hzero z hz
    | succ n ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have hEq : (fun w : ℂ => iteratedDeriv n (mixedChartField S η 0) w) =ᶠ[nhds z]
          (fun _ => (0 : ℂ)) := by
        have hball : z ∈ Metric.ball (0 : ℂ) S.stateRadius := by
          simpa [Metric.mem_ball] using hz
        filter_upwards [(Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℂ) S.stateRadius)).mem_nhds
          hball] with w hw
        exact ih w (by simpa [Metric.mem_ball] using hw)
      rw [Filter.EventuallyEq.deriv_eq hEq]
      simp
  exact hiter j 0 (by simpa using S.stateRadius_positive)

/-- A state derivative of the fast-constant field row has no Taylor coefficients. -/
private theorem fastChartField_derivTaylor_zero (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) (j : ℕ) :
    iteratedDeriv j (fun v => deriv (mixedChartField S η 0) v) 0 = 0 := by
  have hfun : (fun v => deriv (mixedChartField S η 0) v) = deriv (mixedChartField S η 0) := rfl
  rw [hfun, ← iteratedDeriv_succ']
  exact fastChartField_zero_row h hη (j + 1)

/-- The geometric series over positive fast degrees is the full sum minus one. -/
private theorem fastDegree_geometric_pos_tsum (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' ν : Fin k → ℕ, if ν = 0 then (0 : ℝ) else r ^ additiveFastDegree ν) =
      (1 - r)⁻¹ ^ k - 1 := by
  have hs := fastDegree_geometric_summable k hr0 hr1
  have hsplit := hs.tsum_eq_add_tsum_ite (0 : Fin k → ℕ)
  have hzero : r ^ additiveFastDegree (0 : Fin k → ℕ) = (1 : ℝ) := by
    simp [additiveFastDegree, pow_zero]
  have hfull := fastDegree_geometric_tsum k hr0 hr1
  rw [hzero] at hsplit
  rw [hfull] at hsplit
  exact (sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hsplit)).symm

set_option maxHeartbeats 8000000 in
/-- Dropping the zero fast index removes the constant term of the field-derivative majorant. -/
private theorem fastChartField_derivTaylor_sum_vanish_le (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    {A : ℝ} (hA0 : 0 ≤ A) (hA : 2 * A < S.profileRadius) (j : ℕ) :
    Summable (fun μ : MixedFastIndex S =>
        ‖iteratedDeriv j (fun v => deriv (mixedChartField S η μ) v) 0 /
            (j.factorial : ℂ)‖ * A ^ additiveFastDegree μ) ∧
      (∑' μ, ‖iteratedDeriv j (fun v => deriv (mixedChartField S η μ) v) 0 /
            (j.factorial : ℂ)‖ * A ^ additiveFastDegree μ) ≤
        ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) *
          ((1 - 2 * A / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) - 1) := by
  have hfull := fastChartField_derivTaylor_sum_le h hη hA0 hA j
  have hR := S.profileRadius_positive
  set q : ℝ := 2 * A / S.profileRadius
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (by norm_num) hA0) hR.le
  have hq1 : q < 1 := by
    dsimp [q]
    rw [div_lt_one hR]
    exact hA
  set M : ℝ := ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1)
  have hM0 : 0 ≤ M :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) S.field.bound_positive.le)
      (pow_nonneg (div_nonneg (by norm_num) S.stateRadius_positive.le) _)
  let term : MixedFastIndex S → ℝ := fun μ =>
    ‖iteratedDeriv j (fun v => deriv (mixedChartField S η μ) v) 0 / (j.factorial : ℂ)‖ *
      A ^ additiveFastDegree μ
  have hpoint : ∀ μ, term μ ≤ M * (if μ = 0 then 0 else q ^ additiveFastDegree μ) := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ
      have hterm0 : term 0 = 0 := by
        unfold term
        rw [fastChartField_derivTaylor_zero h hη j, zero_div, norm_zero, zero_mul]
      rw [hterm0, ite_eq_left rfl, mul_zero]
    · have hf := fastChartField_derivTaylor_norm_le h hη μ j
      have hpow : (2 / S.profileRadius) ^ additiveFastDegree μ * A ^ additiveFastDegree μ =
          q ^ additiveFastDegree μ := by
        rw [← mul_pow]
        congr 1
        dsimp [q]
        field_simp
      have hle : term μ ≤ M * q ^ additiveFastDegree μ := by
        unfold term M
        calc
          ‖iteratedDeriv j (fun v => deriv (mixedChartField S η μ) v) 0 / (j.factorial : ℂ)‖ *
              A ^ additiveFastDegree μ ≤
            (((j + 1 : ℕ) : ℝ) *
                (S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree μ *
                  (2 / S.stateRadius) ^ (j + 1))) * A ^ additiveFastDegree μ :=
              mul_le_mul_of_nonneg_right hf (pow_nonneg hA0 _)
          _ = ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) *
              ((2 / S.profileRadius) ^ additiveFastDegree μ * A ^ additiveFastDegree μ) := by
              ring
          _ = ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) *
              q ^ additiveFastDegree μ := by
              rw [hpow]
      rw [ite_eq_right hμ]
      exact hle
  have hnonneg : ∀ μ, 0 ≤ term μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hA0 _)
  have hgeom : Summable (fun μ : MixedFastIndex S => q ^ additiveFastDegree μ) :=
    fastDegree_geometric_summable (S.left.count + S.right.count) hq0 hq1
  have hrest0 : ∀ μ : MixedFastIndex S,
      0 ≤ (if μ = 0 then (0 : ℝ) else q ^ additiveFastDegree μ) := by
    intro μ
    by_cases hμ : μ = 0
    · rw [ite_eq_left hμ]
    · rw [ite_eq_right hμ]
      exact pow_nonneg hq0 _
  have hrestLe : ∀ μ : MixedFastIndex S,
      (if μ = 0 then (0 : ℝ) else q ^ additiveFastDegree μ) ≤
        q ^ additiveFastDegree μ := by
    intro μ
    by_cases hμ : μ = 0
    · rw [ite_eq_left hμ]
      exact pow_nonneg hq0 _
    · rw [ite_eq_right hμ]
  have hrest := hgeom.of_nonneg_of_le hrest0 hrestLe
  have hmaj := hrest.mul_left M
  have hsum := hmaj.of_nonneg_of_le hnonneg hpoint
  refine ⟨hfull.1, ?_⟩
  have hle := hsum.tsum_le_tsum hpoint hmaj
  rw [tsum_mul_left,
    fastDegree_geometric_pos_tsum (S.left.count + S.right.count) hq0 hq1] at hle
  simpa [term] using hle

set_option maxHeartbeats 8000000 in
/-- At a smaller fast weight the zero field row drops out, so the derivative composed along the
output graph carries the factor `(1 - q)⁻¹ ^ count - 1`. -/
private theorem fastChartDerivComposition_vanish_sum_le (h : S.damped = true)
    (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Summable (fun μ : MixedFastIndex S =>
        ‖mixedStateComposition S (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
            (fun κ => (Φ.chart N M hN hM).graph κ x) μ‖ *
          (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) ∧
      (∑' μ, ‖mixedStateComposition S (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
            (fun κ => (Φ.chart N M hN hM).graph κ x) μ‖ *
          (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) ≤
        S.field.bound * (2 / S.stateRadius) *
          ((1 - 8 * t * Φ.amplitude / S.profileRadius)⁻¹ ^
            (S.left.count + S.right.count) - 1) * (4 / 3) := by
  classical
  let χ := Φ.chart N M hN hM
  let A : ℝ := t * (4 * Φ.amplitude)
  have hAnn : 0 ≤ A :=
    mul_nonneg ht0 (mul_nonneg (by norm_num) Φ.amplitude_positive.le)
  have hwide : 2 * A < S.profileRadius := by
    have hfull : 8 * Φ.amplitude < S.profileRadius := by
      linarith [Φ.amplitude_inside, Φ.amplitude_positive]
    have hAle : 2 * A ≤ 8 * Φ.amplitude := by
      simp only [A]
      have hrew : 2 * (t * (4 * Φ.amplitude)) = t * (8 * Φ.amplitude) := by ring
      rw [hrew]
      exact mul_le_of_le_one_left (mul_nonneg (by norm_num) Φ.amplitude_positive.le) ht1
    exact hAle.trans_lt hfull
  have hparam4 : ‖x.2.2 - complexify S.parameterCenter‖ < 4 * Φ.parameterRadius := by
    have hx' := hx
    simp only [mixedFastChartDomain, Set.mem_ofPred_eq] at hx'
    exact hx'.2.2.2.1
  have hparam : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    hparam4.trans (by linarith [Φ.parameter_inside, Φ.parameter_positive])
  let F : MixedFastIndex S → ℂ → ℂ := fun κ v => deriv (mixedChartField S x.2.2 κ) v
  let φ : MixedFastIndex S → ℂ := fun κ => χ.graph κ x
  have hφ0 : φ 0 = 0 := χ.graph_zero x
  have hgraph := fastGraph_sum_le Φ hN hM x hx
  have hscale := fastNonneg_scale_mono (fun μ : MixedFastIndex S => ‖χ.graph μ x‖)
    (mul_nonneg (show 0 ≤ (4 : ℝ) by norm_num) Φ.amplitude_positive.le) ht0 ht1
    (fun _ => norm_nonneg _) (by simpa [χ] using hgraph.1)
  let σ : ℝ := ∑' μ, ‖φ μ‖ * A ^ additiveFastDegree μ
  have hσle : σ ≤ ∑' μ, ‖φ μ‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ := by
    simpa [σ, φ, A, χ] using hscale.2
  have hσbig : (∑' μ, ‖φ μ‖ * (4 * Φ.amplitude) ^ additiveFastDegree μ) < Φ.stateRadius / 16 := by
    simpa [φ, χ] using hgraph.2
  have hσlt : σ < Φ.stateRadius / 16 := hσle.trans_lt hσbig
  have hσsum : Summable (fun μ : MixedFastIndex S => ‖φ μ‖ * A ^ additiveFastDegree μ) := by
    simpa [φ, A, χ] using hscale.1
  have hσ0 : 0 ≤ σ := tsum_nonneg fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hAnn _)
  have hRs := S.stateRadius_positive
  have hσS : σ < S.stateRadius / 16 := by
    have hinside : 16 * Φ.stateRadius < S.stateRadius := Φ.state_inside
    calc
      σ < Φ.stateRadius / 16 := hσlt
      _ = (16 * Φ.stateRadius) / 256 := by ring
      _ < S.stateRadius / 256 := div_lt_div_of_pos_right hinside (by norm_num)
      _ ≤ S.stateRadius / 16 := by
        rw [div_le_div_iff_of_pos_left hRs (by norm_num) (by norm_num)]
        norm_num
  let r : ℝ := 4 * σ / S.stateRadius
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) hσ0) hRs.le
  have hr14 : r < 1 / 4 := by
    dsimp [r]
    rw [div_lt_iff₀ hRs]
    have hlt : 4 * σ < 4 * (S.stateRadius / 16) :=
      mul_lt_mul_of_pos_left hσS (by norm_num)
    have hrew : 4 * (S.stateRadius / 16) = (1 / 4) * S.stateRadius := by ring
    linarith
  have hr1 : r < 1 := hr14.trans (by norm_num)
  have hposGap : 0 < 1 - r := by linarith
  have hthree : (3 : ℝ) / 4 < 1 - r := by linarith
  have hinv : (1 - r)⁻¹ < 4 / 3 := by
    have h34 : (0 : ℝ) < 3 / 4 := by norm_num
    have hlt : (1 - r)⁻¹ < ((3 : ℝ) / 4)⁻¹ :=
      inv_strictAntiOn (Set.mem_Ioi.mpr h34) (Set.mem_Ioi.mpr hposGap) hthree
    have h43 : ((3 : ℝ) / 4)⁻¹ = 4 / 3 := by norm_num
    rw [h43] at hlt
    exact hlt
  let G : ℝ := (1 - 2 * A / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count)
  have hden : 0 < 1 - 2 * A / S.profileRadius := by
    have hlt : 2 * A / S.profileRadius < 1 := by
      rw [div_lt_one S.profileRadius_positive]
      exact hwide
    linarith
  have hGge : 1 ≤ G := by
    dsimp [G]
    refine one_le_pow₀ ?_
    have hdenle : 1 - 2 * A / S.profileRadius ≤ 1 :=
      sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) hAnn) S.profileRadius_positive.le)
    exact one_le_inv_iff₀.mpr ⟨hden, hdenle⟩
  have hGm : 0 ≤ G - 1 := sub_nonneg.mpr hGge
  let C0 : ℝ := S.field.bound * (2 / S.stateRadius) * (G - 1)
  have hC0 : 0 ≤ C0 :=
    mul_nonneg (mul_nonneg S.field.bound_positive.le (div_nonneg (by norm_num) hRs.le)) hGm
  let taylor (j : ℕ) : MixedFastIndex S → ℂ :=
    fun κ => iteratedDeriv j (F κ) 0 / (j.factorial : ℂ)
  let comp (μ : MixedFastIndex S) : ℂ := mixedStateComposition S F φ μ
  let term (μ : MixedFastIndex S) : ℝ := ‖comp μ‖ * A ^ additiveFastDegree μ
  have hterm0 : ∀ μ, 0 ≤ term μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hAnn _)
  have hpiece (j : ℕ) :
      Summable (fun μ : MixedFastIndex S =>
          ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ *
            A ^ additiveFastDegree μ) ∧
        (∑' μ, ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ *
            A ^ additiveFastDegree μ) ≤
          C0 * r ^ j := by
    have htaylor := fastChartField_derivTaylor_sum_vanish_le h hparam hAnn hwide j
    have hpow := fastArrayPow_weighted_le φ hAnn j hσsum
    have hprod := fastCoefficientProduct_sum_le (taylor j) (fastArrayPow φ j) hAnn
      (by simpa [taylor, F] using htaylor.1) hpow.1
    have hleft : (∑' μ, ‖taylor j μ‖ * A ^ additiveFastDegree μ) ≤
        ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) * (G - 1) := by
      simpa [taylor, F, A, G] using htaylor.2
    have hright : (∑' μ, ‖fastArrayPow φ j μ‖ * A ^ additiveFastDegree μ) ≤ σ ^ j := by
      simpa [σ] using hpow.2
    have hleft0 : 0 ≤ ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) *
        (G - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) S.field.bound_positive.le)
        (pow_nonneg (div_nonneg (by norm_num) hRs.le) _)) hGm
    have hmul := mul_le_mul hleft hright
      (tsum_nonneg fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg hAnn _))
      hleft0
    have hre : ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) * (G - 1) *
        σ ^ j =
        C0 * (((j + 1 : ℕ) : ℝ) * (2 * σ / S.stateRadius) ^ j) := by
      calc
        ((j + 1 : ℕ) : ℝ) * S.field.bound * (2 / S.stateRadius) ^ (j + 1) * (G - 1) * σ ^ j =
            S.field.bound * (2 / S.stateRadius) * (G - 1) *
              (((j + 1 : ℕ) : ℝ) * ((2 / S.stateRadius) ^ j * σ ^ j)) := by ring
        _ = C0 * (((j + 1 : ℕ) : ℝ) * (2 * σ / S.stateRadius) ^ j) := by
            rw [← mul_pow, show (2 / S.stateRadius) * σ = 2 * σ / S.stateRadius by ring]
    have htwo : C0 * (((j + 1 : ℕ) : ℝ) * (2 * σ / S.stateRadius) ^ j) ≤ C0 * r ^ j := by
      have hnat : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j := by
        exact_mod_cast fastNat_succ_le_two_pow j
      have hρ0 : 0 ≤ 2 * σ / S.stateRadius := div_nonneg (mul_nonneg (by norm_num) hσ0) hRs.le
      have hleρ : ((j + 1 : ℕ) : ℝ) * (2 * σ / S.stateRadius) ^ j ≤
          (2 * (2 * σ / S.stateRadius)) ^ j := by
        calc
          ((j + 1 : ℕ) : ℝ) * (2 * σ / S.stateRadius) ^ j ≤
              (2 : ℝ) ^ j * (2 * σ / S.stateRadius) ^ j :=
            mul_le_mul_of_nonneg_right hnat (pow_nonneg hρ0 _)
          _ = (2 * (2 * σ / S.stateRadius)) ^ j := by rw [← mul_pow]
      have hrw : 2 * (2 * σ / S.stateRadius) = r := by
        simp only [r]
        ring
      rw [hrw] at hleρ
      exact mul_le_mul_of_nonneg_left hleρ hC0
    exact ⟨hprod.1, hprod.2.trans ((hmul.trans_eq hre).trans htwo)⟩
  have hgeom (K : ℕ) : ∑ j ∈ Finset.range K, r ^ j ≤ (1 - r)⁻¹ := by
    have hs := summable_geometric_of_lt_one hr0 hr1
    have hle := hs.sum_le_tsum (Finset.range K) fun j _ => pow_nonneg hr0 j
    rwa [tsum_geometric_of_lt_one hr0 hr1] at hle
  have hfin : ∀ s : Finset (MixedFastIndex S), ∑ μ ∈ s, term μ ≤ C0 * (4 / 3) := by
    intro s
    let K := s.sup (fun μ => additiveFastDegree μ) + 1
    let piece (j : ℕ) (μ : MixedFastIndex S) : ℝ :=
      ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ * A ^ additiveFastDegree μ
    have hwideK : ∀ μ ∈ s, Finset.range (additiveFastDegree μ + 1) ⊆ Finset.range K := by
      intro μ hμ
      exact Finset.range_mono (Nat.succ_le_succ (Finset.le_sup hμ))
    calc
      ∑ μ ∈ s, term μ ≤ ∑ μ ∈ s, ∑ j ∈ Finset.range K, piece j μ := by
        refine Finset.sum_le_sum fun μ hμ => ?_
        have hsumμ : comp μ =
            ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
              mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ := by
          simpa [comp, taylor, F, φ] using fastStateComposition_eq_sum F φ hφ0 μ
        unfold term
        rw [hsumμ]
        calc
          ‖∑ j ∈ Finset.range (additiveFastDegree μ + 1),
              mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ *
              A ^ additiveFastDegree μ ≤
            (∑ j ∈ Finset.range (additiveFastDegree μ + 1),
              ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖) *
              A ^ additiveFastDegree μ :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hAnn _)
          _ = ∑ j ∈ Finset.range (additiveFastDegree μ + 1),
              ‖mixedCoefficientProduct (taylor j) (fastArrayPow φ j) μ‖ *
                A ^ additiveFastDegree μ :=
            Finset.sum_mul _ _ _
          _ = ∑ j ∈ Finset.range (additiveFastDegree μ + 1), piece j μ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold piece
            rfl
          _ ≤ ∑ j ∈ Finset.range K, piece j μ :=
            Finset.sum_le_sum_of_subset_of_nonneg (hwideK μ hμ)
              fun j _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hAnn _)
      _ = ∑ j ∈ Finset.range K, ∑ μ ∈ s, piece j μ := Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range K, ∑' μ, piece j μ := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (hpiece j).1.sum_le_tsum s fun μ _ =>
          mul_nonneg (norm_nonneg _) (pow_nonneg hAnn _)
      _ ≤ ∑ j ∈ Finset.range K, C0 * r ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        simpa [piece] using (hpiece j).2
      _ = C0 * ∑ j ∈ Finset.range K, r ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ C0 * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left (hgeom K) hC0
      _ ≤ C0 * (4 / 3) := mul_le_mul_of_nonneg_left (le_of_lt hinv) hC0
  have hgoal : C0 * (4 / 3) =
      S.field.bound * (2 / S.stateRadius) * (G - 1) * (4 / 3) := by
    simp only [C0]
  have hbase : 1 - 2 * A / S.profileRadius =
      1 - 8 * t * Φ.amplitude / S.profileRadius := by
    simp only [A]
    ring
  refine ⟨summable_of_sum_le hterm0 hfin, ?_⟩
  have htsum := (Real.tsum_le_of_sum_le hterm0 hfin).trans_eq (by rw [hgoal])
  simp only [G, hbase] at htsum
  simpa only [term, comp, F, φ, χ, A] using htsum

set_option maxHeartbeats 8000000 in
/-- The vanished derivative along the graph, minus beta, stays under half a lattice step. -/
private theorem fastLinearLog_vanish_sum_le (h : S.damped = true)
    (Φ : MixedFastChartLibrary S) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (htω : S.field.bound * (2 / S.stateRadius) *
        ((1 - 8 * t * Φ.amplitude / S.profileRadius)⁻¹ ^
          (S.left.count + S.right.count) - 1) * (4 / 3) + t / 4 ≤
        (fastOmega S : ℝ) / 2) :
    Summable (fun μ : MixedFastIndex S =>
        ‖mixedStateComposition S (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
            (fun κ => (Φ.chart N M hN hM).graph κ x) μ -
          (Φ.chart N M hN hM).beta μ x‖ *
          (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) ∧
      (∑' μ, ‖mixedStateComposition S (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
            (fun κ => (Φ.chart N M hN hM).graph κ x) μ -
          (Φ.chart N M hN hM).beta μ x‖ *
          (t * (4 * Φ.amplitude)) ^ additiveFastDegree μ) <
        (fastOmega S : ℝ) / 2 := by
  let χ := Φ.chart N M hN hM
  let A0 : ℝ := 4 * Φ.amplitude
  have hA0 : 0 ≤ A0 := mul_nonneg (by norm_num) Φ.amplitude_positive.le
  let C : ℝ := S.field.bound * (2 / S.stateRadius) *
    ((1 - 8 * t * Φ.amplitude / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) - 1) *
    (4 / 3)
  let comp : MixedFastIndex S → ℂ :=
    fun μ => mixedStateComposition S (fun κ v => deriv (mixedChartField S x.2.2 κ) v)
      (fun κ => χ.graph κ x) μ
  let beta : MixedFastIndex S → ℂ := fun μ => χ.beta μ x
  have hbeta0 : beta 0 = 0 := by
    simpa [beta, χ] using χ.beta_support 0 x (Or.inr (Or.inr rfl))
  have hcomp := fastChartDerivComposition_vanish_sum_le h Φ hN hM x hx ht0.le ht1
  have hbetaLarge := fastBeta_sum_le Φ hN hM x hx
  have hbetaS := fastWeighted_vanishConst_scale_le beta hA0 ht0.le ht1 hbeta0
    (by simpa [beta, χ, A0] using hbetaLarge.1)
  have hcompS : Summable (fun μ : MixedFastIndex S =>
      ‖comp μ‖ * (t * A0) ^ additiveFastDegree μ) := by
    simpa [comp, χ, A0] using hcomp.1
  have hcompLe : (∑' μ, ‖comp μ‖ * (t * A0) ^ additiveFastDegree μ) ≤ C := by
    simpa [comp, χ, A0, C] using hcomp.2
  have hbetaLe : (∑' μ, ‖beta μ‖ * (t * A0) ^ additiveFastDegree μ) < t * (1 / 4) := by
    have hlarge : (∑' μ, ‖beta μ‖ * A0 ^ additiveFastDegree μ) < 1 / 4 := by
      simpa [beta, χ, A0] using hbetaLarge.2
    exact hbetaS.2.trans_lt (mul_lt_mul_of_pos_left hlarge ht0)
  let term : MixedFastIndex S → ℝ :=
    fun μ => ‖comp μ - beta μ‖ * (t * A0) ^ additiveFastDegree μ
  have hpiece : ∀ μ, term μ ≤ ‖comp μ‖ * (t * A0) ^ additiveFastDegree μ +
      ‖beta μ‖ * (t * A0) ^ additiveFastDegree μ := by
    intro μ
    calc
      term μ ≤ (‖comp μ‖ + ‖beta μ‖) * (t * A0) ^ additiveFastDegree μ := by
        unfold term
        exact mul_le_mul_of_nonneg_right (norm_sub_le _ _)
          (pow_nonneg (mul_nonneg ht0.le hA0) _)
      _ = ‖comp μ‖ * (t * A0) ^ additiveFastDegree μ +
          ‖beta μ‖ * (t * A0) ^ additiveFastDegree μ := by ring
  have hnonneg : ∀ μ, 0 ≤ term μ :=
    fun μ => mul_nonneg (norm_nonneg _) (pow_nonneg (mul_nonneg ht0.le hA0) _)
  have hsumAdd := hcompS.add hbetaS.1
  have hsum := hsumAdd.of_nonneg_of_le hnonneg hpiece
  refine ⟨by simpa [term, comp, beta, χ, A0] using hsum, ?_⟩
  have hle := hsum.tsum_le_tsum hpiece hsumAdd
  have hadd := hcompS.tsum_add hbetaS.1
  have hbound : (∑' μ, term μ) ≤
      (∑' μ, ‖comp μ‖ * (t * A0) ^ additiveFastDegree μ) +
        (∑' μ, ‖beta μ‖ * (t * A0) ^ additiveFastDegree μ) := by
    rwa [hadd] at hle
  have hsumLt : (∑' μ, term μ) < C + t * (1 / 4) :=
    hbound.trans_lt (add_lt_add_of_le_of_lt hcompLe hbetaLe)
  have hpack : C + t * (1 / 4) = C + t / 4 := by ring
  have hgoal : C + t / 4 ≤ (fastOmega S : ℝ) / 2 := by
    simpa [C] using htω
  have htsum : (∑' μ, term μ) < (fastOmega S : ℝ) / 2 :=
    hsumLt.trans_le (hpack.symm ▸ hgoal)
  simpa [term, comp, beta, χ, A0] using htsum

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

/-- A pole-free detuning disc of twice a radius about `c`, with the lattice margin `δ`, gives the pole-free disc of
that radius plus `δ / (8 M)` about any `c'` within `δ / (8 M)` of `c`. -/
private theorem fastBin_poleFree_transfer (S : MixedSpec) (M : ℕ) (hM : 1 ≤ M) {c c' : ℂ} {d d' δ : ℝ}
    (hδ : 0 < δ)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ 2 * d → mixedChartPoleFree S M c z)
    (hmargin : ∀ (μ : MixedFastIndex S) (l : ℤ), l ≠ 0 → l.natAbs ≤ M →
      δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - 0)‖)
    (hmove : ‖c' - c‖ ≤ δ / (8 * (M : ℝ))) (hd' : d' ≤ d + δ / (8 * (M : ℝ))) :
    ∀ z : ℂ, ‖z‖ ≤ d' → mixedChartPoleFree S M c' z := by
  intro z hz μ l hl hlM h0
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hLM : (l.natAbs : ℝ) ≤ M := by exact_mod_cast hlM
  have hnl : ‖(l : ℂ)‖ = (l.natAbs : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
    simp
  have hδ8 : δ / (8 * (M : ℝ)) * (8 * (M : ℝ)) = δ := by field_simp
  set z' : ℂ := z - (c' - c) with hz'
  have hz'n : ‖z'‖ ≤ d' + δ / (8 * (M : ℝ)) :=
    (norm_sub_le _ _).trans (add_le_add hz hmove)
  have heq : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - z') = 0 := by
    rw [hz', ← h0]
    ring
  by_cases hsmall : ‖z'‖ ≤ 2 * d
  · exact hdisc z' hsmall μ l hl hlM heq
  · rw [not_le] at hsmall
    have hm := hmargin μ l hl hlM
    have hrw : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - 0) = (l : ℂ) * z' := by
      linear_combination heq
    rw [hrw, norm_mul, hnl] at hm
    have hz'lt : ‖z'‖ < δ / (2 * (M : ℝ)) := by
      have h4 : δ / (2 * (M : ℝ)) = 4 * (δ / (8 * (M : ℝ))) := by field_simp; ring
      rw [h4]
      have hpos : 0 < δ / (8 * (M : ℝ)) := by positivity
      linarith
    have hprod : (l.natAbs : ℝ) * ‖z'‖ ≤ (M : ℝ) * ‖z'‖ :=
      mul_le_mul_of_nonneg_right hLM (norm_nonneg _)
    have hMz : (M : ℝ) * ‖z'‖ < (M : ℝ) * (δ / (2 * (M : ℝ))) :=
      mul_lt_mul_of_pos_left hz'lt hMpos
    have hMδ : (M : ℝ) * (δ / (2 * (M : ℝ))) = δ / 2 := by field_simp
    linarith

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

set_option maxHeartbeats 8000000 in
/-- Before the ratio node the transition is a Cauchy estimate on the polydisc of radius `ρ (δ / W)^Np` about the
band-`j + 1` point, with the inverse slot frozen at its value (it is late at both bands): on that polydisc the retained
ratio moves by at most `δ / (16 M)`, so the frozen points lie in the wide room with the lattice margin `δ / 2` and the
value is its order-zero coefficient, bounded by `fastValue_false_smallTaylorCoeff_bound` at band `0`.
Source: `08-mixed.tex:589–597,646–675,1299–1303`. -/
private theorem fastBin_false_at {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν)
    (j : ℕ) (hj : j < m) (hjk : j ≤ g.ratioNode.val) (α : Space j) (cut : ℝ) :
    ∃ (Nw Np : ℕ) (Cst ρ M : ℝ), 0 ≤ Cst ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (p : ℤ) (terms : Finset ℝ), (∀ a ∈ terms, a < cut) →
        (∀ a, a < cut → (∃ β, (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Matches (j + 1) hj
          (Fin.snoc α a) β) → a ∈ terms) →
        ∀ (x : ComplexSpace (n + k)) (W delta : ℝ), 1 ≤ W → 0 < delta → delta ≤ 1 →
          (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x ∈
            fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p →
          complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
          binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
          200 ≤ ‖(fastPoleRatio g (fastExtension D)).value
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)‖ →
          -(9 / 32 * ‖(fastPoleRatio g (fastExtension D)).value
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)‖) ≤
            ((fastPoleRatio g (fastExtension D)).value
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)).re →
          (fastPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)) delta →
          ‖(fastPoleRatio g (fastExtension D)).value
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)‖ ≤ W →
          (∀ t, (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Current j t →
            ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x‖ ≤
              ρ * (delta / W) ^ Np / 4) →
          (∀ t, ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).shifted (j + 1) t x‖ ≤ W) →
          ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
                (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                  ν false p)
                (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p)
                (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν false p)
                  (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                    κ.parameter ν false p))).extract j hj.le α x -
              ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                  (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
                  (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                    ν false p)
                  (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p)
                  (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν false p)
                    (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                      κ.parameter ν false p))).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
            Cst * M * delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw *
              ∑ q ∈ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).droppedPairs j hj α cut
                  ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).transitionDegree j hj α cut),
                ‖Complex.exp (-((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).nodeExponent j hj
                  (q.1 + q.2) : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let Mf : ℕ := fastFiberOrder ν
  have hMf1 : 1 ≤ Mf := le_max_right _ _
  have hMfpos : (0 : ℝ) < Mf := by exact_mod_cast (show 0 < Mf by omega)
  obtain ⟨M₀, N₀, hM₀, hcoef⟩ :=
    fastValue_false_smallTaylorCoeff_bound g Φ κ word ν hν 0 (Nat.zero_le _) 0 (fun t ht => (ht rfl).elim)
  obtain ⟨Nw₀, Cst₀, hCst₀, hrooms⟩ :=
    (FlagPresentation.extract_transition_bound_deg_rooms P j hj α cut).2
  let Np : ℕ := N₀ + 1
  let ρ : ℝ := min (κ.slot / 4) (κ.slot / (32 * (Mf : ℝ)))
  have hslot := κ.slot_pos
  have hρpos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ4 : ρ ≤ κ.slot / 4 := min_le_left _ _
  have hρM : ρ ≤ κ.slot / (32 * (Mf : ℝ)) := min_le_right _ _
  have hρ1 : ρ ≤ 1 := hρ4.trans (by linarith [κ.slot_le])
  refine ⟨N₀ + Nw₀ * (Np + 1), Np, Cst₀ * 4 ^ N₀, ρ, M₀, by positivity, hρpos, hρ1, ?_⟩
  intro p terms htermsCut htermsCover x W δ hW hδ hδ1 hx hball hbin hC200 hCsec hsep hCW harg hshift
  have hW0 : 0 < W := lt_of_lt_of_le one_pos hW
  -- the room at the band-`j` point
  have hroomx := hx
  simp only [fastPresRoom, Set.mem_setOf_eq] at hroomx
  obtain ⟨hOrd, hAmp, hState, hParam, hSlots, _hnum, hstage, hFloor⟩ := hroomx
  obtain ⟨hReg, _hdom, hdisc⟩ := hstage trivial
  -- the inverse slot is late at both bands
  let i0 := Q.inverseSlot
  have hlate : g.ratioNode.val < flagFirstIndex (P.exponent i0) := fastPreChart_pole_inverse_late g ν hν
  have hnotEj : ¬ P.Early j i0 := by unfold FlagPresentation.Early; omega
  have hnotE1 : ¬ P.Early (j + 1) i0 := by unfold FlagPresentation.Early; omega
  let c0 : ℂ := P.argument i0 x
  have hc0j : (P.pointAt j x).1 i0 = c0 := by simp [FlagPresentation.pointAt, hnotEj, c0]
  have hc01 : (P.pointAt (j + 1) x).1 i0 = c0 := by simp [FlagPresentation.pointAt, hnotE1, c0]
  -- the ratio at the band point and its margins
  let c : ℂ := Q.value (P.pointAt j x)
  have hmarg : ∀ (μ : MixedFastIndex S) (l : ℤ), l ≠ 0 → l.natAbs ≤ Mf →
      δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - 0)‖ :=
    fastPoleMargin_of_separated S ν c δ hsep
  have hslotj2 : ∀ t, ‖(P.pointAt j x).1 t‖ ≤ 2 * κ.slot :=
    fun t => (hSlots t).le.trans (by linarith)
  have hcLower : 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) ≤ ‖c‖ := by
    obtain ⟨-, hlow, -⟩ := fastRatio_norm_bounds g Φ κ ν hν j x hjk hslotj2
    have hunit := fastRatioUnit_lower_ball g Φ κ (complexOrdinaryPart x) hball
    have hcut := κ.cutoff_small
    have hZ : (2 : ℝ) ^ (p - 2) ≤ ‖flagScales (fastExtension D) x g.ratioNode‖ := hbin.1
    have hu : 4096 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ :=
      hcut.trans hunit
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (p - 2) := (zpow_pos (by norm_num) _).le
    calc 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2)
        ≤ 3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
            ‖flagScales (fastExtension D) x g.ratioNode‖ := by
          gcongr
      _ ≤ ‖c‖ := hlow
  -- the polydisc radius
  let r : ℝ := ρ * (δ / W) ^ Np
  have hδW0 : 0 < δ / W := div_pos hδ hW0
  have hδW1 : δ / W ≤ 1 := (div_le_one hW0).mpr (hδ1.trans hW)
  have hpowle : (δ / W) ^ Np ≤ δ / W := pow_le_of_le_one hδW0.le hδW1 (by omega)
  have hrpos : 0 < r := mul_pos hρpos (pow_pos hδW0 _)
  have hr_le_ρ : r ≤ ρ := mul_le_of_le_one_right hρpos.le (pow_le_one₀ hδW0.le hδW1)
  have hr1 : r ≤ 1 := hr_le_ρ.trans hρ1
  have hrslot : r ≤ κ.slot / 4 := hr_le_ρ.trans hρ4
  have hWr : W * r ≤ ρ * δ := by
    calc W * r = ρ * (W * (δ / W) ^ Np) := by ring
      _ ≤ ρ * (W * (δ / W)) := by gcongr
      _ = ρ * δ := by field_simp
  have hρδ : ρ * δ ≤ κ.slot * δ / (32 * (Mf : ℝ)) := by
    calc ρ * δ ≤ κ.slot / (32 * (Mf : ℝ)) * δ := mul_le_mul_of_nonneg_right hρM hδ.le
      _ = κ.slot * δ / (32 * (Mf : ℝ)) := by ring
  have hr2 : 2 * r ≤ δ / (8 * (Mf : ℝ)) := by
    have hr' : r ≤ ρ * δ := by
      calc r ≤ W * r := le_mul_of_one_le_left hrpos.le hW
        _ ≤ ρ * δ := hWr
    have h16 : κ.slot * δ / (32 * (Mf : ℝ)) ≤ δ / (16 * (32 * (Mf : ℝ))) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : κ.slot * δ * (16 * (32 * (Mf : ℝ))) = (16 * κ.slot) * (δ * (32 * (Mf : ℝ))) := by ring
      rw [hprod]
      exact mul_le_of_le_one_left (by positivity) (by linarith [κ.slot_le])
    have h' : δ / (16 * (32 * (Mf : ℝ))) * 2 ≤ δ / (8 * (Mf : ℝ)) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  -- the frozen value on the wide room
  let wide := fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p
  let narrow := fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p
  let v := fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p
  have hvWide : AnalyticOnNhd ℂ v wide := fastValue_analytic_wide g Φ κ word ν false p
  have hwide : IsOpen wide := fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot
    κ.amplitude κ.state κ.parameter ν false p
  have hnarrow : IsOpen narrow := fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot
    κ.amplitude κ.state κ.parameter ν false p
  have hvNarrow : AnalyticOnNhd ℂ v narrow :=
    AnalyticOnNhd.mono hvWide
      (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
  let room : Set ((Fin P.count → ℂ) × ComplexSpace n) :=
    {z | (Function.update z.1 i0 c0, z.2) ∈ wide}
  let G : (Fin P.count → ℂ) × ComplexSpace n → ℂ :=
    fun z => v (Function.update z.1 i0 c0, z.2)
  have hclamp_cont : Continuous (fun z : (Fin P.count → ℂ) × ComplexSpace n =>
      (Function.update z.1 i0 c0, z.2)) :=
    fast_coord_update_continuous i0 c0
  have hroom : IsOpen room := hwide.preimage hclamp_cont
  have hfreeze : AnalyticOnNhd ℂ (fun X : Fin P.count → ℂ => Function.update X i0 c0) Set.univ :=
    fast_coord_update_analytic i0 c0
  have hG : AnalyticOnNhd ℂ G room := by
    intro z hz
    have hclampAt : AnalyticAt ℂ (fun w : (Fin P.count → ℂ) × ComplexSpace n =>
        (Function.update w.1 i0 c0, w.2)) z :=
      AnalyticAt.prod
        (AnalyticAt.comp_of_eq (hfreeze z.1 (Set.mem_univ _)) analyticAt_fst rfl)
        analyticAt_snd
    have hzW : (Function.update z.1 i0 c0, z.2) ∈ wide := by simpa [room] using hz
    exact AnalyticAt.comp_of_eq (hvWide _ hzW) hclampAt rfl
  -- the polydisc lies in the frozen room, with the value bounded there
  let Mval : ℝ := M₀ * (2 * W) ^ N₀ * (δ / 2)⁻¹ ^ N₀
  have hpoly : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = (P.pointAt (j + 1) x).2 →
      (∀ t, ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ ≤ r) → y ∈ room ∧ ‖G y‖ ≤ Mval := by
    rintro ⟨y1, y2⟩ hy2 hdist
    simp only at hy2 hdist
    subst hy2
    let zz : (Fin P.count → ℂ) × ComplexSpace n := (Function.update y1 i0 c0, (P.pointAt (j + 1) x).2)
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
            · have hE1 : ¬ P.Early (j + 1) t := fun h =>
                ((P.early_succ_iff j t).mp h).elim hE hC
              have h0 : (P.pointAt (j + 1) x).1 t - (P.pointAt j x).1 t = 0 := by
                simp [FlagPresentation.pointAt, hE, hE1]
              rw [h0, norm_zero]
              positivity
        have hsplit : y1 t - (P.pointAt j x).1 t =
            (y1 t - (P.pointAt (j + 1) x).1 t) + ((P.pointAt (j + 1) x).1 t - (P.pointAt j x).1 t) := by
          ring
        rw [hsplit]
        calc ‖(y1 t - (P.pointAt (j + 1) x).1 t) + ((P.pointAt (j + 1) x).1 t - (P.pointAt j x).1 t)‖
            ≤ ‖y1 t - (P.pointAt (j + 1) x).1 t‖ + ‖(P.pointAt (j + 1) x).1 t - (P.pointAt j x).1 t‖ :=
              norm_add_le _ _
          _ ≤ r + r / 4 := add_le_add (hdist t) hu
          _ ≤ 2 * r := by linarith
    have hΔn : ‖zz.1 - (P.pointAt j x).1‖ ≤ 2 * r :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr hΔ
    have hslotz : ∀ t, ‖zz.1 t‖ ≤ 3 / 2 * κ.slot := by
      intro t
      have h1 : ‖zz.1 t‖ ≤ ‖(P.pointAt j x).1 t‖ + ‖zz.1 t - (P.pointAt j x).1 t‖ := by
        have := norm_add_le ((P.pointAt j x).1 t) (zz.1 t - (P.pointAt j x).1 t)
        rwa [add_sub_cancel] at this
      linarith [hSlots t, hΔ t]
    have hslotz2 : ∀ t, ‖zz.1 t‖ ≤ 2 * κ.slot := fun t => (hslotz t).trans (by linarith)
    have hinvEq : zz.1 Q.inverseSlot = (P.pointAt j x).1 Q.inverseSlot := by
      exact (Function.update_self i0 c0 y1).trans hc0j.symm
    obtain ⟨hRegZ, hmove⟩ := fastTaylorFalse_ratio_motion g Φ κ (P.pointAt j x).1 zz.1
      (P.pointAt j x).2 hslotj2 hslotz2 hinvEq hReg
    let cz : ℂ := Q.value zz
    have hRegZ' : Q.Regular zz := hRegZ
    have hmove' : ‖cz - c‖ ≤ ‖c‖ * ‖zz.1 - (P.pointAt j x).1‖ / κ.slot := hmove
    have hdC : ‖cz - c‖ ≤ δ / (16 * (Mf : ℝ)) := by
      calc ‖cz - c‖ ≤ ‖c‖ * ‖zz.1 - (P.pointAt j x).1‖ / κ.slot := hmove'
        _ ≤ W * (2 * r) / κ.slot := by gcongr
        _ = 2 * (W * r) / κ.slot := by ring
        _ ≤ 2 * (κ.slot * δ / (32 * (Mf : ℝ))) / κ.slot := by gcongr; exact hWr.trans hρδ
        _ = δ / (16 * (Mf : ℝ)) := by field_simp; ring
    have hδM : δ / (16 * (Mf : ℝ)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ Mf := by exact_mod_cast hMf1
      nlinarith
    have hdC1 : ‖cz - c‖ ≤ 1 / 16 := hdC.trans hδM
    have hcz_lo : ‖c‖ - 1 / 16 ≤ ‖cz‖ := by
      have := norm_sub_norm_le c cz
      rw [norm_sub_rev] at this
      linarith
    have hcz_hi : ‖cz‖ ≤ 2 * W := by
      have := norm_sub_norm_le cz c
      linarith
    have hre : cz.re ≥ c.re - ‖cz - c‖ := by
      have := Complex.abs_re_le_norm (cz - c)
      rw [Complex.sub_re] at this
      have := neg_abs_le (cz.re - c.re)
      linarith
    have hcz_sec3 : -‖cz‖ / 3 ≤ cz.re := by
      have := norm_sub_norm_le cz c
      have h64 : ‖cz - c‖ ≤ ‖c‖ / 64 := by linarith
      nlinarith
    have hcz_sec2 : -‖cz‖ / 2 < cz.re := by
      have h64 : ‖cz - c‖ ≤ ‖c‖ / 64 := by linarith
      nlinarith
    have hcut : 96 * ((fastCutoff κ.cutoff p : ℝ) + 1) ≤ ‖cz‖ :=
      fastBin_cutoff_margin κ.cutoff_pos hcLower hC200 hcz_lo
    have hnl : ∀ l : ℤ, ‖(l : ℂ)‖ = (l.natAbs : ℝ) := by
      intro l
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    have hmargZ : ∀ (μ : MixedFastIndex S) (l : ℤ), l ≠ 0 → l.natAbs ≤ Mf →
        δ / 2 ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (cz - 0)‖ := by
      intro μ l hl hlM
      have hm := hmarg μ l hl hlM
      have hLM : (l.natAbs : ℝ) ≤ Mf := by exact_mod_cast hlM
      have hdecomp : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - 0) =
          ((mixedChartImbalance S μ : ℂ) + (l : ℂ) * (cz - 0)) - (l : ℂ) * (cz - c) := by ring
      have htri := norm_sub_le ((mixedChartImbalance S μ : ℂ) + (l : ℂ) * (cz - 0)) ((l : ℂ) * (cz - c))
      rw [← hdecomp, norm_mul, hnl] at htri
      have hlm : (l.natAbs : ℝ) * ‖cz - c‖ ≤ (Mf : ℝ) * (δ / (16 * (Mf : ℝ))) :=
        mul_le_mul hLM hdC (norm_nonneg _) (by positivity)
      have hMδ : (Mf : ℝ) * (δ / (16 * (Mf : ℝ))) = δ / 16 := by field_simp
      linarith
    have hfree0 : mixedChartPoleFree S Mf cz 0 := by
      intro μ l hl hlM h0
      have := hmargZ μ l hl hlM
      rw [h0, norm_zero] at this
      linarith
    let Dj : ℝ := ‖fastSlotAt g (P.pointAt j x).1 .shift trivial‖
    let Dz : ℝ := ‖fastSlotAt g zz.1 .shift trivial‖
    have hDz : Dz ≤ Dj + δ / (8 * (Mf : ℝ)) := by
      have hd : ‖fastSlotAt g zz.1 .shift trivial - fastSlotAt g (P.pointAt j x).1 .shift trivial‖ ≤ 2 * r := by
        have := norm_le_pi_norm (zz.1 - (P.pointAt j x).1) (fastSlotEquiv g ⟨.shift, trivial⟩)
        exact this.trans hΔn
      have := norm_sub_norm_le (fastSlotAt g zz.1 .shift trivial) (fastSlotAt g (P.pointAt j x).1 .shift trivial)
      linarith
    have hdiscZ : ∀ z : ℂ, ‖z‖ ≤ Dz → mixedChartPoleFree S Mf cz z :=
      fastBin_poleFree_transfer S Mf hMf1 hδ hdisc hmarg
        (hdC.trans (div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith))) hDz
    have hOrdZ : zz.2 ∈ (fastChartData A).ordinaryDomain := hOrd
    have hFloorZ : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) zz.2‖ := hFloor
    have hnumZ : g.ratioUnit (fastExtension D) zz.2 *
        (1 + ∑ t, Q.numerator t zz.2 * zz.1 t) ≠ 0 := by
      have hcorr := fastPoleRatio_corrections_small g Φ κ (fastExtension D) zz.1 hslotz2 zz.2
      have hfactor_ne : (1 : ℂ) + ∑ t, Q.numerator t zz.2 * zz.1 t ≠ 0 := by
        intro h0
        have hsum : ∑ t, Q.numerator t zz.2 * zz.1 t = -1 := by linear_combination h0
        have hnorm := hcorr.1
        rw [hsum, norm_neg, norm_one] at hnorm
        norm_num at hnorm
      have hunit_ne : g.ratioUnit (fastExtension D) zz.2 ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hFloorZ
        nlinarith [κ.cutoff_pos]
      exact mul_ne_zero hunit_ne hfactor_ne
    have hzzwide : zz ∈ wide := by
      simp only [wide, fastPresWideRoom, Set.mem_setOf_eq]
      refine ⟨hOrdZ, ?_, ?_, ?_, ?_, hnumZ, ?_, hFloorZ⟩
      · exact lt_of_lt_of_le hAmp (by linarith [κ.amplitude_pos])
      · exact lt_of_lt_of_le hState (by linarith [κ.state_pos])
      · exact lt_of_lt_of_le hParam (by linarith [κ.parameter_pos])
      · intro t
        exact lt_of_le_of_lt (hslotz t) (by linarith)
      · intro _
        refine ⟨hRegZ', ?_, hdiscZ⟩
        refine ⟨?_, hcz_sec2, by simp, lt_of_lt_of_le hParam (by linarith [κ.parameter_pos]), hfree0, hfree0⟩
        have : (0 : ℝ) < (fastCutoff κ.cutoff p : ℝ) + 1 := by positivity
        linarith
    have hval := hcoef p (2 * W) (δ / 2) (by linarith) (by positivity) (by linarith) zz hball
      (hAmp.le.trans (by linarith [κ.amplitude_pos])) (hState.le.trans (by linarith [κ.state_pos]))
      (hParam.le.trans (by linarith [κ.parameter_pos])) hslotz
      (fun t ht => absurd ht (by unfold FlagPresentation.Early; omega)) hRegZ' hcut hcz_sec3 hcz_hi
      hmargZ hdiscZ
    have h0 : smallTaylorCoeff v zz 0 = v zz := fastBin_smallTaylorCoeff_order_zero v zz
    have hval' : ‖v zz‖ ≤ Mval := by
      rw [← h0]
      exact hval
    exact ⟨hzzwide, hval'⟩
  have hbound := hrooms room hroom G hG terms htermsCut htermsCover x Mval r W hrpos hr1 hW hpoly harg hshift
  have hptj_wide : P.pointAt j x ∈ wide :=
    fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p hx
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
/-- The bin transition estimate at one point, at the Taylor degree `transitionDegree`: the premises are read at the
point itself (the room, the ordinary part in the `3/2` chart ball, the bin, the pole premise on the meromorphic bands
with the margins that a small ball about a centre keeps, current arguments at most `ρ (δ / W)^Np / 4` and shifted bases
at most `W`). Source: `08-mixed.tex:646–675,1152–1183,1299–1303`. -/
private theorem fastPreChart_bin_transition_estimate_at (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    let pres := fun (ν : ℝ) (hν : 0 ≤ ν) (st : Bool) (p : ℤ) =>
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν st p)
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν st p)
        (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν st p)
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν st p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν st p));
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m),
      (g.leadingNode 1).val < j → j < g.retirementNode.val + 1 → ∀ (α : Space j) (cut : ℝ),
      ∃ (Nw Np : ℕ) (Cst ρ M : ℝ), 0 ≤ Cst ∧ 0 < ρ ∧ ρ ≤ 1 ∧
        ∀ (p : ℤ) (terms : Finset ℝ), (∀ a ∈ terms, a < cut) →
          (∀ a, a < cut → (∃ β, (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Matches (j + 1) hj
            (Fin.snoc α a) β) → a ∈ terms) →
          ∀ (x : ComplexSpace (n + k)) (W delta : ℝ), 1 ≤ W → 0 < delta → delta ≤ 1 →
            x ∈ (pres ν hν (bandStage g.ratioNode j) p).extractDomain j →
            complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
            binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
            (j ≤ g.ratioNode.val →
              200 ≤ ‖(fastPoleRatio g (fastExtension D)).value
                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)‖ ∧
              -(9 / 32 * ‖(fastPoleRatio g (fastExtension D)).value
                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)‖) ≤
                ((fastPoleRatio g (fastExtension D)).value
                  ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)).re ∧
              (fastPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value
                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)) delta ∧
              ‖(fastPoleRatio g (fastExtension D)).value
                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)‖ ≤ W) →
            (∀ t, (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Current j t →
              ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x‖ ≤
                ρ * (delta / W) ^ Np / 4) →
            (∀ t, ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).shifted (j + 1) t x‖ ≤ W) →
            ‖(pres ν hν (bandStage g.ratioNode j) p).extract j hj.le α x -
                ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                  (pres ν hν (bandStage g.ratioNode j) p).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
              Cst * M * delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw *
                ∑ q ∈ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).droppedPairs j hj α cut
                    ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).transitionDegree j hj α cut),
                  ‖Complex.exp (-((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).nodeExponent j hj
                    (q.1 + q.2) : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
  classical
  dsimp only []
  intro ν hν j hj hlead hret α cut
  by_cases hratio : g.ratioNode.val < j
  · by_cases hbefore : j < g.retirementNode.val
    · let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
      let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
      obtain ⟨M₀, hM₀, hval⟩ := fastValue_true_uniform_bound g Φ κ word ν
      obtain ⟨Nw, Cst, hCst, hrooms⟩ :=
        (FlagPresentation.extract_transition_bound_deg_rooms P j hj α cut).2
      let ρ : ℝ := min 1 ((3 / 4) * κ.slot)
      have hρpos : 0 < ρ := lt_min (by norm_num) (mul_pos (by norm_num) κ.slot_pos)
      have hρle : ρ ≤ 1 := min_le_left _ _
      have hρslot : ρ ≤ (3 / 4) * κ.slot := min_le_right _ _
      refine ⟨Nw, 0, Cst, ρ, M₀, hCst, hρpos, hρle, ?_⟩
      intro p terms htermsCut htermsCover x W delta hW _hδ _hδ1 hx _hball hbin _hside harg hshift
      have hband : bandStage g.ratioNode j = true := by
        simpa [bandStage, decide_eq_true_iff] using hratio
      have hfirst := fast_inverse_slot_firstIndex g ν hν
      have hnotEj : ¬ P.Early j i0 := by
        unfold FlagPresentation.Early
        rw [hfirst]
        omega
      have hnotE1 : ¬ P.Early (j + 1) i0 := by
        unfold FlagPresentation.Early
        rw [hfirst]
        omega
      let narrow := fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
        κ.parameter ν true p
      let wide := fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
        κ.parameter ν true p
      let v := fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p
      have hvWide : AnalyticOnNhd ℂ v wide := fastValue_analytic_wide g Φ κ word ν true p
      have hwide : IsOpen wide := fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot
        κ.amplitude κ.state κ.parameter ν true p
      have hnarrow : IsOpen narrow := fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot
        κ.amplitude κ.state κ.parameter ν true p
      have hvNarrow : AnalyticOnNhd ℂ v narrow :=
        AnalyticOnNhd.mono hvWide
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
            κ.parameter ν true p)
      have hxT : x ∈ (P.withRoomValue narrow hnarrow v hvNarrow).extractDomain j := by
        simpa [hband, P, v, narrow, hnarrow, hvNarrow] using hx
      have hptj_mem : P.pointAt j x ∈ narrow := by
        have hxD : complexOrdinaryPart x ∈ (P.withRoomValue narrow hnarrow v hvNarrow).ordinaryDomain ∧
            (P.withRoomValue narrow hnarrow v hvNarrow).pointAt j x ∈
              (P.withRoomValue narrow hnarrow v hvNarrow).room := by
          simpa [FlagPresentation.extractDomain, Set.mem_ofPred_eq] using hxT
        exact hxD.2
      have hptj := hptj_mem
      simp only [narrow, fastPresRoom, Set.mem_setOf_eq] at hptj
      rcases hptj with ⟨hOrd, hAmp, hState, hParam, hSlots, -, -, hFloor⟩
      have hy2j : (P.pointAt j x).2 = complexOrdinaryPart x := by simp [FlagPresentation.pointAt]
      have hy21 : (P.pointAt (j + 1) x).2 = complexOrdinaryPart x := by
        simp [FlagPresentation.pointAt]
      have hc0_ptj : (P.pointAt j x).1 i0 = P.argument i0 x := by
        simp [FlagPresentation.pointAt, hnotEj]
      have hc0_pt1 : (P.pointAt (j + 1) x).1 i0 = P.argument i0 x := by
        simp [FlagPresentation.pointAt, hnotE1]
      let c0 : ℂ := P.argument i0 x
      have hc0_lt : ‖c0‖ < κ.slot := by
        simpa [c0, hc0_ptj] using hSlots i0
      have hc0_le : ‖c0‖ ≤ (2 : ℝ) ^ (2 - p) := by
        simpa [c0, P, i0] using fast_inverse_argument_bin_le g ν hν p x hbin
      have hc0_ne : c0 ≠ 0 := by
        have hmul := fastPoleInverse_mul_scale g ν hν x
        simpa [c0, P, i0] using left_ne_zero_of_mul_eq_one hmul
      have hcenter_slot : ∀ t, ‖(P.pointAt (j + 1) x).1 t‖ < κ.slot := by
        intro t
        by_cases hE : P.Early (j + 1) t
        · have h0 : (P.pointAt (j + 1) x).1 t = 0 := by simp [FlagPresentation.pointAt, hE]
          simpa [h0] using κ.slot_pos
        · have hnotj : ¬ P.Early j t := fun h => hE ((P.early_succ_iff j t).mpr (Or.inl h))
          have hsame : (P.pointAt (j + 1) x).1 t = (P.pointAt j x).1 t := by
            simp [FlagPresentation.pointAt, hE, hnotj]
          simpa [hsame] using hSlots t
      have hcap : κ.slot + ρ ≤ (7 / 4) * κ.slot := by linarith [hρslot]
      have h74le2 : (7 / 4) * κ.slot ≤ 2 * κ.slot := by nlinarith [κ.slot_pos]
      have h74lt2 : (7 / 4) * κ.slot < 2 * κ.slot := by nlinarith [κ.slot_pos]
      let room : Set ((Fin P.count → ℂ) × ComplexSpace n) :=
        {z | (Function.update z.1 i0 c0, z.2) ∈ wide}
      let G : (Fin P.count → ℂ) × ComplexSpace n → ℂ :=
        fun z => v (Function.update z.1 i0 c0, z.2)
      have hclamp_cont : Continuous (fun z : (Fin P.count → ℂ) × ComplexSpace n =>
          (Function.update z.1 i0 c0, z.2)) :=
        fast_coord_update_continuous i0 c0
      have hroom : IsOpen room := hwide.preimage hclamp_cont
      have hfreeze : AnalyticOnNhd ℂ (fun X : Fin P.count → ℂ => Function.update X i0 c0)
          Set.univ :=
        fast_coord_update_analytic i0 c0
      have hG : AnalyticOnNhd ℂ G room := by
        intro z hz
        have hclampAt : AnalyticAt ℂ (fun w : (Fin P.count → ℂ) × ComplexSpace n =>
            (Function.update w.1 i0 c0, w.2)) z :=
          AnalyticAt.prod
            (AnalyticAt.comp_of_eq (hfreeze z.1 (Set.mem_univ _)) analyticAt_fst rfl)
            analyticAt_snd
        have hzW : (Function.update z.1 i0 c0, z.2) ∈ wide := by simpa [room] using hz
        exact AnalyticAt.comp_of_eq (hvWide _ hzW) hclampAt rfl
      have hpoly : ∀ y : (Fin P.count → ℂ) × ComplexSpace n,
          y.2 = (P.pointAt (j + 1) x).2 →
          (∀ t, ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ ≤ ρ) →
          y ∈ room ∧ ‖G y‖ ≤ M₀ := by
        intro y hy2 hdist
        let z : (Fin P.count → ℂ) × ComplexSpace n := (Function.update y.1 i0 c0, y.2)
        have hz2 : z.2 = complexOrdinaryPart x := by simpa [z, hy2] using hy21
        have hslot74 : ∀ t, ‖z.1 t‖ ≤ (7 / 4) * κ.slot := by
          intro t
          by_cases ht : t = i0
          · subst ht
            have hz0 : z.1 i0 = c0 := by
              change (Function.update y.1 i0 c0) i0 = c0
              exact Function.update_self i0 c0 y.1
            rw [hz0]
            exact hc0_lt.le.trans (by nlinarith [κ.slot_pos])
          · have hz1 : z.1 t = y.1 t := by
              change (Function.update y.1 i0 c0) t = y.1 t
              exact Function.update_of_ne ht c0 y.1
            rw [hz1]
            have hyeq : y.1 t = (P.pointAt (j + 1) x).1 t +
                (y.1 t - (P.pointAt (j + 1) x).1 t) := by ring
            have hle : ‖y.1 t‖ ≤ ‖(P.pointAt (j + 1) x).1 t‖ +
                ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ := by
              conv_lhs => rw [hyeq]
              exact norm_add_le _ _
            have hlt : ‖(P.pointAt (j + 1) x).1 t‖ +
                ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ < κ.slot + ρ :=
              add_lt_add_of_lt_of_le (hcenter_slot t) (hdist t)
            exact le_of_lt (lt_of_le_of_lt hle (lt_of_lt_of_le hlt hcap))
        have hslot2 : ∀ t, ‖z.1 t‖ ≤ 2 * κ.slot := fun t => (hslot74 t).trans h74le2
        have hOrdZ : z.2 ∈ (fastChartData A).ordinaryDomain := by simpa [hz2, hy2j] using hOrd
        have hAmp74 : ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) z.2)‖ ≤
            (7 / 4) * κ.amplitude := by
          have hA : ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) z.2)‖ < κ.amplitude := by
            simpa [hz2, hy2j] using hAmp
          exact hA.le.trans (by nlinarith [κ.amplitude_pos])
        have hState74 : ‖(fastCoefficientPoint (fastChartData A) z.2).2.2.1‖ <
            (7 / 4) * κ.state := by
          have hS : ‖(fastCoefficientPoint (fastChartData A) z.2).2.2.1‖ < κ.state := by
            simpa [hz2, hy2j] using hState
          exact hS.trans (by nlinarith [κ.state_pos])
        have hParam74 : ‖(fastCoefficientPoint (fastChartData A) z.2).2.2.2 -
            complexify S.parameterCenter‖ < (7 / 4) * κ.parameter := by
          have hP : ‖(fastCoefficientPoint (fastChartData A) z.2).2.2.2 -
              complexify S.parameterCenter‖ < κ.parameter := by
            simpa [hz2, hy2j] using hParam
          exact hP.trans (by nlinarith [κ.parameter_pos])
        have hFloorZ : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) z.2‖ := by
          simpa [hz2, hy2j] using hFloor
        have hz_inv : z.1 i0 = c0 := by
          change (Function.update y.1 i0 c0) i0 = c0
          exact Function.update_self i0 c0 y.1
        have hinv_le : ‖z.1 i0‖ ≤ (2 : ℝ) ^ (2 - p) := by simpa [hz_inv] using hc0_le
        have hinv_ne : z.1 i0 ≠ 0 := by simpa [hz_inv] using hc0_ne
        have hgev := fast_frozen_inverse_gevrey g Φ κ p z hslot2 hFloorZ hinv_le hinv_ne
        have hvalz : ‖v z‖ ≤ M₀ :=
          hval p z hOrdZ hAmp74 hState74 hParam74 hslot74 hFloorZ hgev
        have hnum_ne : g.ratioUnit (fastExtension D) z.2 *
            (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t z.2 * z.1 t) ≠ 0 := by
          let Qratio := fastPoleRatio g (fastExtension D)
          have hcorr := fastPoleRatio_corrections_small g Φ κ (fastExtension D) z.1 hslot2 z.2
          have hnum_le : ‖∑ t, Qratio.numerator t z.2 * z.1 t‖ ≤ 1 / 4 := by
            simpa [Qratio] using hcorr.1
          have hfactor_ne : (1 : ℂ) + ∑ t, Qratio.numerator t z.2 * z.1 t ≠ 0 := by
            intro h0
            have hnorm0 : ‖(1 : ℂ) + ∑ t, Qratio.numerator t z.2 * z.1 t‖ = 0 := by simp [h0]
            have hsub := norm_sub_norm_le (1 : ℂ) (-∑ t, Qratio.numerator t z.2 * z.1 t)
            have hge : (1 : ℝ) - ‖∑ t, Qratio.numerator t z.2 * z.1 t‖ ≤
                ‖(1 : ℂ) + ∑ t, Qratio.numerator t z.2 * z.1 t‖ := by
              simpa [sub_neg_eq_add] using hsub
            linarith
          have hunit_ne : g.ratioUnit (fastExtension D) z.2 ≠ 0 := by
            intro h0
            have : ‖g.ratioUnit (fastExtension D) z.2‖ = 0 := by simp [h0]
            linarith [hFloorZ, κ.cutoff_pos]
          simpa [Qratio] using mul_ne_zero hunit_ne hfactor_ne
        have hzwide : z ∈ wide := by
          simp only [wide, fastPresWideRoom, Set.mem_setOf_eq]
          refine ⟨hOrdZ, ?_, ?_, ?_, ?_, hnum_ne, ?_, hFloorZ⟩
          · exact lt_of_le_of_lt hAmp74 (by nlinarith [κ.amplitude_pos])
          · exact hState74.trans (by nlinarith [κ.state_pos])
          · exact hParam74.trans (by nlinarith [κ.parameter_pos])
          · intro t
            exact lt_of_le_of_lt (hslot74 t) h74lt2
          · intro hs
            cases hs
        refine ⟨?_, ?_⟩
        · simpa [room, z] using hzwide
        · dsimp [G, z]
          exact hvalz
      have hargρ : ∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρ / 4 := by
        intro t ht
        simpa [pow_zero, mul_one] using harg t ht
      have hbound := hrooms room hroom G hG terms htermsCut htermsCover x M₀ ρ W
        hρpos hρle hW hpoly hargρ hshift
      have hptj_wide : P.pointAt j x ∈ wide :=
        fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
          κ.parameter ν true p hptj_mem
      have hsame1 : (P.pointAt (j + 1) x).1 = Function.update (P.pointAt (j + 1) x).1 i0 c0 :=
        Function.eq_update_self_iff.mpr (by simpa [c0] using hc0_pt1)
      have hpt1_wide : P.pointAt (j + 1) x ∈ wide := by
        have hdist0 : ∀ t, ‖(P.pointAt (j + 1) x).1 t - (P.pointAt (j + 1) x).1 t‖ ≤ ρ := by
          intro t
          simp
          exact hρpos.le
        have hmem := (hpoly (P.pointAt (j + 1) x) rfl hdist0).1
        have hupd : Function.update (P.pointAt (j + 1) x).1 i0 c0 = (P.pointAt (j + 1) x).1 :=
          hsame1.symm
        simpa [room, hupd] using hmem
      have hexj := fast_extract_freeze P hwide hvWide i0 c0 hroom hG hnarrow hvNarrow j hj.le α x
        hnotEj (by simpa [c0] using hc0_ptj) hptj_wide
      have hex1 (a : ℝ) := fast_extract_freeze P hwide hvWide i0 c0 hroom hG hnarrow hvNarrow
        (j + 1) hj (Fin.snoc α a) x hnotE1 (by simpa [c0] using hc0_pt1) hpt1_wide
      have hextract_diff :
          ‖(P.withRoomValue narrow hnarrow v hvNarrow).extract j hj.le α x -
              ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                (P.withRoomValue narrow hnarrow v hvNarrow).extract (j + 1) hj (Fin.snoc α a) x‖ =
          ‖(P.withRoomValue room hroom (fun z => v (Function.update z.1 i0 c0, z.2)) hG).extract
                j hj.le α x -
              ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                (P.withRoomValue room hroom (fun z => v (Function.update z.1 i0 c0, z.2)) hG).extract
                  (j + 1) hj (Fin.snoc α a) x‖ := by
        have hR : ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
              (P.withRoomValue narrow hnarrow v hvNarrow).extract (j + 1) hj (Fin.snoc α a) x =
            ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
              (P.withRoomValue room hroom (fun z => v (Function.update z.1 i0 c0, z.2)) hG).extract
                (j + 1) hj (Fin.snoc α a) x := by
          refine Finset.sum_congr rfl fun a _ha => ?_
          exact congrArg
            (fun s => Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) * s) (hex1 a)
        have hsub :
            (P.withRoomValue narrow hnarrow v hvNarrow).extract j hj.le α x -
                ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                  (P.withRoomValue narrow hnarrow v hvNarrow).extract (j + 1) hj (Fin.snoc α a) x =
              (P.withRoomValue room hroom (fun z => v (Function.update z.1 i0 c0, z.2)) hG).extract
                  j hj.le α x -
                ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                  (P.withRoomValue room hroom (fun z => v (Function.update z.1 i0 c0, z.2)) hG).extract
                    (j + 1) hj (Fin.snoc α a) x :=
          congr_arg₂ (· - ·) hexj hR
        rw [hsub]
      have hGeq : (P.withRoomValue room hroom G hG).extract =
          (P.withRoomValue room hroom (fun z => v (Function.update z.1 i0 c0, z.2)) hG).extract :=
        rfl
      have hgoal_pres :
          ‖(P.withRoomValue narrow hnarrow v hvNarrow).extract j hj.le α x -
              ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                (P.withRoomValue narrow hnarrow v hvNarrow).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
            Cst * M₀ * (W / ρ) ^ Nw *
              ∑ q ∈ P.droppedPairs j hj α cut (P.transitionDegree j hj α cut),
                ‖Complex.exp (-(P.nodeExponent j hj (q.1 + q.2) : ℂ) *
                  flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
        rw [hextract_diff, ← hGeq]
        exact hbound
      simpa [hband, P, v, narrow, hnarrow, hvNarrow, pow_zero, mul_one] using hgoal_pres
    · -- The inverse slot is current here, so freezing it would drop a differentiated coordinate.
      have _hjRet : j = g.retirementNode.val := by omega
      let ρ : ℝ := min 1 ((3 / 4) * κ.slot)
      have hρpos : 0 < ρ := lt_min (by norm_num) (mul_pos (by norm_num) κ.slot_pos)
      have hρle : ρ ≤ 1 := min_le_left _ _
      by_cases hnat : ∃ jNat : ℕ, (jNat : ℝ) = ν
      · -- The value is a fixed-degree head plus one inverse-slot power of the tail.
        -- The next band kills that power, and both pieces charge degree-zero dropped pairs.
        let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
        let Ddeg : ℕ := P.transitionDegree j hj α cut
        obtain ⟨NwH, CstH, ρH, MH, hCstH, hMH, hρHpos, hρHle, hhead⟩ :=
          fastRetirementHead_extract_transition g Φ κ word ν hν hnat j hj α cut Ddeg
        obtain ⟨NwT, CstT, ρT, hCstT, hρTpos, hρTle, htail⟩ :=
          fastRetirementTail_extract_charge g Φ κ word ν hν hnat j hj _hjRet α cut Ddeg
        let ρS : ℝ := min ρH ρT
        have hρSpos : 0 < ρS := lt_min hρHpos hρTpos
        have hρSle : ρS ≤ 1 := le_trans (min_le_left ρH ρT) hρHle
        let Nw : ℕ := max NwH NwT
        let Cst : ℝ := CstH * MH + CstT
        have hCst : 0 ≤ Cst := add_nonneg (mul_nonneg hCstH hMH) hCstT
        refine ⟨Nw, 0, Cst, ρS, 1, hCst, hρSpos, hρSle, ?_⟩
        intro p terms htermsCut htermsCover x W delta hW _hδ _hδ1 hx _hball hbin _hside harg hshift
        have hband : bandStage g.ratioNode j = true := by
          simpa [bandStage, decide_eq_true_iff] using hratio
        let narrow := fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
          κ.parameter ν true p
        have hnarrow : IsOpen narrow :=
          fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
            κ.parameter ν true p
        let v := fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p
        have hv : AnalyticOnNhd ℂ v narrow :=
          AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν true p)
            (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
              κ.parameter ν true p)
        have hxT : x ∈ (P.withRoomValue narrow hnarrow v hv).extractDomain j := by
          simpa [hband, P, v, narrow, hnarrow, hv] using hx
        have hptj : P.pointAt j x ∈ narrow := by
          have hxD : complexOrdinaryPart x ∈ (P.withRoomValue narrow hnarrow v hv).ordinaryDomain ∧
              (P.withRoomValue narrow hnarrow v hv).pointAt j x ∈
                (P.withRoomValue narrow hnarrow v hv).room := by
            simpa [FlagPresentation.extractDomain, Set.mem_ofPred_eq] using hxT
          exact hxD.2
        have hpt1 : P.pointAt (j + 1) x ∈ narrow :=
          fast_pointAt_succ_mem_narrow g Φ κ ν hν p j x hptj
        have hW0 : 0 ≤ W := le_trans (by norm_num : (0 : ℝ) ≤ 1) hW
        have hargS : ∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρS / 4 := by
          intro t ht
          simpa [P, pow_zero, mul_one] using harg t ht
        have hargH : ∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρH / 4 := by
          intro t ht
          exact (hargS t ht).trans (div_le_div_of_nonneg_right (min_le_left ρH ρT) (by norm_num))
        have hargT : ∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρT / 4 := by
          intro t ht
          exact (hargS t ht).trans (div_le_div_of_nonneg_right (min_le_right ρH ρT) (by norm_num))
        let i0 := (fastPoleRatio g (fastExtension D)).inverseSlot
        let head : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
          fun y => mixedOutputJet C (fastRetirementHead g Φ κ.gevrey ν p y hnat Ddeg) word 0
        let tail : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
          fun y => mixedOutputJet C (fastRetirementTail g Φ κ.gevrey ν p y hnat Ddeg) word 0
        have hheadN : AnalyticOnNhd ℂ head narrow :=
          (fastRetirementHead_chart_analytic g Φ κ word ν hnat p Ddeg).mono
            (fastPresNarrow_sub_chartRoom g Φ κ ν p)
        have htailN : AnalyticOnNhd ℂ tail narrow :=
          (fastRetirementTail_chart_analytic g Φ κ word ν hnat p Ddeg).mono
            (fastPresNarrow_sub_chartRoom g Φ κ ν p)
        let powTail : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
          fun y => y.1 i0 ^ (Ddeg + 1) * tail y
        have hpow : AnalyticOnNhd ℂ powTail narrow := slotPow_mul_analytic htailN i0 (Ddeg + 1)
        let W74 := fastPresWideRoom g (fastChartData A) Φ κ.cutoff
          (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter) ν true p
        have hW74 : IsOpen W74 :=
          fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff
            (7 / 8 * κ.slot) (7 / 8 * κ.amplitude) (7 / 8 * κ.state) (7 / 8 * κ.parameter)
            ν true p
        have hheadW : AnalyticOnNhd ℂ head W74 :=
          fastRetirementHead_chart_analytic g Φ κ word ν hnat p Ddeg
        have hsplitj :
            (P.withRoomValue narrow hnarrow v hv).extract j hj.le α x =
              (P.withRoomValue narrow hnarrow head hheadN).extract j hj.le α x +
                (P.withRoomValue narrow hnarrow powTail hpow).extract j hj.le α x := by
          simpa [P, narrow, hnarrow, v, hv, i0, head, tail, hheadN, htailN, powTail, hpow] using
            fastRetirement_value_extract_split g Φ κ word ν hν hnat p Ddeg hj.le α x hptj
        have hsplit1 (a : ℝ) :
            (P.withRoomValue narrow hnarrow v hv).extract (j + 1) hj (Fin.snoc α a) x =
              (P.withRoomValue narrow hnarrow head hheadN).extract (j + 1) hj (Fin.snoc α a) x +
                (P.withRoomValue narrow hnarrow powTail hpow).extract (j + 1) hj
                  (Fin.snoc α a) x := by
          simpa [P, narrow, hnarrow, v, hv, i0, head, tail, hheadN, htailN, powTail, hpow] using
            fastRetirement_value_extract_split g Φ κ word ν hν hnat p Ddeg hj (Fin.snoc α a) x hpt1
        have hvan (a : ℝ) (ha : a < cut) :
            (P.withRoomValue narrow hnarrow powTail hpow).extract (j + 1) hj (Fin.snoc α a) x = 0 := by
          simpa [P, narrow, hnarrow, i0, tail, htailN, powTail, hpow] using
            fastRetirement_powTail_vanish g Φ κ word ν hν hnat p Ddeg j hj _hjRet α cut rfl a ha x
              hpt1
        have hagreej :
            (P.withRoomValue narrow hnarrow head hheadN).extract j hj.le α x =
              (P.withRoomValue W74 hW74 head hheadW).extract j hj.le α x :=
          extract_room_agree P hnarrow hW74 hheadN hheadW hj.le α x
        have hagree1 (a : ℝ) :
            (P.withRoomValue narrow hnarrow head hheadN).extract (j + 1) hj (Fin.snoc α a) x =
              (P.withRoomValue W74 hW74 head hheadW).extract (j + 1) hj (Fin.snoc α a) x :=
          extract_room_agree P hnarrow hW74 hheadN hheadW hj (Fin.snoc α a) x
        let Ssum : ℝ := ∑ q ∈ P.droppedPairs j hj α cut (P.transitionDegree j hj α cut),
          ‖Complex.exp (-(P.nodeExponent j hj (q.1 + q.2) : ℂ) *
            flagScales (fastExtension D) x ⟨j, hj⟩)‖
        have hheadLe : ‖(P.withRoomValue W74 hW74 head hheadW).extract j hj.le α x -
              ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                (P.withRoomValue W74 hW74 head hheadW).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
            CstH * MH * (W / ρH) ^ NwH * Ssum :=
          hhead p terms htermsCut htermsCover x W hW hptj hargH hshift
        have htailLe : ‖(P.withRoomValue narrow hnarrow powTail hpow).extract j hj.le α x‖ ≤
            CstT * (W / ρT) ^ NwT * Ssum := by
          simpa [P, narrow, hnarrow, i0, tail, htailN, powTail, hpow, Ssum] using
            htail p x W hW hptj hbin hargT hshift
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
                (P.withRoomValue narrow hnarrow head hheadN).extract (j + 1) hj (Fin.snoc α a) x := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [hsplit1 a, hvan a (htermsCut a ha), add_zero]
          have hsumN : ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                (P.withRoomValue narrow hnarrow head hheadN).extract (j + 1) hj (Fin.snoc α a) x =
              ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                (P.withRoomValue W74 hW74 head hheadW).extract (j + 1) hj (Fin.snoc α a) x := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            exact congrArg
              (fun s => Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) * s)
              (hagree1 a)
          rw [hsplitj, hsumV, hsumN, hagreej]
          ring
        have hbaseS : 1 ≤ W / ρS := (one_le_div hρSpos).mpr ((min_le_left ρH ρT).trans (hρHle.trans hW))
        have hdivH : W / ρH ≤ W / ρS :=
          div_le_div_of_nonneg_left hW0 hρSpos (min_le_left ρH ρT)
        have hdivT : W / ρT ≤ W / ρS :=
          div_le_div_of_nonneg_left hW0 hρSpos (min_le_right ρH ρT)
        have hpowH : (W / ρH) ^ NwH ≤ (W / ρS) ^ Nw := by
          exact (pow_le_pow_left₀ (div_nonneg hW0 hρHpos.le) hdivH NwH).trans
            (pow_le_pow_right₀ hbaseS (Nat.le_max_left NwH NwT))
        have hpowT : (W / ρT) ^ NwT ≤ (W / ρS) ^ Nw := by
          exact (pow_le_pow_left₀ (div_nonneg hW0 hρTpos.le) hdivT NwT).trans
            (pow_le_pow_right₀ hbaseS (Nat.le_max_right NwH NwT))
        have hS0 : 0 ≤ Ssum := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have hheadUp : CstH * MH * (W / ρH) ^ NwH * Ssum ≤ CstH * MH * (W / ρS) ^ Nw * Ssum :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowH (mul_nonneg hCstH hMH)) hS0
        have htailUp : CstT * (W / ρT) ^ NwT * Ssum ≤ CstT * (W / ρS) ^ Nw * Ssum :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowT hCstT) hS0
        have hgoal_pres :
            ‖(P.withRoomValue narrow hnarrow v hv).extract j hj.le α x -
                ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                  (P.withRoomValue narrow hnarrow v hv).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
              Cst * (W / ρS) ^ Nw * Ssum := by
          rw [hdiffEq]
          calc ‖((P.withRoomValue W74 hW74 head hheadW).extract j hj.le α x -
                  ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                    (P.withRoomValue W74 hW74 head hheadW).extract (j + 1) hj (Fin.snoc α a) x) +
                (P.withRoomValue narrow hnarrow powTail hpow).extract j hj.le α x‖
              ≤ ‖(P.withRoomValue W74 hW74 head hheadW).extract j hj.le α x -
                    ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                      (P.withRoomValue W74 hW74 head hheadW).extract (j + 1) hj (Fin.snoc α a) x‖ +
                  ‖(P.withRoomValue narrow hnarrow powTail hpow).extract j hj.le α x‖ :=
                norm_add_le _ _
            _ ≤ CstH * MH * (W / ρH) ^ NwH * Ssum + CstT * (W / ρT) ^ NwT * Ssum :=
                add_le_add hheadLe htailLe
            _ ≤ CstH * MH * (W / ρS) ^ Nw * Ssum + CstT * (W / ρS) ^ Nw * Ssum :=
                add_le_add hheadUp htailUp
            _ = Cst * (W / ρS) ^ Nw * Ssum := by
                dsimp only [Cst]
                ring
        simpa [hband, P, v, narrow, hnarrow, hv, Ssum, pow_zero, mul_one] using hgoal_pres
      · refine ⟨0, 0, 0, ρ, 0, le_rfl, hρpos, hρle, ?_⟩
        intro p terms _htermsCut _htermsCover x W delta _hW _hδ _hδ1 _hx _hball _hbin _hside _harg _hshift
        have hband : bandStage g.ratioNode j = true := by
          simpa [bandStage, decide_eq_true_iff] using hratio
        let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
        let narrow := fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
          κ.parameter ν true p
        have hnarrow : IsOpen narrow :=
          fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
            κ.parameter ν true p
        let v := fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p
        have hvNarrow : AnalyticOnNhd ℂ v narrow :=
          AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν true p)
            (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
              κ.parameter ν true p)
        have hv0 : v = fun _ => (0 : ℂ) := by
          funext y
          exact fastValue_true_zero_of_not_nat g Φ word κ.cutoff κ.gevrey ν p y hnat
        let Qpres := P.withRoomValue narrow hnarrow v hvNarrow
        have hextract (l : ℕ) (hl : l ≤ m) (α' : Space l) :
            Qpres.extract l hl α' x = 0 := by
          dsimp only [Qpres]
          rw [FlagPresentation.extract_eq_sum']
          refine Finset.sum_eq_zero fun β _hβ => ?_
          rw [FlagPresentation.withRoomValue_value P narrow hnarrow v hvNarrow,
            FlagPresentation.withRoomValue_pointAt P narrow hnarrow v hvNarrow,
            FlagPresentation.withRoomValue_shifted P narrow hnarrow v hvNarrow]
          exact mul_eq_zero.mpr
            (Or.inl (smallTaylorCoeff_eq_zero_of_fun hv0 (P.pointAt l x) β))
        have hdiff :
            Qpres.extract j hj.le α x -
                ∑ a ∈ terms,
                  Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                    Qpres.extract (j + 1) hj (Fin.snoc α a) x = 0 := by
          rw [hextract j hj.le α]
          have hsum : ∑ a ∈ terms,
              Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                Qpres.extract (j + 1) hj (Fin.snoc α a) x = 0 := by
            refine Finset.sum_eq_zero fun a _ha => ?_
            rw [hextract (j + 1) hj (Fin.snoc α a)]
            simp
          rw [hsum]
          simp
        have hzeroBound :
            ‖Qpres.extract j hj.le α x -
                ∑ a ∈ terms,
                  Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                    Qpres.extract (j + 1) hj (Fin.snoc α a) x‖ ≤
              (0 : ℝ) * (0 : ℝ) * delta⁻¹ ^ (0 : ℕ) *
                (W / (ρ * delta ^ (0 : ℕ))) ^ (0 : ℕ) *
                  ∑ q ∈ P.droppedPairs j hj α cut (P.transitionDegree j hj α cut),
                    ‖Complex.exp
                        (-(P.nodeExponent j hj (q.1 + q.2) : ℂ) *
                          flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
          rw [hdiff]
          simp
        simpa [hband, P, Qpres, v, narrow, hnarrow, hvNarrow, pow_zero] using hzeroBound
  · -- Before the ratio node the value is a cutoff chart. Off the natural charges it vanishes.
    by_cases hnat : ∃ jNat : ℕ, (jNat : ℝ) = ν
    · -- A natural charge uses the cutoff chart. Its pole margin is the separation of the retained
      -- ratio, so the current-argument polydisc shrinks with that separation.
      have hjk : j ≤ g.ratioNode.val := Nat.le_of_not_lt hratio
      obtain ⟨Nw, Np, Cst, ρ, M, hCst, hρpos, hρle, hmain⟩ :=
        fastBin_false_at g Φ κ word ν hν j hj hjk α cut
      refine ⟨Nw, Np, Cst, ρ, M, hCst, hρpos, hρle, ?_⟩
      intro p terms htermsCut htermsCover x W delta hW hδ hδ1 hx hball hbin hside harg hshift
      have hband : bandStage g.ratioNode j = false := by
        simp only [bandStage]
        exact decide_eq_false hratio
      obtain ⟨h200, hsec, hsep, hCW⟩ := hside hjk
      have hxroom : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x ∈
          fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p := by
        have h2 := hx.2
        rw [hband] at h2
        exact h2
      have hres := hmain p terms htermsCut htermsCover x W delta hW hδ hδ1 hxroom hball hbin h200 hsec hsep
        hCW harg hshift
      simpa only [hband] using hres
    · let ρ : ℝ := min 1 ((3 / 4) * κ.slot)
      have hρpos : 0 < ρ := lt_min (by norm_num) (mul_pos (by norm_num) κ.slot_pos)
      have hρle : ρ ≤ 1 := min_le_left _ _
      refine ⟨0, 0, 0, ρ, 0, le_rfl, hρpos, hρle, ?_⟩
      intro p terms _htermsCut _htermsCover x W delta _hW _hδ _hδ1 _hx _hball _hbin _hside _harg _hshift
      have hband : bandStage g.ratioNode j = false := by
        simp only [bandStage]
        exact decide_eq_false hratio
      let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
      let narrow := fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
        κ.parameter ν false p
      have hnarrow : IsOpen narrow :=
        fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
          κ.parameter ν false p
      let v := fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p
      have hvNarrow : AnalyticOnNhd ℂ v narrow :=
        AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν false p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
            κ.parameter ν false p)
      have hv0 : v = fun _ => (0 : ℂ) := by
        funext y
        exact fastValue_zero_of_not_nat g Φ word κ.cutoff κ.gevrey ν false p y hnat
      let Qpres := P.withRoomValue narrow hnarrow v hvNarrow
      have hextract (l : ℕ) (hl : l ≤ m) (α' : Space l) :
          Qpres.extract l hl α' x = 0 := by
        dsimp only [Qpres]
        rw [FlagPresentation.extract_eq_sum']
        refine Finset.sum_eq_zero fun β _hβ => ?_
        rw [FlagPresentation.withRoomValue_value P narrow hnarrow v hvNarrow,
          FlagPresentation.withRoomValue_pointAt P narrow hnarrow v hvNarrow,
          FlagPresentation.withRoomValue_shifted P narrow hnarrow v hvNarrow]
        exact mul_eq_zero.mpr
          (Or.inl (smallTaylorCoeff_eq_zero_of_fun hv0 (P.pointAt l x) β))
      have hdiff :
          Qpres.extract j hj.le α x -
              ∑ a ∈ terms,
                Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                  Qpres.extract (j + 1) hj (Fin.snoc α a) x = 0 := by
        rw [hextract j hj.le α]
        have hsum : ∑ a ∈ terms,
            Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
              Qpres.extract (j + 1) hj (Fin.snoc α a) x = 0 := by
          refine Finset.sum_eq_zero fun a _ha => ?_
          rw [hextract (j + 1) hj (Fin.snoc α a)]
          simp
        rw [hsum]
        simp
      have hzeroBound :
          ‖Qpres.extract j hj.le α x -
              ∑ a ∈ terms,
                Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                  Qpres.extract (j + 1) hj (Fin.snoc α a) x‖ ≤
            (0 : ℝ) * (0 : ℝ) * delta⁻¹ ^ (0 : ℕ) *
              (W / (ρ * delta ^ (0 : ℕ))) ^ (0 : ℕ) *
                ∑ q ∈ P.droppedPairs j hj α cut (P.transitionDegree j hj α cut),
                  ‖Complex.exp
                      (-(P.nodeExponent j hj (q.1 + q.2) : ℂ) *
                        flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
        rw [hdiff]
        simp
      simpa [hband, P, Qpres, v, narrow, hnarrow, hvNarrow, pow_zero] using hzeroBound

/-- After the bin node, a point whose ordinary part lies in the `3/2` chart ball and whose late arguments are at most half
the slot radius lies in the room of every bin. Source: `08-mixed.tex:1138–1183,1206–1210`. -/
private theorem fastBin_true_room {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (j : ℕ)
    (x : ComplexSpace (n + k))
    (hxo : complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain)
    (hxb : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * κ.radius))
    (harg : ∀ t, ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t →
      ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x‖ ≤ κ.slot / 2) :
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x ∈
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p := by
  classical
  set B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with hB
  have hr := κ.slot_pos
  have hslot : ∀ t, ‖(B.pointAt j x).1 t‖ ≤ κ.slot / 2 := by
    intro t
    by_cases he : B.Early j t
    · have h0 : (B.pointAt j x).1 t = 0 := by simp [FlagPresentation.pointAt, he]
      rw [h0, norm_zero]; positivity
    · have h1 : (B.pointAt j x).1 t = B.argument t x := by simp [FlagPresentation.pointAt, he]
      rw [h1]; exact harg t he
  have hsmall := (fastPoleRatio_corrections_small g Φ κ (fastExtension D) (B.pointAt j x).1
    (fun t => by linarith [hslot t]) (complexOrdinaryPart x)).1
  have hxb2 : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) hxb
  obtain ⟨hamp, hst, hpar⟩ := κ.ball_cover (complexOrdinaryPart x) hxb2
  have hunitLow := fastRatioUnit_lower_ball g Φ κ (complexOrdinaryPart x) (Metric.ball_subset_closedBall hxb)
  have hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ :=
    fastRatioUnit_room_floor κ hunitLow
  have hunit : g.ratioUnit (fastExtension D) (complexOrdinaryPart x) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfloor
    linarith [κ.cutoff_pos]
  have hne : g.ratioUnit (fastExtension D) (complexOrdinaryPart x) *
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart x) *
        (B.pointAt j x).1 t) ≠ 0 := by
    refine mul_ne_zero hunit ?_
    intro h0
    have h1 : ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart x) *
        (B.pointAt j x).1 t = -1 := by linear_combination h0
    rw [h1, norm_neg, norm_one] at hsmall
    norm_num at hsmall
  exact ⟨hxo, hamp, hst, hpar, fun t => lt_of_le_of_lt (hslot t) (by linarith), hne, (fun h => by cases h),
    hfloor⟩

/-- Before the bin node, a point whose ordinary part lies in the `3/2` chart ball, in the bin, with small late arguments,
at which the retained ratio is at least `200`, in the sector `Re ≥ -(9/32) ‖·‖`, `δ`-separated, and whose damping argument
is at most `δ / (8 M)` (`M` the fiber order), lies in the room of the bin. Source: `08-mixed.tex:544–570,646–675,791–815`. -/
private theorem fastBin_false_room {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (j : ℕ)
    (hjk : j ≤ g.ratioNode.val) (x : ComplexSpace (n + k)) (δ : ℝ) (hδ : 0 < δ)
    (hxo : complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain)
    (hxb : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * κ.radius))
    (hbin : binModulus (fastExtension D) g.ratioNode x ∈ binRange p)
    (harg : ∀ t, ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t →
      ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x‖ ≤ κ.slot / 2)
    (hC200 : 200 ≤ ‖(fastPoleRatio g (fastExtension D)).value
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)‖)
    (hsec : -(9 / 32 * ‖(fastPoleRatio g (fastExtension D)).value
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)‖) ≤
      ((fastPoleRatio g (fastExtension D)).value
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)).re)
    (hsep : (fastPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)) δ)
    (hdet : ‖fastSlotAt g ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x).1
      .shift trivial‖ ≤ δ / (8 * (fastFiberOrder ν : ℝ))) :
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x ∈
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p := by
  classical
  set B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with hB
  set Q := fastPoleRatio g (fastExtension D) with hQ
  set c : ℂ := Q.value (B.pointAt j x) with hc
  have hr := κ.slot_pos
  have hT := fastBin_true_room g Φ κ ν hν p j x hxo hxb harg
  simp only [fastPresRoom, Set.mem_setOf_eq] at hT
  obtain ⟨hOrd, hAmp, hState, hParam, hSlots, hnum, -, hfloor⟩ := hT
  have hslot2 : ∀ t, ‖(B.pointAt j x).1 t‖ ≤ 2 * κ.slot := fun t => (hSlots t).le.trans (by linarith)
  obtain ⟨hReg, hlow, -⟩ := fastRatio_norm_bounds g Φ κ ν hν j x hjk hslot2
  have hcLower : 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) ≤ ‖c‖ := by
    have hunit := fastRatioUnit_lower_ball g Φ κ (complexOrdinaryPart x) (Metric.ball_subset_closedBall hxb)
    have hu : 4096 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ :=
      κ.cutoff_small.trans hunit
    have hZ : (2 : ℝ) ^ (p - 2) ≤ ‖flagScales (fastExtension D) x g.ratioNode‖ := hbin.1
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (p - 2) := (zpow_pos (by norm_num) _).le
    calc 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2)
        ≤ 3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
            ‖flagScales (fastExtension D) x g.ratioNode‖ := by
          gcongr
      _ ≤ ‖c‖ := hlow
  have hcut : 96 * ((fastCutoff κ.cutoff p : ℝ) + 1) ≤ ‖c‖ :=
    fastBin_cutoff_margin κ.cutoff_pos hcLower hC200 (by linarith)
  have hcutpos : (0 : ℝ) < (fastCutoff κ.cutoff p : ℝ) + 1 := by positivity
  have hmarg := fastPoleMargin_of_separated S ν c δ hsep
  have hMf1 : 1 ≤ fastFiberOrder ν := le_max_right _ _
  have hMfpos : (0 : ℝ) < fastFiberOrder ν := by exact_mod_cast (show 0 < fastFiberOrder ν by omega)
  have hfree : ∀ z : ℂ, ‖z‖ ≤ 2 * ‖fastSlotAt g (B.pointAt j x).1 .shift trivial‖ →
      mixedChartPoleFree S (fastFiberOrder ν) c z := by
    intro z hz μ l hl hlM h0
    have hm := hmarg μ l hl hlM
    have hLM : (l.natAbs : ℝ) ≤ fastFiberOrder ν := by exact_mod_cast hlM
    have hnl : ‖(l : ℂ)‖ = (l.natAbs : ℝ) := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    have hrw : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - 0) = (l : ℂ) * z := by
      linear_combination h0
    rw [hrw, norm_mul, hnl] at hm
    have hz' : ‖z‖ ≤ δ / (4 * (fastFiberOrder ν : ℝ)) := by
      have h2 : 2 * (δ / (8 * (fastFiberOrder ν : ℝ))) = δ / (4 * (fastFiberOrder ν : ℝ)) := by
        field_simp; ring
      linarith
    have hprod : (l.natAbs : ℝ) * ‖z‖ ≤ (fastFiberOrder ν : ℝ) * (δ / (4 * (fastFiberOrder ν : ℝ))) :=
      mul_le_mul hLM hz' (norm_nonneg _) (by positivity)
    have hMδ : (fastFiberOrder ν : ℝ) * (δ / (4 * (fastFiberOrder ν : ℝ))) = δ / 4 := by field_simp
    linarith
  have hfree0 : mixedChartPoleFree S (fastFiberOrder ν) c 0 :=
    hfree 0 (by rw [norm_zero]; positivity)
  have hcpos : 0 < ‖c‖ := by linarith
  refine ⟨hOrd, hAmp, hState, hParam, hSlots, hnum, fun _ => ⟨hReg, ?_, hfree⟩, hfloor⟩
  refine ⟨by linarith, ?_, by simp, ?_, hfree0, hfree0⟩
  · have : -‖c‖ / 2 < -(9 / 32 * ‖c‖) := by linarith
    exact lt_of_lt_of_le this hsec
  · exact lt_of_lt_of_le hParam (by linarith [κ.parameter_pos])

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

/- Proof. The constants come from the point estimate `fastPreChart_bin_transition_estimate_at` (`N := transitionDegree`,
its dropped-pair conjunct from `FlagPresentation.extract_transition_bound_deg_rooms`), with `Np := Np₁ + 1` and
`ρ ≤ ρ₁ / (8 · 4^Np₁)`. On the ball of radius `poleCauchyRadius m Np C₀ ε₀ 0 W 0 δ` the motions
(`fastPoint_motion`, `fastLateArgument_relative_motion`, `fastRatio_relative_motion`, `fastShifted_relative_motion_FastShiftedMotion`)
move the late arguments by at most `ε₀ (δ/W)^Np` times their total size, the shifted bases by at most `W`, and the
retained ratio by at most `δ / (2 M)` relatively to its size (`M` the fiber order), so at every ball point the room holds
(`fastBin_true_room`, `fastBin_false_room`; on the meromorphic bands the detuning premise gives the pole-free disc with
margin `max δ δ'`), and the premises of the point estimate hold with `2 W` and `δ / 2`; the powers of two go into `Cst`
(`fastBin_ball_arith`). Source: `08-mixed.tex:589–597,646–675,1152–1183,1299–1303`. -/
set_option maxHeartbeats 8000000 in
/-- Uniform fixed-degree transition tails on the actual bin domains, on a ball about a centre that carries the premises
(field `bin_transition_estimate`). Source: `08-mixed.tex:646–675,1152–1183,1299–1303`. -/
theorem fastPreChart_bin_transition_estimate (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    let pres := fun (ν : ℝ) (hν : 0 ≤ ν) (st : Bool) (p : ℤ) =>
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν st p)
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν st p)
        (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν st p)
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν st p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν st p));
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m),
      (g.leadingNode 1).val < j → j < g.retirementNode.val + 1 → ∀ (α : Space j) (cut : ℝ),
      ∃ (N Nw Np : ℕ) (Cst ρ M C₀ ε₀ e₀ : ℝ), 0 ≤ Cst ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 < e₀ ∧
        (∀ q ∈ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).droppedPairs j hj α cut N,
          cut ≤ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).nodeExponent j hj (q.1 + q.2)) ∧
        ∀ (p : ℤ) (terms : Finset ℝ), (∀ a ∈ terms, a < cut) →
          (∀ a, a < cut → (∃ β, (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Matches (j + 1) hj (Fin.snoc α a) β) → a ∈ terms) →
          ∀ (x₀ : ComplexSpace (n + k)) (W delta : ℝ), 1 ≤ W → 0 < delta → delta ≤ 1 →
            x₀ ∈ (pres ν hν (bandStage g.ratioNode j) p).extractDomain j →
            complexOrdinaryPart x₀ ∈ κ.box →
            (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
            (j ≤ g.ratioNode.val → (fastPoleRatio g (fastExtension D)).Regular ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀) ∧
              poleRatioSector (1 / 256) ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀)) ∧
              (fastPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀)) delta ∧
              ‖(fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀)‖ ≤ W ∧
              ∃ delta' : ℝ, 0 < delta' ∧
              (fastPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀)) delta' ∧
              fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j x₀ ≤ e₀ * delta') →
            (∀ t, ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t → ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x₀‖ ≤ e₀) →
            (∀ t, (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Current j t → ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x₀‖ ≤ ρ * (delta / W) ^ Np / 4) →
            (∀ t, ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).shifted (j + 1) t x₀‖ ≤ W) →
            ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m Np C₀ ε₀ 0 W 0 delta),
            binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
            x ∈ (pres ν hν (bandStage g.ratioNode j) p).extractDomain j ∧
            ‖(pres ν hν (bandStage g.ratioNode j) p).extract j hj.le α x -
                ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (fastExtension D) x ⟨j, hj⟩) *
                  (pres ν hν (bandStage g.ratioNode j) p).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
              Cst * M * delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw *
                ∑ q ∈ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).droppedPairs j hj α cut N,
                  ‖Complex.exp (-((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).nodeExponent j hj (q.1 + q.2) : ℂ) *
                    flagScales (fastExtension D) x ⟨j, hj⟩)‖ := by
  classical
  dsimp only []
  intro ν hν j hj hlead hret α cut
  set P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with hP
  set Q := fastPoleRatio g (fastExtension D) with hQ
  obtain ⟨Nw₁, Np₁, Cst₁, ρ₁, M₁, hCst₁, hρ₁, hρ₁1, hat⟩ :=
    fastPreChart_bin_transition_estimate_at h g Φ κ word ν hν j hj hlead hret α cut
  have hdrop := (FlagPresentation.extract_transition_bound_deg_rooms P j hj α cut).1
  obtain ⟨Ca, _Ka, _κa, _ca, hCa, _hKa, _hκa, _hca, hmotA⟩ := fastPoint_motion g Φ κ ν hν
  obtain ⟨Cb, κ₄, hCb, hκ₄, hmotB⟩ := fastLateArgument_relative_motion g Φ κ ν hν
  obtain ⟨Cc, κ₅, ε₁, hCc, hκ₅, hε₁, hmotC⟩ := fastRatio_relative_motion g Φ κ ν hν
  obtain ⟨Cd, κ₆, hCd, hκ₆, hmotD⟩ := fastShifted_relative_motion_FastShiftedMotion g Φ κ ν hν
  have hslot := κ.slot_pos
  set Mf : ℝ := (fastFiberOrder ν : ℝ) with hMf
  have hMf1 : (1 : ℝ) ≤ Mf := by
    show (1 : ℝ) ≤ (fastFiberOrder ν : ℝ)
    exact_mod_cast (le_max_right _ _ : 1 ≤ fastFiberOrder ν)
  have hMf0 : 0 < Mf := lt_of_lt_of_le one_pos hMf1
  set card : ℝ := (P.count : ℝ) with hcard
  have hcard0 : 0 ≤ card := Nat.cast_nonneg _
  set e₀ : ℝ := min (κ.slot / 4) (1 / (32 * Mf)) with he₀
  have he₀pos : 0 < e₀ := lt_min (by positivity) (by positivity)
  have he₀slot : e₀ ≤ κ.slot / 4 := min_le_left _ _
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
  have hpolex5 : j ≤ g.ratioNode.val →
      200 ≤ ‖Q.value (P.pointAt j x)‖ ∧
      -(9 / 32 * ‖Q.value (P.pointAt j x)‖) ≤ (Q.value (P.pointAt j x)).re ∧
      (fastPoleLattices S ν).Separated (Q.value (P.pointAt j x)) (δ / 2) ∧
      ‖Q.value (P.pointAt j x)‖ ≤ 2 * W ∧
      ∀ δ₁ : ℝ, δ ≤ δ₁ → (fastPoleLattices S ν).Separated (Q.value (P.pointAt j x₀)) δ₁ →
        (fastPoleLattices S ν).Separated (Q.value (P.pointAt j x)) (δ₁ / 2) := by
    intro hjk
    obtain ⟨-, hsec₀, hsep₀, hCW₀, -⟩ := hpole hjk
    have h256 := norm_ge_of_poleRatioSector hsec₀
    have hq4 := quarter_sector_of_poleRatioSector hsec₀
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
    have htransfer : ∀ δ₁ : ℝ, δ ≤ δ₁ → (fastPoleLattices S ν).Separated c₀ δ₁ →
        (fastPoleLattices S ν).Separated c (δ₁ / 2) := by
      intro δ₁ hδ₁ hsep₁ i q
      have h0 := hsep₁ i q
      have hmul : ((fastPoleLattices S ν).multiple i) ≤ Mf := by
        show (i.val : ℝ) + 1 ≤ (fastFiberOrder ν : ℝ)
        have : i.val + 1 ≤ fastFiberOrder ν := i.isLt
        exact_mod_cast this
      have hmul0 : 0 ≤ (fastPoleLattices S ν).multiple i := ((fastPoleLattices S ν).multiple_positive i).le
      set Lq : ℂ := (((fastPoleLattices S ν).offset i + (fastPoleLattices S ν).period i * q : ℝ) : ℂ)
      set mu : ℂ := ((fastPoleLattices S ν).multiple i : ℂ)
      have hdecomp : mu * c₀ - Lq = (mu * c - Lq) - mu * (c - c₀) := by ring
      have htri := norm_sub_le (mu * c - Lq) (mu * (c - c₀))
      rw [← hdecomp] at htri
      have hmn : ‖mu * (c - c₀)‖ ≤ δ / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmul0]
        exact (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans hΔ2
      linarith
    refine ⟨by linarith, ?_, ?_, by linarith, htransfer⟩
    · nlinarith [norm_nonneg c₀]
    · intro i q
      have h0 := hsep₀ i q
      have hmul : ((fastPoleLattices S ν).multiple i) ≤ Mf := by
        show (i.val : ℝ) + 1 ≤ (fastFiberOrder ν : ℝ)
        have : i.val + 1 ≤ fastFiberOrder ν := i.isLt
        exact_mod_cast this
      have hmul0 : 0 ≤ (fastPoleLattices S ν).multiple i := ((fastPoleLattices S ν).multiple_positive i).le
      set Lq : ℂ := (((fastPoleLattices S ν).offset i + (fastPoleLattices S ν).period i * q : ℝ) : ℂ)
      set mu : ℂ := ((fastPoleLattices S ν).multiple i : ℂ)
      have hdecomp : mu * c₀ - Lq = (mu * c - Lq) - mu * (c - c₀) := by ring
      have htri := norm_sub_le (mu * c - Lq) (mu * (c - c₀))
      rw [← hdecomp] at htri
      have hmn : ‖mu * (c - c₀)‖ ≤ δ / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmul0]
        exact (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans hΔ2
      linarith
  have hpolex : j ≤ g.ratioNode.val →
      200 ≤ ‖Q.value (P.pointAt j x)‖ ∧
      -(9 / 32 * ‖Q.value (P.pointAt j x)‖) ≤ (Q.value (P.pointAt j x)).re ∧
      (fastPoleLattices S ν).Separated (Q.value (P.pointAt j x)) (δ / 2) ∧
      ‖Q.value (P.pointAt j x)‖ ≤ 2 * W := fun hjk =>
    ⟨(hpolex5 hjk).1, (hpolex5 hjk).2.1, (hpolex5 hjk).2.2.1, (hpolex5 hjk).2.2.2.1⟩
  -- membership at the ball point
  have hmem : x ∈ ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
        (bandStage g.ratioNode j) p)
      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
        (bandStage g.ratioNode j) p)
      (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν (bandStage g.ratioNode j) p)
      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν (bandStage g.ratioNode j) p)
        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
          (bandStage g.ratioNode j) p))).extractDomain j := by
    refine ⟨hxo, ?_⟩
    show P.pointAt j x ∈ fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
      (bandStage g.ratioNode j) p
    by_cases hratio : g.ratioNode.val < j
    · have hband : bandStage g.ratioNode j = true := by
        simpa [bandStage, decide_eq_true_iff] using hratio
      rw [hband]
      exact fastBin_true_room g Φ κ ν hν p j x hxo hxb hargx
    · have hband : bandStage g.ratioNode j = false := by
        simp only [bandStage]
        exact decide_eq_false hratio
      have hjk : j ≤ g.ratioNode.val := Nat.le_of_not_lt hratio
      rw [hband]
      obtain ⟨h200, hsecx, -, -, htrans⟩ := hpolex5 hjk
      obtain ⟨-, -, hsep₀, -, δ', hδ'pos, hsep', hdet'⟩ := hpole hjk
      set δ'' : ℝ := max δ δ' with hδ''
      have hδδ'' : δ ≤ δ'' := le_max_left _ _
      have hδ'δ'' : δ' ≤ δ'' := le_max_right _ _
      have hδ''pos : 0 < δ'' := lt_of_lt_of_le hδ hδδ''
      have hsep'' : (fastPoleLattices S ν).Separated (Q.value (P.pointAt j x₀)) δ'' := by
        rcases le_total δ δ' with hle | hle
        · rw [hδ'', max_eq_right hle]; exact hsep'
        · rw [hδ'', max_eq_left hle]; exact hsep₀
      have hsepx'' := htrans δ'' hδδ'' hsep''
      set tD : Fin P.count := fastSlotEquiv g ⟨FastSlot.shift, trivial⟩ with htD
      have hDx : ‖fastSlotAt g (P.pointAt j x).1 .shift trivial‖ ≤ δ'' / 2 / (8 * Mf) := by
        have hgoal : δ'' / 2 / (8 * Mf) = δ'' / (16 * Mf) := by field_simp; ring
        rw [hgoal]
        show ‖(P.pointAt j x).1 tD‖ ≤ δ'' / (16 * Mf)
        have hmot : ε₀ * τ * K4 ≤ δ'' / (32 * Mf) := by
          calc ε₀ * τ * K4 = (ε₀ * K4) * τ := by ring
            _ ≤ 1 / (32 * Mf) * δ := mul_le_mul hK7 hτδ hτ0 (by positivity)
            _ ≤ 1 / (32 * Mf) * δ'' := mul_le_mul_of_nonneg_left hδδ'' (by positivity)
            _ = δ'' / (32 * Mf) := by ring
        have hhalf : δ'' / (32 * Mf) + δ'' / (32 * Mf) = δ'' / (16 * Mf) := by field_simp; ring
        by_cases hE : P.Early j tD
        · have h0 : (P.pointAt j x).1 tD = 0 := by simp [FlagPresentation.pointAt, hE]
          rw [h0, norm_zero]; positivity
        · have h1 : (P.pointAt j x).1 tD = P.argument tD x := by simp [FlagPresentation.pointAt, hE]
          rw [h1]
          have hm := hmoveB tD hE
          have htri := norm_le_norm_add_norm_sub' (P.argument tD x) (P.argument tD x₀)
          have hD₀ : ‖P.argument tD x₀‖ ≤ δ'' / (32 * Mf) := by
            have h1₀ : (P.pointAt j x₀).1 tD = P.argument tD x₀ := by simp [FlagPresentation.pointAt, hE]
            have hdetEq : fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j x₀ = ‖P.argument tD x₀‖ := by
              show ‖(P.pointAt j x₀).1 tD‖ = _
              rw [h1₀]
            rw [← hdetEq]
            calc fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j x₀ ≤ e₀ * δ' := hdet'
              _ ≤ 1 / (32 * Mf) * δ'' :=
                  mul_le_mul (min_le_right _ _) hδ'δ'' hδ'pos.le (by positivity)
              _ = δ'' / (32 * Mf) := by ring
          linarith
      exact fastBin_false_room g Φ κ ν hν p j hjk x (δ'' / 2) (by positivity) hxo hxb hbin hargx h200 hsecx
        hsepx'' hDx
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
