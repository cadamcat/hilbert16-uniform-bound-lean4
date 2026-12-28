import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.BackgroundBound
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OneRateLayers.Pending.PolarizedJetBound
import Hilbert16.OneRateLayers.Pending.PrefixWeightedRoomGrowth
import Hilbert16.OneRateLayers.Pending.RatioDominanceBelowSide
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixJetIdentity
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableExponentPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogNormAlgebra
import Hilbert16.Retest.PrefixSupport
/-!
# Raw growth of the weighted prefix labels of a stable jet on whole bands

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}


/- Proof sketch. As `stable_prefixLateRoomGrowth_of_ball` (Pending/PrefixLateRoomGrowth.lean, whose sketch applies step by step), with `stablePrefixWeighted_bidisk` in place of `stablePrefixLate_ball` and `complexIndependentJet_bound_of_polarization` (radius `r`, `δ := r / (Nw + 1)`, factor `(2 (Nw + 1) / r)^Nw`) in place of the Cauchy estimate on balls. The new inputs are the lower bound of the leading scale and the bound of the late small arguments at the test input (`W` may be enlarged by the constant `K₁` of `presentation_argument_small`-type bounds: a late argument has first index `f ≥ j` and below the side of band `j` its later scales are dominated by `Re Z_f` (`chart_ratio_dominance_belowSide`, plan side weight `stablePresentationSideWeight`), so its modulus is at most a constant). Let `i := stableLeadNode A`, `σ := stableInverseIndex A`, `K_B` from `exists_background_ball_bound (stableBaseExtension D)` on `ball (complexify b) (stableChartRadius A)` (doubled ball inside the chart data: `ball_stableChartRadius`), and `η := Real.exp (-K_B)`. At a test input `x₀ = (T.test i').input z` (`z` below the side of room `j`, ready): `i` is dependent (`(stablePrimary A).primary_logs`), so `Z_i = exp (∑_l F_il Z_l + B_i)` with `F_il ≠ 0` only for `l ≥ σ` (first index). If `σ = m` the sum is empty and `‖Z_i‖ ≥ exp (-K_B)`. Otherwise put `σ' : Fin m := ⟨σ, _⟩`; the scales at `x₀` are the band determination's (`chartBackground_of_evaluation`, `flagScales_input_eq_scale`), `Re Z_l > 0` for `l ≥ j` (`retained_buffer`), and `chart_ratio_dominance_belowSide σ' Kd hKd T.geometry_error` with `Kd := (∑ l, |F.coefficient i l|) / F.coefficient i σ'` (its side-weight hypothesis is `dependency_dominance` of the test's geometry, `F.leading`; `0 < j.val` since `lead < j`; `j ≤ σ'`) gives `Kd Re Z_l ≤ Re Z_σ'` for `l > σ'`, hence `∑_l F_il Re Z_l ≥ F_iσ' Re Z_σ' - ∑_{l > σ'} |F_il| Re Z_l ≥ 0` and again `‖Z_i x₀‖ ≥ exp (-K_B) = η`. Add the threshold of `chart_ratio_dominance_belowSide` (its expressions are chart comparisons: logarithm or gap expressions, which are family comparisons by `T.logarithm_comparisons`, `T.gap_comparisons`) to `H₀`. -/

private theorem le_foldr_max {α : Type*} (l : List α) (f : α → ℝ) (a : ℝ) {x : α}
    (hx : x ∈ l) : f x ≤ l.foldr (fun y acc => max (f y) acc) a := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih hx).trans (le_max_right _ _)

private theorem foldr_min_le {α : Type*} (l : List α) (f : α → ℝ) (a : ℝ) {x : α}
    (hx : x ∈ l) : l.foldr (fun y acc => min (f y) acc) a ≤ f x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hx)

private theorem le_foldr_max_base {α : Type*} (l : List α) (f : α → ℝ) (a : ℝ) :
    a ≤ l.foldr (fun y acc => max (f y) acc) a := by
  induction l with
  | nil => exact le_rfl
  | cons y ys ih =>
      rw [List.foldr_cons]
      exact ih.trans (le_max_right _ _)

private theorem foldr_min_base_le {α : Type*} (l : List α) (f : α → ℝ) (a : ℝ) :
    l.foldr (fun y acc => min (f y) acc) a ≤ a := by
  induction l with
  | nil => exact le_rfl
  | cons y ys ih =>
      rw [List.foldr_cons]
      exact (min_le_right _ _).trans ih

private theorem foldr_max_nonneg {α : Type*} (l : List α) (f : α → ℝ) {a : ℝ}
    (ha : 0 ≤ a) : 0 ≤ l.foldr (fun y acc => max (f y) acc) a :=
  ha.trans (le_foldr_max_base l f a)

private theorem foldr_min_pos {α : Type*} (l : List α) (f : α → ℝ) {a : ℝ}
    (ha : 0 < a) (hf : ∀ x ∈ l, 0 < f x) :
    0 < l.foldr (fun y acc => min (f y) acc) a := by
  induction l with
  | nil => exact ha
  | cons y ys ih =>
      rw [List.foldr_cons]
      exact lt_min (hf y (by simp)) (ih (fun x hx => hf x (by simp [hx])))

private theorem log_one_add_exp_le (u : ℝ) (hu : 0 ≤ u) :
    Real.log (1 + Real.exp u) ≤ u + 1 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hu1 : 1 ≤ Real.exp u := Real.one_le_exp hu
  calc 1 + Real.exp u ≤ Real.exp u + Real.exp u := by linarith
    _ = 2 * Real.exp u := by ring
    _ ≤ Real.exp 1 * Real.exp u := by nlinarith [Real.exp_pos u]
    _ = Real.exp (u + 1) := by rw [Real.exp_add]; ring

private theorem flagFirstIndex_eq_find {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν = Nat.find h := by
  classical
  rw [flagFirstIndex, dif_pos h]

private theorem flagFirstIndex_lt_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν < m := by
  rw [flagFirstIndex_eq_find h]
  exact (Nat.find_spec h).1

private theorem flagFirstIndex_ne_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    ν ⟨flagFirstIndex ν, flagFirstIndex_lt_of_exists h⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, flagFirstIndex_lt_of_exists h⟩ : Fin m) =
      ⟨Nat.find h, (Nat.find_spec h).1⟩ := Fin.ext (flagFirstIndex_eq_find h)
  rw [hidx]
  exact (Nat.find_spec h).2

private theorem flagFirstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : Fin m}
    (h : l.val < flagFirstIndex ν) : ν l = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l.val, l.isLt, by simpa using hne⟩
  rw [flagFirstIndex_eq_find hex] at h
  exact Nat.find_min hex h ⟨l.isLt, hne⟩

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
      · simp [hzeroHead]
      · rw [exponentOfCoordinates_zero m]
        exact ih (v := Fin.tail v) (j := j')
          (by simpa only [Fin.tail, hj'] using hj) (by
            intro l hl
            apply hzero l.succ
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hl)

private theorem flagFirstIndex_pos_of_exponent {m : ℕ} {ν : Space m}
    (hpos : 0 < exponentOfCoordinates m ν)
    (hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    0 < ν ⟨flagFirstIndex ν, flagFirstIndex_lt_of_exists hex⟩ := by
  have hne : ν ⟨flagFirstIndex ν, flagFirstIndex_lt_of_exists hex⟩ ≠ 0 :=
    flagFirstIndex_ne_of_exists hex
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, flagFirstIndex_lt_of_exists hex⟩) 0 with
    hneg | heq | hgt
  · have hzero : ∀ l : Fin m, l.val < flagFirstIndex ν → ν l = 0 := fun l hl =>
      flagFirstIndex_zero_of_lt hl
    have := exponentOfCoordinates_neg_of_leading (v := ν)
      (j := ⟨flagFirstIndex ν, flagFirstIndex_lt_of_exists hex⟩) hneg hzero
    exact absurd this (not_lt.mpr hpos.le)
  · exact absurd heq hne
  · exact hgt

/-- A positive linear combination of real parts whose leading coefficient at the
first index of an exponent dominates all later terms is nonnegative. -/
private theorem exponent_sum_nonneg {m : ℕ} (ν : Space m) (f : Fin m) (Z : Fin m → ℝ) (K : ℝ)
    (hf : 0 < ν f) (hzero : ∀ l, l.val < f.val → ν l = 0)
    (hZf : 0 ≤ Z f) (hZpos : ∀ l, f < l → 0 ≤ Z l)
    (hK : 0 < K)
    (hdom : ∀ l, f < l → K * Z l ≤ Z f)
    (hsumK : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| ≤ ν f * K) :
    0 ≤ ∑ l, ν l * Z l := by
  classical
  have hterm : ∀ l ∈ Finset.univ.erase f, -(|ν l| * Z l) ≤ ν l * Z l := by
    intro l hl
    have hne : l ≠ f := (Finset.mem_erase.mp hl).1
    by_cases hlt : l.val < f.val
    · rw [hzero l hlt]; simp
    · have hgt : f < l := Fin.lt_def.mpr (by omega)
      have hp : 0 ≤ Z l := hZpos l hgt
      have h1 : -|ν l| ≤ ν l := neg_abs_le _
      rw [show -(|ν l| * Z l) = (-|ν l|) * Z l by ring]
      exact mul_le_mul_of_nonneg_right h1 hp
  have hsum_split : ∑ l, ν l * Z l =
      ν f * Z f + ∑ l ∈ Finset.univ.erase f, ν l * Z l := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ f)]
    ring
  have hneg : -(∑ l ∈ Finset.univ.erase f, |ν l| * Z l) ≤
      ∑ l ∈ Finset.univ.erase f, ν l * Z l := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum hterm
  have habs_eq : ∑ l ∈ Finset.univ.erase f, |ν l| * Z l =
      ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l := by
    have hsub : Finset.univ.filter (f < ·) ⊆ Finset.univ.erase f := by
      intro l hl
      have hgt : f < l := (Finset.mem_filter.mp hl).2
      exact Finset.mem_erase.mpr ⟨ne_of_gt hgt, Finset.mem_univ l⟩
    have h := Finset.sum_sdiff (f := fun l => |ν l| * Z l) hsub
    have hz : ∑ x ∈ Finset.univ.erase f \ Finset.univ.filter (f < ·), |ν x| * Z x = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_sdiff] at hl
      obtain ⟨hl1, hl2⟩ := hl
      have hne : l ≠ f := (Finset.mem_erase.mp hl1).1
      have hnot : ¬ f < l := fun hlt =>
        hl2 (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
      have hlt : l.val < f.val := by
        have hle : l ≤ f := Fin.le_def.mpr (not_lt.mp hnot)
        exact lt_of_le_of_ne (Fin.le_def.mp hle) (fun h => hne (Fin.ext h))
      rw [hzero l hlt]; simp
    linarith [h, hz]
  have hcoef : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l ≤ ν f * Z f := by
    have hstep : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l ≤
        ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * (Z f / K) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hgt : f < l := (Finset.mem_filter.mp hl).2
      have hZl : Z l ≤ Z f / K := by
        rw [le_div_iff₀ hK]
        linarith [hdom l hgt]
      exact mul_le_mul_of_nonneg_left hZl (abs_nonneg _)
    refine hstep.trans ?_
    rw [← Finset.sum_mul]
    have hZk : 0 ≤ Z f / K := div_nonneg hZf hK.le
    refine (mul_le_mul_of_nonneg_right hsumK hZk).trans ?_
    have hcancel : (ν f * K) * (Z f / K) = ν f * Z f := by
      field_simp
    rw [hcancel]
  have h2 : ∑ l ∈ Finset.univ.erase f, |ν l| * Z l ≤ ν f * Z f := by
    rw [habs_eq]; exact hcoef
  linarith [hsum_split, hneg, h2]

/-- The quotient of the later absolute values of a shift exponent by its first
coefficient is the ratio sum of the presentation's side weight. -/
private theorem slope_eq_presentation {m : ℕ} (ν : Space m) (f : Fin m)
    (hf : 0 < ν f) (hzero : ∀ l, l.val < f.val → ν l = 0) :
    (∑ l ∈ Finset.univ.filter (f < ·), |ν l|) / ν f =
      ∑ l, |if l = f then 0 else ν l / ν f| := by
  classical
  rw [Finset.sum_div]
  have h1 : ∀ l ∈ Finset.univ.filter (f < ·), |ν l| / ν f = |ν l / ν f| := by
    intro l _; rw [abs_div, abs_of_pos hf]
  rw [Finset.sum_congr rfl h1]
  have hsub : Finset.univ.filter (f < ·) ⊆ Finset.univ := Finset.subset_univ _
  have hnot : ∑ l ∈ Finset.univ.filter (fun l => ¬ f < l),
      |if l = f then 0 else ν l / ν f| = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl' : ¬ f < l := (Finset.mem_filter.mp hl).2
    have hle : l ≤ f := Fin.le_def.mpr (not_lt.mp hl')
    by_cases heq : l = f
    · rw [if_pos heq]; simp
    · have hlt : l.val < f.val := lt_of_le_of_ne (Fin.le_def.mp hle) (fun h => heq (Fin.ext h))
      rw [if_neg heq, hzero l hlt]; simp
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
    (fun l => f < l) (fun l => |if l = f then 0 else ν l / ν f|)
  rw [hnot, add_zero] at hsplit
  rw [← hsplit]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [if_neg (ne_of_gt (Finset.mem_filter.mp hl).2)]

/-- The first index of the primary combination is its leading node. -/
private theorem stableFirstIndex_primary (A : PrimitiveFlagMap (.stable S C) D) :
    flagFirstIndex (stablePrimary A).coefficient = (stableLeadNode A).val := by
  have hspec := (stablePrimary A).positive_leading.choose_spec
  have hpos : 0 < (stablePrimary A).coefficient (stableLeadNode A) := by
    simpa only [stableLeadNode] using hspec.1
  have hzero : ∀ j, j < stableLeadNode A → (stablePrimary A).coefficient j = 0 := by
    simpa only [stableLeadNode] using hspec.2
  have hex : ∃ l : ℕ, ∃ hl : l < m, (stablePrimary A).coefficient ⟨l, hl⟩ ≠ 0 :=
    ⟨(stableLeadNode A).val, (stableLeadNode A).isLt, by simpa using hpos.ne'⟩
  rw [flagFirstIndex_eq_find hex]
  apply le_antisymm
  · exact Nat.find_min' hex ⟨(stableLeadNode A).isLt, by simpa using hpos.ne'⟩
  · by_contra hnot
    push Not at hnot
    exact (Nat.find_spec hex).2 (by
      have := hzero ⟨Nat.find hex, (Nat.find_spec hex).1⟩ (Fin.lt_def.mpr hnot)
      simpa using this)

/-- The first index of the primary combination minus the leading row is the
leading node. -/
private theorem stableFirstIndex_subRow (A : PrimitiveFlagMap (.stable S C) D) :
    flagFirstIndex (fun l => (stablePrimary A).coefficient l -
      F.coefficient (stableLeadNode A) l) = (stableLeadNode A).val := by
  have hspec := (stablePrimary A).positive_leading.choose_spec
  have hpos : 0 < (stablePrimary A).coefficient (stableLeadNode A) := by
    simpa only [stableLeadNode] using hspec.1
  have hzero : ∀ j, j < stableLeadNode A → (stablePrimary A).coefficient j = 0 := by
    simpa only [stableLeadNode] using hspec.2
  have hA : 0 < (stablePrimary A).coefficient (stableLeadNode A) -
      F.coefficient (stableLeadNode A) (stableLeadNode A) := by
    rw [F.triangular _ _ le_rfl]; simpa using hpos
  have hz : ∀ l : Fin m, l.val < (stableLeadNode A).val →
      (stablePrimary A).coefficient l - F.coefficient (stableLeadNode A) l = 0 := by
    intro l hl
    have h1 : (stablePrimary A).coefficient l = 0 := hzero l (Fin.lt_def.mpr hl)
    have h2 : F.coefficient (stableLeadNode A) l = 0 :=
      F.triangular _ _ (Fin.le_def.mpr (le_of_lt hl))
    rw [h1, h2]; ring
  have hex : ∃ l : ℕ, ∃ hl : l < m,
      (stablePrimary A).coefficient ⟨l, hl⟩ - F.coefficient (stableLeadNode A) ⟨l, hl⟩ ≠ 0 :=
    ⟨(stableLeadNode A).val, (stableLeadNode A).isLt, by simpa using hA.ne'⟩
  rw [flagFirstIndex_eq_find hex]
  apply le_antisymm
  · exact Nat.find_min' hex ⟨(stableLeadNode A).isLt, by simpa using hA.ne'⟩
  · by_contra hnot
    push Not at hnot
    exact (Nat.find_spec hex).2 (by
      have := hz ⟨Nat.find hex, (Nat.find_spec hex).1⟩ hnot
      simpa using this)

/-- The zero-based shift of a flag presentation. -/
private theorem stable_flagShiftFrom_zero {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (ν : Space m) (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 ν x = Complex.exp (-∑ l : Fin m, (ν l : ℂ) * flagScales E x l) := by
  unfold flagShiftFrom
  have : (fun l : Fin m => (if 0 ≤ l.val then (ν l : ℂ) * flagScales E x l else 0)) =
      fun l => (ν l : ℂ) * flagScales E x l := by
    funext l; simp
  rw [this]

/-- The row of the leading node of the stable clock: its first index is below `m`
and carries a positive coefficient, and all earlier coefficients vanish. -/
private theorem stableLeadRow_first (A : PrimitiveFlagMap (.stable S C) D) :
    ∃ (f : Fin m), flagFirstIndex (F.coefficient (stableLeadNode A)) = f.val ∧
      0 < F.coefficient (stableLeadNode A) f ∧
      ∀ (l : Fin m), l.val < f.val → F.coefficient (stableLeadNode A) l = 0 := by
  have hdep : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs (stableLeadNode A) (ne_of_gt (stableLeadCoeff_pos A))
  obtain ⟨j', hij', hpos, hzero⟩ := F.leading (stableLeadNode A) hdep
  have hex : ∃ l : ℕ, ∃ hl : l < m,
      F.coefficient (stableLeadNode A) ⟨l, hl⟩ ≠ 0 :=
    ⟨j'.val, j'.isLt, by simpa using hpos.ne'⟩
  have hfind_le : flagFirstIndex (F.coefficient (stableLeadNode A)) ≤ j'.val := by
    rw [flagFirstIndex_eq_find hex]
    exact Nat.find_min' hex ⟨j'.isLt, by simpa using hpos.ne'⟩
  let f : Fin m := ⟨flagFirstIndex (F.coefficient (stableLeadNode A)),
    flagFirstIndex_lt_of_exists hex⟩
  refine ⟨f, rfl, ?_, ?_⟩
  · rcases lt_or_eq_of_le hfind_le with hlt | heq
    · exact absurd (hzero f (Fin.lt_def.mpr hlt)) (flagFirstIndex_ne_of_exists hex)
    · have hidx : f = j' := Fin.ext heq
      rw [hidx]
      exact hpos
  · intro l hl
    have hl' : l.val < flagFirstIndex (F.coefficient (stableLeadNode A)) := hl
    exact hzero l (Fin.lt_def.mpr (by omega))

/-- The first index of a small argument of the stable presentation: below `m`,
with positive coefficient and vanishing earlier coefficients. -/
private theorem stableExponent_first (A : PrimitiveFlagMap (.stable S C) D) (t : Fin (m + 3)) :
    ∃ (f : Fin m), flagFirstIndex (stableExponent A t) = f.val ∧
      0 < stableExponent A t f ∧
      ∀ (l : Fin m), l.val < f.val → stableExponent A t l = 0 := by
  have hpos := stableExponent_positive A t
  have hne : stableExponent A t = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, stableExponent A t ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  refine ⟨⟨flagFirstIndex (stableExponent A t), flagFirstIndex_lt_of_exists hex⟩, rfl,
    flagFirstIndex_pos_of_exponent hpos hex, ?_⟩
  intro l hl
  exact flagFirstIndex_zero_of_lt hl

set_option maxHeartbeats 1000000 in
/-- On the bands `i < j ≤ σ(i)` the raw jets of a re-evaluated stable jet grow on whole bands below their sides at one constant and threshold of the family: the weighted prefix function is the diagonal restriction of a function holomorphic and bounded by `exp (C Re Z_j)` on bidisks of radius `exp (-C (Re Z_j + L_j))` about the test input (`stablePrefixWeighted_bidisk`; `|q₀|` is bounded below since the leading scale of `f_i` dominates below the side), so its real jets cost `exp (C (Re Z_j + L_j))`, absorbed by the inward buffer. Source: `07-regular.tex:459–526,528–557`. -/
theorem stable_prefixWeightedRoomGrowth_of_bidisk (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    RawRoomGrowthOn T E' fun sign j α =>
      stableLabelPrefix X C A word sign j α ∧ j.val ≤ stableInverseIndex A := by
  classical
  have hm : 0 < m := stableMap_nodes_pos A
  have hρ : 0 < stableChartRadius A := stableChartRadius_pos A
  -- A uniform bound of the chart backgrounds on the ordinary ball.
  have hballE : Metric.ball (complexify b) (2 * stableChartRadius A) ⊆
      (stableBaseExtension D).domain := by
    intro w hw
    exact (ball_stableChartRadius A (Metric.ball_subset_ball (by linarith) hw)).1.1
  obtain ⟨KB₀, hKB₀⟩ := exists_background_ball_bound (stableBaseExtension D) hρ hballE
  let KB : ℝ := max KB₀ 0
  have hKB0 : 0 ≤ KB := le_max_right _ _
  have hKB : ∀ w ∈ Metric.ball (complexify b) (stableChartRadius A), ∀ l,
      ‖(stableChartExtension A).background w l‖ ≤ KB := by
    intro w hw l
    exact (hKB₀ w hw l).trans (le_max_left _ _)
  let η : ℝ := Real.exp (-KB)
  have hη : 0 < η := Real.exp_pos _
  -- The constants of the bidisk estimate at one label.
  let constsAt : (j : Fin m) → (α : Space j.val) →
      (hl : (stableLeadNode A).val < j.val) → (hσ : j.val ≤ stableInverseIndex A) →
      ℝ × ℝ × ℝ × ℝ :=
    fun j α hl hσ =>
      let hq := stablePrefixWeighted_bidisk X C word A j α hl hσ (η := η) hη
      (hq.choose, hq.choose_spec.choose,
        hq.choose_spec.choose_spec.choose,
        hq.choose_spec.choose_spec.choose_spec.choose)
  have hconstsAt : ∀ (j : Fin m) (α : Space j.val)
      (hl : (stableLeadNode A).val < j.val) (hσ : j.val ≤ stableInverseIndex A),
      1 ≤ (constsAt j α hl hσ).1 ∧ 0 < (constsAt j α hl hσ).2.1 ∧
        0 ≤ (constsAt j α hl hσ).2.2.1 ∧ 0 ≤ (constsAt j α hl hσ).2.2.2 ∧
        ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
        ∀ x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val,
          (∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ W) →
          (∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| ≤ s) →
          η ≤ ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ →
          (∀ t, ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j.val t →
            ‖((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤ W) →
            AnalyticOnNhd ℂ (stablePolarizedPrefix X C word A j.val j.isLt.le α)
              (Metric.ball (x₀, star x₀) ((constsAt j α hl hσ).2.1 /
                (((constsAt j α hl hσ).1 * W) ^ (m + 1) *
                  (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖)))) ∧
            (∀ x ∈ Metric.ball x₀ ((constsAt j α hl hσ).2.1 /
                (((constsAt j α hl hσ).1 * W) ^ (m + 1) *
                  (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖))),
              stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α x =
                stablePolarizedPrefix X C word A j.val j.isLt.le α (x, star x)) ∧
            ∀ p ∈ Metric.ball (x₀, star x₀) ((constsAt j α hl hσ).2.1 /
                (((constsAt j α hl hσ).1 * W) ^ (m + 1) *
                  (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖))),
              ‖stablePolarizedPrefix X C word A j.val j.isLt.le α p‖ ≤
                (constsAt j α hl hσ).2.2.1 * Real.exp ((constsAt j α hl hσ).2.2.2 * s) := by
    intro j α hl hσ
    dsimp only [constsAt]
    exact (stablePrefixWeighted_bidisk X C word A j α hl hσ (η := η) hη).choose_spec.choose_spec.choose_spec.choose_spec
  -- The same data made total on labels.
  let consts : Bool × PacketLabel m → ℝ × ℝ × ℝ × ℝ := fun l =>
    if h : l.2.1.val < m then
      if hl : (stableLeadNode A).val < (⟨l.2.1.val, h⟩ : Fin m).val then
        if hσ : (⟨l.2.1.val, h⟩ : Fin m).val ≤ stableInverseIndex A then
          constsAt ⟨l.2.1.val, h⟩ l.2.2 hl hσ
        else (1, 1, 0, 0)
      else (1, 1, 0, 0)
    else (1, 1, 0, 0)
  let Rq : PacketRequest m n k b := (stableRequestPlan X C hC A word R').working
  have hconsts_facts : ∀ l ∈ (requestedMainLabels Rq).toList,
      1 ≤ (consts l).1 ∧ 0 < (consts l).2.1 ∧
        0 ≤ (consts l).2.2.1 ∧ 0 ≤ (consts l).2.2.2 := by
    intro l _
    dsimp only [consts]
    split_ifs with h hl hσ
    · have := hconstsAt ⟨l.2.1.val, h⟩ l.2.2 hl hσ
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
    all_goals exact ⟨le_rfl, one_pos, le_rfl, le_rfl⟩
  let C₀ : ℝ := (requestedMainLabels Rq).toList.foldr (fun l acc => max (consts l).1 acc) 1
  let ε₀ : ℝ := (requestedMainLabels Rq).toList.foldr (fun l acc => min (consts l).2.1 acc) 1
  let M : ℝ := (requestedMainLabels Rq).toList.foldr (fun l acc => max (consts l).2.2.1 acc) 0
  let c : ℝ := (requestedMainLabels Rq).toList.foldr (fun l acc => max (consts l).2.2.2 acc) 0
  have hC₀1 : 1 ≤ C₀ := le_foldr_max_base (requestedMainLabels Rq).toList (fun l => (consts l).1) 1
  have hε₀pos : 0 < ε₀ := foldr_min_pos _ _ one_pos (fun l hl => (hconsts_facts l hl).2.1)
  have hM0 : 0 ≤ M := foldr_max_nonneg (requestedMainLabels Rq).toList (fun l => (consts l).2.2.1) (le_refl (0 : ℝ))
  have hc0 : 0 ≤ c := foldr_max_nonneg (requestedMainLabels Rq).toList (fun l => (consts l).2.2.2) (le_refl (0 : ℝ))
  have hC₀ge : ∀ l ∈ (requestedMainLabels Rq).toList, (consts l).1 ≤ C₀ :=
    fun l hl => le_foldr_max _ (fun l => (consts l).1) 1 hl
  have hε₀le : ∀ l ∈ (requestedMainLabels Rq).toList, ε₀ ≤ (consts l).2.1 :=
    fun l hl => foldr_min_le _ (fun l => (consts l).2.1) 1 hl
  have hMge : ∀ l ∈ (requestedMainLabels Rq).toList, (consts l).2.2.1 ≤ M :=
    fun l hl => le_foldr_max _ (fun l => (consts l).2.2.1) 0 hl
  have hcge : ∀ l ∈ (requestedMainLabels Rq).toList, (consts l).2.2.2 ≤ c :=
    fun l hl => le_foldr_max _ (fun l => (consts l).2.2.2) 0 hl
  -- A constant factor bounding the holomorphic parts of the late arguments.
  have hA₀pos : 0 < stableLeadCoeff A := stableLeadCoeff_pos A
  let Kfac : ℝ := max 1 (max (Real.exp KB / stableLeadCoeff A) (Real.exp (2 * KB)))
  have hKfac1 : 1 ≤ Kfac := le_max_left _ _
  have hKfac0 : 0 < Kfac := lt_of_lt_of_le one_pos hKfac1
  -- Numerical data of the leading row and of the small-argument exponents.
  obtain ⟨σf, hσfEq, hσfPos, hσfZero⟩ := stableLeadRow_first (D := D) A
  let nmax : ℕ := Rq.derivatives.sup List.length
  let Cs : ℝ := ∑ l : Fin m, |F.coefficient (stableLeadNode A) l|
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let ε₀' : ℝ := min ε₀ 1
  have hε₀'pos : 0 < ε₀' := lt_min hε₀pos one_pos
  have hε₀'le : ε₀' ≤ ε₀ := min_le_left _ _
  have hε₀'1 : ε₀' ≤ 1 := min_le_right _ _
  let Aa : ℝ := Real.log (max 1 M) + (nmax : ℝ) *
    (Real.log 2 + Real.log ((nmax : ℝ) + 1) - Real.log ε₀' +
      ((m : ℝ) + 1) * (Real.log C₀ + Real.log Kfac + 1) + KB + 1)
  let cc : ℝ := (nmax : ℝ) * ((m : ℝ) + 1)
  let cs : ℝ := c + (nmax : ℝ) * Cs
  let Kc : ℝ := max cs 0
  obtain ⟨T₀, Ka, hT₀, hKa, habsorb⟩ :=
    exists_log_absorb Aa cc T.commonBound T.commonBound_positive
  let K₀ : ℝ := Kc + Ka
  have hK₀0 : 0 ≤ K₀ := add_nonneg (le_max_right _ _) hKa
  -- Thresholds.
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1
    (T.geometry_error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  let last : Fin m := ⟨m - 1, by omega⟩
  let fIdx : (t : Fin (m + 3)) → Fin m := fun t => (stableExponent_first (D := D) A t).choose
  have hfIdx : ∀ t : Fin (m + 3), flagFirstIndex (stableExponent A t) = (fIdx t).val ∧
      0 < stableExponent A t (fIdx t) ∧
      ∀ (l : Fin m), l.val < (fIdx t).val → stableExponent A t l = 0 :=
    fun t => (stableExponent_first (D := D) A t).choose_spec
  let Slope : (t : Fin (m + 3)) → ℝ := fun t =>
    ∑ l, |if l = fIdx t then 0 else stableExponent A t l / stableExponent A t (fIdx t)|
  have hSlope0 : ∀ t, 0 ≤ Slope t := fun t => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let Hslot : (t : Fin (m + 3)) → RateThreshold m := fun t =>
    (chart_ratio_dominance_belowSide (n := n) (k := k) (b := b) (C := D) (fIdx t)
      (2 * Slope t + 1) (by positivity) T.geometry_error).choose
  have hHslot : ∀ t : Fin (m + 3),
      (∀ e ∈ (Hslot t).comparisons, ChartComparison e) ∧
      ∀ {R'' : PacketRequest m n k b} (Ev : FlagChartExtension D) (Tt : PacketTest F n b R''),
        (∀ sign j z, z ∈ (Tt.geometry.room sign j).domain → ∀ l,
          (Tt.geometry.determination sign j).background z l = Ev.background (Tt.ordinary.value z) l) →
        2 * Slope t + 1 ≤ Tt.geometry.sideWeight →
        (∀ u, Tt.geometry.error.value u ≤ T.geometry_error.value u) →
        ∀ sign (j : Fin m) z, j ≤ fIdx t → 0 < j.val →
          z ∈ (Tt.geometry.room sign j).belowSide → (Hslot t).Ready Tt.path z.re →
          ∀ l, fIdx t < l →
            (2 * Slope t + 1) * (flagScales Ev (Tt.input z) l).re ≤
              (flagScales Ev (Tt.input z) (fIdx t)).re :=
    fun t => (chart_ratio_dominance_belowSide (n := n) (k := k) (b := b) (C := D) (fIdx t)
      (2 * Slope t + 1) (by positivity) T.geometry_error).choose_spec
  let Kd : ℝ := (∑ l ∈ Finset.univ.filter (σf < ·),
      |F.coefficient (stableLeadNode A) l|) / F.coefficient (stableLeadNode A) σf + 1
  have hKd0 : 0 ≤ Kd := add_nonneg (div_nonneg
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) hσfPos.le) zero_le_one
  let Hη : RateThreshold m :=
    (chart_ratio_dominance_belowSide (n := n) (k := k) (b := b) (C := D) σf Kd hKd0
      T.geometry_error).choose
  have hHη : (∀ e ∈ (Hη).comparisons, ChartComparison e) ∧
      ∀ {R'' : PacketRequest m n k b} (Ev : FlagChartExtension D) (Tt : PacketTest F n b R''),
        (∀ sign j z, z ∈ (Tt.geometry.room sign j).domain → ∀ l,
          (Tt.geometry.determination sign j).background z l = Ev.background (Tt.ordinary.value z) l) →
        Kd ≤ Tt.geometry.sideWeight →
        (∀ u, Tt.geometry.error.value u ≤ T.geometry_error.value u) →
        ∀ sign (j : Fin m) z, j ≤ σf → 0 < j.val →
          z ∈ (Tt.geometry.room sign j).belowSide → (Hη).Ready Tt.path z.re →
          ∀ l, σf < l →
            Kd * (flagScales Ev (Tt.input z) l).re ≤
              (flagScales Ev (Tt.input z) σf).re :=
    (chart_ratio_dominance_belowSide (n := n) (k := k) (b := b) (C := D) σf Kd hKd0
      T.geometry_error).choose_spec
  have hσm : stableInverseIndex A < m := by
    have h := hσfEq
    dsimp only [stableInverseIndex]
    rw [h]
    exact σf.isLt
  have hlogmem : ∀ j : Fin m, ∃ t ∈ T.threshold.comparisons,
      (RateExpression.logarithm j) = t.1 := by
    intro j
    obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
    exact ⟨t, ht, hte.symm⟩
  have hgapmem : ∀ a b' : Fin m, a < b' → ∃ t ∈ T.threshold.comparisons,
      (RateExpression.add (RateExpression.logarithm a)
        (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.logarithm b'))) = t.1 := by
    intro a b' hab
    obtain ⟨t, ht, hte⟩ := T.gap_comparisons a b' hab
    exact ⟨t, ht, hte.symm⟩
  have hchart : ∀ e, ChartComparison e → ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases he with ⟨j, hj⟩ | ⟨a, b', hab, hg⟩
    · rw [hj]; exact hlogmem j
    · rw [hg]; exact hgapmem a b' hab
  let Hall : List (RateExpression m × ℝ) :=
    ((T.threshold.comparisons.map (fun e => (e.1, max e.2 0)) ++
      (List.finRange m).map (fun j => (RateExpression.logarithm j, T₀))) ++
      [(RateExpression.logarithm last, Real.exp U)] ++
      allGapComparisons m 0) ++
      ((List.finRange (m + 3)).flatMap (fun t => (Hslot t).comparisons) ++ Hη.comparisons)
  let H₀ : RateThreshold m := ⟨Hall⟩
  have hH₀ : ∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    have he' : e ∈ (((T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
        (List.finRange m).map (fun j => (RateExpression.logarithm j, T₀))) ++
        [(RateExpression.logarithm last, Real.exp U)] ++
        allGapComparisons m 0) ++
        ((List.finRange (m + 3)).flatMap (fun t => (Hslot t).comparisons) ++ Hη.comparisons)) := he
    rcases List.mem_append.mp he' with he | he
    · rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
            exact ⟨t, ht, rfl⟩
          · obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
            exact hlogmem j
        · simp only [List.mem_singleton] at he
          subst he
          exact hlogmem last
      · obtain ⟨a, b', hab, rfl⟩ := mem_allGapComparisons.mp he
        exact hgapmem a b' hab
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨i, -, hei⟩ := List.mem_flatMap.mp he
        exact hchart e ((hHslot i).1 e hei)
      · exact hchart e (hHη.1 e he)
  have hmem_log : ∀ j : Fin m, (RateExpression.logarithm j, T₀) ∈ H₀.comparisons := by
    intro j
    show (RateExpression.logarithm j, T₀) ∈ Hall
    dsimp only [Hall]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))))
  have hmem_last : (RateExpression.logarithm last, Real.exp U) ∈ H₀.comparisons := by
    show (RateExpression.logarithm last, Real.exp U) ∈ Hall
    dsimp only [Hall]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_singleton.mpr rfl)))
  have hmem_gaps : ∀ a b' : Fin m, a < b' →
      (gapExpression a b', 0) ∈ H₀.comparisons := by
    intro a b' hab
    show (gapExpression a b', 0) ∈ Hall
    dsimp only [Hall]
    exact List.mem_append_left _ (List.mem_append_right _
      (mem_allGapComparisons.mpr ⟨a, b', hab, rfl⟩))
  have hmem_slot : ∀ (t : Fin (m + 3)) e, e ∈ (Hslot t).comparisons → e ∈ H₀.comparisons := by
    intro t e he
    show e ∈ Hall
    dsimp only [Hall]
    exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨t, List.mem_finRange t, he⟩))
  have hmem_η : ∀ e, e ∈ (Hη).comparisons → e ∈ H₀.comparisons := by
    intro e he
    show e ∈ Hall
    dsimp only [Hall]
    exact List.mem_append_right _ (List.mem_append_right _ he)
  refine ⟨K₀, H₀, hK₀0, hH₀, ?_⟩
  intro i sign j α hl hP w hw z hz admitted hready
  obtain ⟨hp, hσle⟩ := hP
  have hlead : (stableLeadNode A).val < j.val := hp.2.2
  let T' : PacketTest F n b Rq := T.test i
  let x₀ : ComplexSpace (n + k) := T'.input z
  have hzRoom : z ∈ (T'.geometry.room sign j).domain := hz.1
  have hstart : T'.path.start < z.re := by
    have h1 := hzRoom.1
    rw [T'.geometry.common_start] at h1
    exact lt_of_le_of_lt T'.geometry.path_start h1
  have hseedDomain : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩ :=
    by rwa [← (hE i).domain]
  obtain ⟨hx₀dom, hjet⟩ := stablePrefix_jet_eq X C hC A word (seed i) hp hseedDomain
  have hjetE : ∀ w', ((E' i).raw sign ⟨j.castSucc, α⟩).jet w' z =
      complexIndependentJet w' (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α) x₀ := by
    intro w'
    rw [(hE i).raw_jet sign ⟨j.castSucc, α⟩ w' z hseedDomain]
    exact hjet w'
  have hbgAll := chartBackground_of_evaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (E' i)
  have hbg : ∀ l, (T'.geometry.determination sign j).background z l =
      (stableChartExtension A).background (T'.ordinary.value z) l :=
    fun l => hbgAll sign j z hzRoom l
  have hscaleEq : ∀ l, flagScales (stableChartExtension A) x₀ l =
      (T'.geometry.determination sign j).scale l z :=
    fun l => flagScales_input_eq_scale (stableChartExtension A) T' hzRoom hbg l
  have hOrdEq : complexOrdinaryPart x₀ = T'.ordinary.value z := by
    funext q; simp [x₀, PacketTest.input, complexOrdinaryPart]
  have hx₀base : complexOrdinaryPart x₀ ∈ (stableBaseChartData A).ordinaryDomain ∩
      Metric.ball (complexify b) (stableChartRadius A) :=
    StableChartData.restrict_ordinaryDomain (stableBaseChartData A) (stableChartRadius A) hρ hx₀dom.1.1
  have hx₀ball : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (stableChartRadius A) :=
    hx₀base.2
  let L : ℝ := T'.path.referenceLog j z.re
  have hL1 : 1 < L := T'.geometry.reference_positive sign j j z.re hzRoom.1
  have hL0 : 0 ≤ L := by linarith
  let s : ℝ := ((T'.geometry.determination sign j).scale j z).re
  have hs0 : 0 ≤ s := by
    have hret := T'.geometry.retained_buffer sign j j z le_rfl hzRoom
    have hpos : 0 < T'.path.scale j z.re / (1 + L) ^ T'.geometry.bufferPower :=
      div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
    have h2 : 0 < s := lt_of_lt_of_le hpos hret
    linarith
  have hlastEq : T'.path.smallestNode = last := by
    apply Fin.ext
    have := T'.path.smallest_last
    simp only [last]
    omega
  have hzU : U ≤ z.re := by
    have h := hready (RateExpression.logarithm last, Real.exp U) hmem_last
    change Real.exp U ≤ T'.path.referenceLog last z.re at h
    rw [← hlastEq, T'.path.smallest_log z.re hstart, Real.exp_le_exp] at h
    exact h
  have herr1 : T'.geometry.error.value z.re ≤ 1 :=
    (T.geometry_error_bound i z.re (T'.cut_le_re_of_mem_room hzRoom)).trans (hU z.re hzU).le
  have hlastReady : T₀ ≤ L := by
    have h := hready (RateExpression.logarithm j, T₀) (hmem_log j)
    change T₀ ≤ T'.path.referenceLog j z.re at h
    exact h
  have hgapReady : ∀ a b' : Fin m, a < b' →
      0 ≤ T'.path.referenceLog a z.re - T'.path.referenceLog b' z.re := by
    intro a b' hab
    have h := hready (gapExpression a b', 0) (hmem_gaps a b' hab)
    change (0 : ℝ) ≤ (gapExpression a b').eval T'.path z.re at h
    unfold gapExpression at h
    simp only [RateExpression.eval] at h
    linarith
  have hscaleNorm : ∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ Real.exp (L + 1) := by
    intro l hjl
    rw [hscaleEq l, BandDetermination.scale, Complex.norm_exp]
    have hLl : T'.path.referenceLog l z.re ≤ L := by
      rcases eq_or_lt_of_le hjl with heq | hlt
      · rw [← heq]
      · have := hgapReady j l hlt; linarith
    have hang := T'.geometry.angular_real sign j l z hjl hzRoom
    have h1 : ((T'.geometry.determination sign j).logarithm l z).re ≤
        T'.path.referenceLog l z.re + T'.geometry.error.value z.re := by
      linarith [(abs_le.mp hang).2]
    exact Real.exp_le_exp.mpr (by linarith)
  have hscaleAbs : ∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| ≤ s := by
    intro l hjl
    rw [hscaleEq l]
    have hret := T'.geometry.retained_buffer sign j l z hjl hzRoom
    have hpos : 0 < ((T'.geometry.determination sign j).scale l z).re := by
      refine lt_of_lt_of_le ?_ hret
      exact div_pos (Real.exp_pos _) (pow_pos (by
        have := T'.geometry.reference_positive sign j l z.re hzRoom.1
        linarith) _)
    rw [abs_of_pos hpos]
    rcases eq_or_lt_of_le hjl with heq | hlt
    · rw [← heq]
    · have hsum0 : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·),
          ((T'.geometry.determination sign j).scale i z).re := by
        refine Finset.sum_nonneg fun i hi => ?_
        have hji : j < i := (Finset.mem_filter.mp hi).2
        have hret' := T'.geometry.retained_buffer sign j i z hji.le hzRoom
        refine (lt_of_lt_of_le ?_ hret').le
        exact div_pos (Real.exp_pos _) (pow_pos (by
          have := T'.geometry.reference_positive sign j i z.re hzRoom.1
          linarith) _)
      have hsingle : ((T'.geometry.determination sign j).scale l z).re ≤
          ∑ i ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale i z).re :=
        Finset.single_le_sum (f := fun i => ((T'.geometry.determination sign j).scale i z).re)
          (fun i hi => by
            have hji : j < i := (Finset.mem_filter.mp hi).2
            have hret' := T'.geometry.retained_buffer sign j i z hji.le hzRoom
            exact (lt_of_lt_of_le (div_pos (Real.exp_pos _) (pow_pos (by
              have := T'.geometry.reference_positive sign j i z.re hzRoom.1
              linarith) _)) hret').le)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
      have hinward := T'.geometry.inward_buffer sign j z hzRoom hz.2
      have hsw : 0 ≤ T'.geometry.sideWeight := T'.geometry.sideWeight_positive.le
      have h1 : T'.geometry.sideWeight *
          ((T'.geometry.determination sign j).scale l z).re ≤ s := by
        calc T'.geometry.sideWeight * ((T'.geometry.determination sign j).scale l z).re
            ≤ T'.geometry.sideWeight * ∑ i ∈ Finset.univ.filter (j < ·),
              ((T'.geometry.determination sign j).scale i z).re :=
              mul_le_mul_of_nonneg_left hsingle hsw
          _ ≤ T'.geometry.sideWeight * ∑ i ∈ Finset.univ.filter (j < ·),
                ((T'.geometry.determination sign j).scale i z).re +
                T'.path.scale j z.re /
                  (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
                    (T'.geometry.sidePower + 1)) := le_add_of_nonneg_right
              (div_pos (Real.exp_pos _) (mul_pos T'.geometry.constant_positive
                (Real.rpow_pos_of_pos (by linarith) _))).le
          _ ≤ s := hinward
      have h2 : 2 ≤ T'.geometry.sideWeight := T'.geometry.sideWeight_large
      nlinarith
  have hbuffer : Real.exp L / (T.commonBound * Real.rpow L
      (T'.geometry.sidePower + 1)) ≤ s := by
    have hsum0 : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·),
        ((T'.geometry.determination sign j).scale i z).re := by
      refine Finset.sum_nonneg fun i hi => ?_
      have hji : j < i := (Finset.mem_filter.mp hi).2
      have hret' := T'.geometry.retained_buffer sign j i z hji.le hzRoom
      refine (lt_of_lt_of_le ?_ hret').le
      exact div_pos (Real.exp_pos _) (pow_pos (by
        have := T'.geometry.reference_positive sign j i z.re hzRoom.1
        linarith) _)
    have hpow : 0 < Real.rpow L (T'.geometry.sidePower + 1) := Real.rpow_pos_of_pos
      (by linarith) _
    have hdenOld : 0 < T'.geometry.constant * Real.rpow L
        (T'.geometry.sidePower + 1) := mul_pos T'.geometry.constant_positive hpow
    have hdenLe := mul_le_mul_of_nonneg_right (T.geometry_bound i) hpow.le
    have hfrac : Real.exp L / (T.commonBound * Real.rpow L (T'.geometry.sidePower + 1)) ≤
        Real.exp L / (T'.geometry.constant * Real.rpow L
          (T'.geometry.sidePower + 1)) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) hdenOld hdenLe
    have hleft : 0 ≤ T'.geometry.sideWeight * ∑ i ∈ Finset.univ.filter (j < ·),
        ((T'.geometry.determination sign j).scale i z).re :=
      mul_nonneg T'.geometry.sideWeight_positive.le hsum0
    have hinward := T'.geometry.inward_buffer sign j z hzRoom hz.2
    have hpartial : Real.exp L / (T'.geometry.constant * Real.rpow L
        (T'.geometry.sidePower + 1)) ≤ s := by
      calc _ ≤ T'.geometry.sideWeight * ∑ i ∈ Finset.univ.filter (j < ·),
              ((T'.geometry.determination sign j).scale i z).re +
              Real.exp L / (T'.geometry.constant * Real.rpow L
                (T'.geometry.sidePower + 1)) := le_add_of_nonneg_left hleft
        _ ≤ s := hinward
    exact hfrac.trans hpartial
  let W : ℝ := max 1 (Kfac * Real.exp (L + 1))
  have hW1 : 1 ≤ W := le_max_left _ _
  have hWscale : Real.exp (L + 1) ≤ W := by
    have h1 : Real.exp (L + 1) ≤ Kfac * Real.exp (L + 1) :=
      le_mul_of_one_le_left (Real.exp_pos _).le hKfac1
    exact h1.trans (le_max_right _ _)
  have hWKfac : Kfac ≤ W := by
    have h1 : Kfac ≤ Kfac * Real.exp (L + 1) :=
      le_mul_of_one_le_right hKfac0.le (Real.one_le_exp (by linarith))
    exact h1.trans (le_max_right _ _)
  have hjfidx : ∀ (t : Fin (m + 3)),
      ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j.val t → j ≤ fIdx t := by
    intro t ht
    exact Fin.le_def.mpr (by
      have h := (hfIdx t).1
      have h2 : ¬ flagFirstIndex (stableExponent A t) < j.val := ht
      omega)
  have hearly0 : ∀ (t : Fin (m + 3)), t.val = 0 →
      (stablePresentation X C word (stableChartData A) 0 0).Early j.val t := by
    intro t ht
    change flagFirstIndex (stableExponent A t) < j.val
    have hexp : stableExponent A t = (stablePrimary A).coefficient := by
      unfold stableExponent
      rw [if_pos ht]
    rw [hexp, stableFirstIndex_primary A]
    exact hlead
  have hearly1 : ∀ (t : Fin (m + 3)), t.val = 1 →
      (stablePresentation X C word (stableChartData A) 0 0).Early j.val t := by
    intro t ht
    change flagFirstIndex (stableExponent A t) < j.val
    have hexp : stableExponent A t =
        (fun l : Fin m => (stablePrimary A).coefficient l - F.coefficient (stableLeadNode A) l) := by
      unfold stableExponent
      rw [if_neg (by omega : ¬ t.val = 0), if_pos ht]
      rfl
    rw [hexp, stableFirstIndex_subRow (D := D) A]
    exact hlead
  have hearly3 : ∀ (t : Fin (m + 3)) (h3 : 3 ≤ t.val),
      ¬ StableRatioUsed A (stableRatioNode t h3) →
      (stablePresentation X C word (stableChartData A) 0 0).Early j.val t := by
    intro t h3 hused
    change flagFirstIndex (stableExponent A t) < j.val
    have hexp : stableExponent A t = (stablePrimary A).coefficient := by
      unfold stableExponent
      rw [if_neg (by omega : ¬ t.val = 0), if_neg (by omega : ¬ t.val = 1),
        if_neg (by omega : ¬ t.val = 2), dif_pos h3, if_neg hused]
    rw [hexp, stableFirstIndex_primary A]
    exact hlead
  have hKside : ∀ t : Fin (m + 3), 2 * Slope t + 1 ≤ T'.geometry.sideWeight := by
    intro t
    have hltm : flagFirstIndex (stableExponent A t) < m := by
      rw [(hfIdx t).1]; exact (fIdx t).isLt
    have hfin : (⟨flagFirstIndex (stableExponent A t), hltm⟩ : Fin m) = fIdx t :=
      Fin.ext (hfIdx t).1
    have hlen := le_stablePresentationSideWeight A t hltm
    have hlen' : 2 + 4 * Slope t ≤ stablePresentationSideWeight A := by
      simpa only [Slope, hfin] using hlen
    have h1 : 2 * Slope t + 1 ≤ stablePresentationSideWeight A := by
      nlinarith [hSlope0 t, hlen']
    calc 2 * Slope t + 1 ≤ stablePresentationSideWeight A := h1
      _ ≤ stablePlanSideWeight A + stablePresentationSideWeight A := by
          linarith [stablePlanSideWeight_nonneg A]
      _ ≤ Rq.minimumSideWeight := stableRequestPlan_sideWeight X C hC A word R'
      _ ≤ T'.geometry.sideWeight := T'.side_weight_guard
  have hlate : ∀ t : Fin (m + 3),
      ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j.val t →
      ‖((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤ W := by
    intro t ht
    have hpoint : ((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t =
        flagShiftFrom (stableChartExtension A) 0 (stableExponent A t) x₀ *
          stableFactor (stableChartData A) t (complexOrdinaryPart x₀) := by
      simp only [FlagPresentation.pointAt, FlagPresentation.argument]
      rw [if_neg ht]
      rfl
    rw [hpoint, norm_mul]
    have hshift : ‖flagShiftFrom (stableChartExtension A) 0 (stableExponent A t) x₀‖ ≤ 1 := by
      rw [stable_flagShiftFrom_zero]
      have hconv : (∑ l : Fin m, (stableExponent A t l : ℂ) *
            flagScales (stableChartExtension A) x₀ l) =
          ∑ l : Fin m, (stableExponent A t l : ℂ) *
            (T'.geometry.determination sign j).scale l z := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hscaleEq l]
      rw [hconv, Complex.norm_exp]
      have hsum0 : 0 ≤ ∑ l, stableExponent A t l *
          ((T'.geometry.determination sign j).scale l z).re := by
        refine exponent_sum_nonneg (stableExponent A t) (fIdx t)
          (fun l => ((T'.geometry.determination sign j).scale l z).re) (2 * Slope t + 1)
          (hfIdx t).2.1 (hfIdx t).2.2 ?_ ?_ (by positivity) ?_ ?_
        · have hret := T'.geometry.retained_buffer sign j (fIdx t) z (hjfidx t ht) hzRoom
          refine (lt_of_lt_of_le ?_ hret).le
          exact div_pos (Real.exp_pos _) (pow_pos (by
            have := T'.geometry.reference_positive sign j (fIdx t) z.re hzRoom.1
            linarith) _)
        · intro l hfl
          have hret := T'.geometry.retained_buffer sign j l z
            ((hjfidx t ht).trans hfl.le) hzRoom
          refine (lt_of_lt_of_le ?_ hret).le
          exact div_pos (Real.exp_pos _) (pow_pos (by
            have := T'.geometry.reference_positive sign j l z.re hzRoom.1
            linarith) _)
        · intro l hfl
          have hreadySlot : (Hslot t).Ready T'.path z.re :=
            fun e he => hready e (hmem_slot t e he)
          have h := (hHslot t).2 (R'' := Rq) (stableChartExtension A) T'.errorFromStart hbgAll
            (hKside t) (T.errorFromStart_error_le i) sign j z
            (hjfidx t ht) (Nat.pos_of_ne_zero hp.1) hz hreadySlot l hfl
          rw [PacketTest.errorFromStart_input] at h
          rwa [hscaleEq l, hscaleEq (fIdx t)] at h
        · have hslope := slope_eq_presentation (stableExponent A t) (fIdx t)
            (hfIdx t).2.1 (hfIdx t).2.2
          have hEqS : (∑ l ∈ Finset.univ.filter (fIdx t < ·), |stableExponent A t l|) /
              stableExponent A t (fIdx t) = Slope t := by
            rw [hslope]
          have h1 : ∑ l ∈ Finset.univ.filter (fIdx t < ·), |stableExponent A t l| =
              stableExponent A t (fIdx t) * Slope t := by
            have hne : stableExponent A t (fIdx t) ≠ 0 := ne_of_gt (hfIdx t).2.1
            rw [← hEqS]
            field_simp [hne]
          rw [h1]
          exact mul_le_mul_of_nonneg_left (by linarith [hSlope0 t]) (hfIdx t).2.1.le
      have hEq : (∑ l, ((stableExponent A t l : ℂ) *
            (T'.geometry.determination sign j).scale l z).re) =
          ∑ l, stableExponent A t l *
            ((T'.geometry.determination sign j).scale l z).re :=
        Finset.sum_congr rfl fun l _ => by simp [Complex.mul_re]
      rw [Complex.neg_re, Complex.re_sum, hEq]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hfactor : ‖stableFactor (stableChartData A) t (complexOrdinaryPart x₀)‖ ≤ Kfac := by
      unfold stableFactor
      split_ifs with h0 h1 h2 h3 hused
      · exact absurd (hearly0 t h0) ht
      · exact absurd (hearly1 t h1) ht
      · rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hA₀pos.le]
        have hB := hKB (complexOrdinaryPart x₀) hx₀ball (stableLeadNode A)
        have h1' : Real.exp (-((stableChartExtension A).background
            (complexOrdinaryPart x₀) (stableLeadNode A)).re) ≤ Real.exp KB := by
          rw [Real.exp_le_exp]
          have h2a := Complex.abs_re_le_norm ((stableChartExtension A).background
            (complexOrdinaryPart x₀) (stableLeadNode A))
          have h3a := neg_le_abs ((stableChartExtension A).background
            (complexOrdinaryPart x₀) (stableLeadNode A)).re
          linarith
        exact (div_le_div_of_nonneg_right h1' hA₀pos.le).trans (by
          dsimp only [Kfac]
          exact (le_max_left _ _).trans (le_max_right _ _))
      · rw [Complex.norm_exp]
        have hBl := hKB (complexOrdinaryPart x₀) hx₀ball (stableRatioNode t h3)
        have hBi := hKB (complexOrdinaryPart x₀) hx₀ball (stableLeadNode A)
        have h1' : Real.exp (((stableChartExtension A).background (complexOrdinaryPart x₀)
            (stableRatioNode t h3) - (stableChartExtension A).background
              (complexOrdinaryPart x₀) (stableLeadNode A)).re) ≤ Real.exp (2 * KB) := by
          rw [Real.exp_le_exp, Complex.sub_re]
          have h2a := Complex.re_le_norm ((stableChartExtension A).background
            (complexOrdinaryPart x₀) (stableRatioNode t h3))
          have h2b := neg_le_abs (((stableChartExtension A).background
            (complexOrdinaryPart x₀) (stableLeadNode A)).re)
          have h2c := Complex.abs_re_le_norm ((stableChartExtension A).background
            (complexOrdinaryPart x₀) (stableLeadNode A))
          linarith
        exact h1'.trans (by
          dsimp only [Kfac]
          exact (le_max_right _ _).trans (le_max_right _ _))
      · exact absurd (hearly3 t h3 hused) ht
      · omega
    calc ‖flagShiftFrom (stableChartExtension A) 0 (stableExponent A t) x₀‖ *
          ‖stableFactor (stableChartData A) t (complexOrdinaryPart x₀)‖
        ≤ 1 * Kfac := mul_le_mul hshift hfactor (norm_nonneg _) zero_le_one
      _ = Kfac := one_mul _
      _ ≤ W := hWKfac
  -- The leading scale: the dependency identity and ratio dominance.
  have hzDet : z ∈ (T'.geometry.determination sign j).domain :=
    T'.geometry.domain_inside sign j hzRoom
  have hdep : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs (stableLeadNode A) (ne_of_gt (stableLeadCoeff_pos A))
  have hscaleiExp : (T'.geometry.determination sign j).scale (stableLeadNode A) z =
      Complex.exp (∑ l, (F.coefficient (stableLeadNode A) l : ℂ) *
        (T'.geometry.determination sign j).scale l z +
        (T'.geometry.determination sign j).background z (stableLeadNode A)) := by
    simp only [BandDetermination.scale]
    rw [(T'.geometry.determination sign j).dependency_identity z hzDet
      (stableLeadNode A) hdep]
  have hBnorm : ‖(T'.geometry.determination sign j).background z (stableLeadNode A)‖ ≤ KB := by
    rw [hbg (stableLeadNode A), ← hOrdEq]
    exact hKB (complexOrdinaryPart x₀) hx₀ball (stableLeadNode A)
  have hsumReIL : ((∑ l, (F.coefficient (stableLeadNode A) l : ℂ) *
      (T'.geometry.determination sign j).scale l z)).re =
      ∑ l, F.coefficient (stableLeadNode A) l *
        ((T'.geometry.determination sign j).scale l z).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [Complex.mul_re]
  have hσle' : j.val ≤ σf.val := by
    have h := hσle
    dsimp only [stableInverseIndex] at h
    omega
  have hKdside : Kd ≤ T'.geometry.sideWeight := by
    have hdd := T'.geometry.dependency_dominance (stableLeadNode A) σf hσfPos
      (fun l hl => hσfZero l hl)
    have hsub : Finset.univ.filter (σf < ·) ⊆ (Finset.univ : Finset (Fin m)) :=
      Finset.subset_univ _
    have hle : ∑ l ∈ Finset.univ.filter (σf < ·), |F.coefficient (stableLeadNode A) l| ≤
        ∑ l, |F.coefficient (stableLeadNode A) l| :=
      Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => |F.coefficient (stableLeadNode A) l|)
        hsub (fun _ _ _ => abs_nonneg _)
    have h1 : (∑ l ∈ Finset.univ.filter (σf < ·), |F.coefficient (stableLeadNode A) l|) /
        F.coefficient (stableLeadNode A) σf ≤
        (∑ l, |F.coefficient (stableLeadNode A) l|) / F.coefficient (stableLeadNode A) σf :=
      div_le_div_of_nonneg_right hle hσfPos.le
    dsimp only [Kd]
    linarith
  have hKdpos : 0 < Kd := by
    dsimp only [Kd]
    have h0 : 0 ≤ (∑ l ∈ Finset.univ.filter (σf < ·),
        |F.coefficient (stableLeadNode A) l|) / F.coefficient (stableLeadNode A) σf :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hσfPos.le
    linarith
  have hsumRow : 0 ≤ (∑ l, (F.coefficient (stableLeadNode A) l : ℂ) *
      (T'.geometry.determination sign j).scale l z).re := by
    rw [hsumReIL]
    refine exponent_sum_nonneg (F.coefficient (stableLeadNode A)) σf
      (fun l => ((T'.geometry.determination sign j).scale l z).re) Kd
      hσfPos hσfZero ?_ ?_ hKdpos ?_ ?_
    · have hret := T'.geometry.retained_buffer sign j σf z (Fin.le_def.mpr hσle') hzRoom
      refine (lt_of_lt_of_le ?_ hret).le
      exact div_pos (Real.exp_pos _) (pow_pos (by
        have := T'.geometry.reference_positive sign j σf z.re hzRoom.1
        linarith) _)
    · intro l hfl
      have hret := T'.geometry.retained_buffer sign j l z
        ((Fin.le_def.mpr hσle').trans hfl.le) hzRoom
      refine (lt_of_lt_of_le ?_ hret).le
      exact div_pos (Real.exp_pos _) (pow_pos (by
        have := T'.geometry.reference_positive sign j l z.re hzRoom.1
        linarith) _)
    · intro l hfl
      have hreadyη : (Hη).Ready T'.path z.re := fun e he => hready e (hmem_η e he)
      have h := hHη.2 (R'' := Rq) (stableChartExtension A) T'.errorFromStart hbgAll hKdside
        (T.errorFromStart_error_le i) sign j z (Fin.le_def.mpr hσle')
        (Nat.pos_of_ne_zero hp.1) hz hreadyη l hfl
      rw [PacketTest.errorFromStart_input] at h
      rwa [hscaleEq l, hscaleEq σf] at h
    · have hne : F.coefficient (stableLeadNode A) σf ≠ 0 := ne_of_gt hσfPos
      have hmul : ∑ l ∈ Finset.univ.filter (σf < ·),
            |F.coefficient (stableLeadNode A) l| =
          F.coefficient (stableLeadNode A) σf *
            ((∑ l ∈ Finset.univ.filter (σf < ·),
              |F.coefficient (stableLeadNode A) l|) / F.coefficient (stableLeadNode A) σf) := by
        field_simp [hne]
      rw [hmul]
      refine mul_le_mul_of_nonneg_left ?_ hσfPos.le
      dsimp only [Kd]
      have h0 : 0 ≤ (∑ l ∈ Finset.univ.filter (σf < ·),
          |F.coefficient (stableLeadNode A) l|) / F.coefficient (stableLeadNode A) σf :=
        div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hσfPos.le
      linarith
  have heta : η ≤ ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ := by
    dsimp only [η]
    rw [hscaleEq, hscaleiExp, Complex.norm_exp, Real.exp_le_exp, Complex.add_re]
    have hB : -KB ≤ ((T'.geometry.determination sign j).background
        z (stableLeadNode A)).re := by
      linarith [(neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hBnorm)]
    have hsum := hsumRow
    linarith
  have hLeadNorm : ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ ≤
      Real.exp (Cs * s + KB) := by
    rw [hscaleEq, hscaleiExp, Complex.norm_exp, Real.exp_le_exp, Complex.add_re]
    have hsum : (∑ l, (F.coefficient (stableLeadNode A) l : ℂ) *
        (T'.geometry.determination sign j).scale l z).re ≤ Cs * s := by
      rw [hsumReIL]
      have hterm : ∀ l : Fin m, F.coefficient (stableLeadNode A) l *
          ((T'.geometry.determination sign j).scale l z).re ≤
            |F.coefficient (stableLeadNode A) l| * s := by
        intro l
        by_cases hlt : l.val < σf.val
        · rw [hσfZero l hlt]; simp
        · have hjl : j ≤ l := Fin.le_def.mpr (by omega)
          have h1 := hscaleAbs l hjl
          rw [hscaleEq l] at h1
          calc F.coefficient (stableLeadNode A) l *
                ((T'.geometry.determination sign j).scale l z).re
              ≤ |F.coefficient (stableLeadNode A) l *
                  ((T'.geometry.determination sign j).scale l z).re| := le_abs_self _
            _ = |F.coefficient (stableLeadNode A) l| *
                  |((T'.geometry.determination sign j).scale l z).re| := by rw [abs_mul]
            _ ≤ |F.coefficient (stableLeadNode A) l| * s :=
                mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      calc ∑ l, F.coefficient (stableLeadNode A) l *
            ((T'.geometry.determination sign j).scale l z).re
          ≤ ∑ l, |F.coefficient (stableLeadNode A) l| * s := Finset.sum_le_sum fun l _ => hterm l
        _ = Cs * s := by rw [← Finset.sum_mul]
    have hB : ((T'.geometry.determination sign j).background z (stableLeadNode A)).re ≤ KB := by
      linarith [(Complex.re_le_norm _).trans hBnorm]
    linarith
  have hLeadUpper : Real.log (1 + ‖flagScales (stableChartExtension A) x₀
      (stableLeadNode A)‖) ≤ Cs * s + KB + 1 := by
    have h1 : Real.log (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖) ≤
        Real.log (1 + Real.exp (Cs * s + KB)) :=
      Real.log_le_log (by positivity) (by linarith [hLeadNorm])
    have hu : 0 ≤ Cs * s + KB := by
      have := mul_nonneg hCs0 hs0
      linarith
    have h2 := log_one_add_exp_le (Cs * s + KB) hu
    linarith
  -- The uniform constants dominate the constants of this label.
  have hmemLbl : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ (requestedMainLabels Rq).toList :=
    Finset.mem_toList.mpr (mem_requestedMainLabels.mpr hl)
  have hconstsEq : consts (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) = constsAt j α hlead hσle := by
    dsimp only [consts]
    rw [dif_pos (show (j.castSucc : Fin (m + 1)).val < m from j.isLt),
      dif_pos (show (stableLeadNode A).val < (j.castSucc : Fin (m + 1)).val from hlead),
      dif_pos (show (j.castSucc : Fin (m + 1)).val ≤ stableInverseIndex A from hσle)]
  have hq := hconstsAt j α hlead hσle
  have hqC : (constsAt j α hlead hσle).1 ≤ C₀ := by
    have h := hC₀ge _ hmemLbl
    rwa [hconstsEq] at h
  have hqε0 : 0 < (constsAt j α hlead hσle).2.1 := hq.2.1
  have hεq : ε₀' ≤ (constsAt j α hlead hσle).2.1 := by
    have h := hε₀le _ hmemLbl
    rw [hconstsEq] at h
    exact hε₀'le.trans h
  have hqM : (constsAt j α hlead hσle).2.2.1 ≤ M := by
    have h := hMge _ hmemLbl
    rwa [hconstsEq] at h
  have hqc : (constsAt j α hlead hσle).2.2.2 ≤ c := by
    have h := hcge _ hmemLbl
    rwa [hconstsEq] at h
  have hqM0 : 0 ≤ (constsAt j α hlead hσle).2.2.1 := hq.2.2.1
  have hqC1 : 1 ≤ (constsAt j α hlead hσle).1 := hq.1
  -- Apply the bidisk estimate at this label.
  have hWscaleP : ∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ W :=
    fun l hjl => (hscaleNorm l hjl).trans hWscale
  obtain ⟨hanaP, hdiagP, hbndP⟩ :=
    hq.2.2.2.2 W s hW1 hs0 x₀ hx₀dom hWscaleP hscaleAbs heta hlate
  let rz : ℝ := (constsAt j α hlead hσle).2.1 /
    (((constsAt j α hlead hσle).1 * W) ^ (m + 1) *
      (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖))
  have hrzpos : 0 < rz := by
    refine div_pos hqε0 (mul_pos ?_ (by positivity))
    refine pow_pos ?_ _
    exact mul_pos (lt_of_lt_of_le one_pos hqC1) (lt_of_lt_of_le one_pos hW1)
  let Rr : ℝ := min 1 rz
  have hRrpos : 0 < Rr := lt_min one_pos hrzpos
  have hRr1 : Rr ≤ 1 := min_le_left _ _
  have hRrrz : Rr ≤ rz := min_le_right _ _
  have hanaR : AnalyticOnNhd ℂ (stablePolarizedPrefix X C word A j.val j.isLt.le α)
      (Metric.ball (x₀, star x₀) Rr) :=
    fun x hx => hanaP x (Metric.ball_subset_ball hRrrz hx)
  have hdiagR : ∀ x ∈ Metric.ball x₀ Rr,
      stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α x =
        stablePolarizedPrefix X C word A j.val j.isLt.le α (x, star x) :=
    fun x hx => hdiagP x (Metric.ball_subset_ball hRrrz hx)
  have hMR : ∀ p ∈ Metric.ball (x₀, star x₀) Rr,
      ‖stablePolarizedPrefix X C word A j.val j.isLt.le α p‖ ≤ M * Real.exp (c * s) := by
    intro p hp
    refine (hbndP p (Metric.ball_subset_ball hRrrz hp)).trans ?_
    refine mul_le_mul hqM ?_ (Real.exp_pos _).le hM0
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hqc hs0)
  let N : ℕ := w.length
  let δ : ℝ := Rr / ((N : ℝ) + 1)
  have hδ : 0 < δ := by
    refine div_pos hRrpos ?_
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    linarith
  have hNδ : (N : ℝ) * δ < Rr := by
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      linarith
    have hfrac : (N : ℝ) / ((N : ℝ) + 1) < 1 := (div_lt_one hN1).2 (by linarith)
    have h := mul_lt_mul_of_pos_left hfrac hRrpos
    dsimp only [δ]
    convert h using 1 <;> ring
  have hjet := complexIndependentJet_bound_of_polarization
    (f := stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)
    (G := stablePolarizedPrefix X C word A j.val j.isLt.le α)
    hanaR hdiagR hMR w hδ hNδ
  have hNle : (N : ℝ) ≤ (nmax : ℝ) := by
    have h := Finset.le_sup (s := Rq.derivatives) (f := List.length) hw
    exact_mod_cast h
  have hQ2 : 1 ≤ 2 / δ := by
    have hδ1 : δ ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      linarith
    rw [le_div_iff₀ hδ]
    linarith
  have hjetEq := hjetE w
  rw [hjetEq]
  have hlogjet : logPlusNorm (complexIndependentJet w
      (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α) x₀) ≤
      Real.log (max 1 M) + c * s + (N : ℝ) * Real.log (2 / δ) := by
    rw [logPlusNorm]
    have hmaxle : max 1 ‖complexIndependentJet w
        (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α) x₀‖ ≤
        max 1 (M * Real.exp (c * s)) * (2 / δ) ^ N := by
      refine max_le ?_ ?_
      · have hA : 1 ≤ max 1 (M * Real.exp (c * s)) := le_max_left _ _
        have hB : 1 ≤ (2 / δ) ^ N := one_le_pow₀ hQ2
        exact one_le_mul_of_one_le_of_one_le hA hB
      · refine hjet.trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hApos : 0 < max 1 (M * Real.exp (c * s)) :=
      lt_of_lt_of_le one_pos (le_max_left _ _)
    have hQpos : 0 < (2 / δ) ^ N := by positivity
    have h1 := Real.log_le_log (by positivity) hmaxle
    rw [Real.log_mul hApos.ne' hQpos.ne', Real.log_pow] at h1
    have h2 : Real.log (max 1 (M * Real.exp (c * s))) ≤ Real.log (max 1 M) + c * s := by
      have hle : max 1 (M * Real.exp (c * s)) ≤ max 1 M * Real.exp (c * s) := by
        refine max_le ?_ ?_
        · have hx1 : 1 ≤ Real.exp (c * s) := Real.one_le_exp (mul_nonneg hc0 hs0)
          have hx2 : 1 ≤ max 1 M := le_max_left _ _
          exact one_le_mul_of_one_le_of_one_le hx2 hx1
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      have hApos' : 0 < max 1 M := lt_of_lt_of_le one_pos (le_max_left _ _)
      calc Real.log (max 1 (M * Real.exp (c * s)))
          ≤ Real.log (max 1 M * Real.exp (c * s)) := Real.log_le_log (by positivity) hle
        _ = Real.log (max 1 M) + c * s := by
            rw [Real.log_mul hApos'.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith [h1, h2]
  let X0 : ℝ := Real.log 2 + Real.log ((nmax : ℝ) + 1) - Real.log ε₀' +
    ((m : ℝ) + 1) * (Real.log C₀ + Real.log Kfac + 1) + KB + 1
  have hX00 : 0 ≤ X0 := by
    dsimp only [X0]
    have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log ((nmax : ℝ) + 1) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ (nmax : ℝ) := Nat.cast_nonneg _
      linarith)
    have h3 : 0 ≤ -Real.log ε₀' := by
      have := Real.log_nonpos hε₀'pos.le hε₀'1
      linarith
    have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have h4 : 0 ≤ Real.log C₀ + Real.log Kfac + 1 := by
      have h5 := Real.log_nonneg hC₀1
      have h6 := Real.log_nonneg hKfac1
      linarith
    have h5 : 0 ≤ ((m : ℝ) + 1) * (Real.log C₀ + Real.log Kfac + 1) :=
      mul_nonneg hm1 h4
    linarith
  have hlogW : Real.log W ≤ Real.log Kfac + L + 1 := by
    by_cases hle1 : W ≤ 1
    · have hWeq : W = 1 := le_antisymm hle1 hW1
      rw [hWeq, Real.log_one]
      have h2 : 0 ≤ Real.log Kfac := Real.log_nonneg hKfac1
      linarith
    · have hlt1 : 1 < W := lt_of_not_ge hle1
      have hX1 : 1 ≤ Kfac * Real.exp (L + 1) := by
        by_contra hnot
        push Not at hnot
        have hmax : max 1 (Kfac * Real.exp (L + 1)) = 1 := max_eq_left hnot.le
        dsimp only [W] at hlt1
        rw [hmax] at hlt1
        linarith
      have hWval : W = Kfac * Real.exp (L + 1) := by
        dsimp only [W]
        exact max_eq_right hX1
      rw [hWval, Real.log_mul hKfac0.ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith
  have hX0eq : X0 = Real.log 2 + Real.log ((nmax : ℝ) + 1) - Real.log ε₀' +
      ((m : ℝ) + 1) * (Real.log C₀ + Real.log Kfac + 1) + KB + 1 := rfl
  have hlogQ : Real.log (2 / δ) ≤ X0 + ((m : ℝ) + 1) * L + Cs * s := by
    have hNpos : 0 < (N : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      linarith
    have hN1 : Real.log ((N : ℝ) + 1) ≤ Real.log ((nmax : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith [hNle])
    have hlogδ : Real.log δ = Real.log Rr - Real.log ((N : ℝ) + 1) := by
      dsimp only [δ]
      rw [Real.log_div hRrpos.ne' hNpos.ne']
    rw [Real.log_div (by norm_num) hδ.ne', hlogδ]
    have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have hX : -Real.log Rr ≤ -Real.log ε₀' +
        ((m : ℝ) + 1) * (Real.log C₀ + Real.log Kfac + 1) +
        ((m : ℝ) + 1) * L + Cs * s + KB + 1 := by
      by_cases hz1 : rz ≤ 1
      · have hRrEq : Rr = rz := min_eq_right hz1
        rw [hRrEq]
        have hqCpos : 0 < (constsAt j α hlead hσle).1 := lt_of_lt_of_le one_pos hqC1
        have hWpos : 0 < W := lt_of_lt_of_le one_pos hW1
        have hDpos : 0 < 1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ :=
          by positivity
        have hlogrz : Real.log rz = Real.log ((constsAt j α hlead hσle).2.1) -
            ((m : ℝ) + 1) * Real.log ((constsAt j α hlead hσle).1 * W) -
            Real.log (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖) := by
          dsimp only [rz]
          rw [Real.log_div hqε0.ne' (by positivity)]
          rw [Real.log_mul (by positivity) hDpos.ne', Real.log_pow]
          push_cast
          ring
        rw [hlogrz]
        have h1 : Real.log ε₀' ≤ Real.log ((constsAt j α hlead hσle).2.1) :=
          Real.log_le_log hε₀'pos hεq
        have h2 : Real.log ((constsAt j α hlead hσle).1) ≤ Real.log C₀ :=
          Real.log_le_log hqCpos hqC
        have hstep : Real.log ((constsAt j α hlead hσle).1 * W) ≤
            (Real.log C₀ + Real.log Kfac + 1) + L := by
          rw [Real.log_mul hqCpos.ne' hWpos.ne']
          linarith [h2, hlogW]
        have hstep2 : ((m : ℝ) + 1) * Real.log ((constsAt j α hlead hσle).1 * W) ≤
            ((m : ℝ) + 1) * ((Real.log C₀ + Real.log Kfac + 1) + L) :=
          mul_le_mul_of_nonneg_left hstep hm1
        have hstep3 : ((m : ℝ) + 1) * ((Real.log C₀ + Real.log Kfac + 1) + L) =
            ((m : ℝ) + 1) * (Real.log C₀ + Real.log Kfac + 1) + ((m : ℝ) + 1) * L := by
          ring
        have h4 := hLeadUpper
        linarith [h1, hstep2, hstep3, h4]
      · have hRrEq : Rr = 1 := min_eq_left (le_of_lt (not_le.mp hz1))
        rw [hRrEq, Real.log_one]
        have h1 : 0 ≤ -Real.log ε₀' := by
          have := Real.log_nonpos hε₀'pos.le hε₀'1
          linarith
        have h2 : 0 ≤ Real.log C₀ + Real.log Kfac + 1 := by
          have h5 := Real.log_nonneg hC₀1
          have h6 := Real.log_nonneg hKfac1
          linarith
        have h3 : 0 ≤ ((m : ℝ) + 1) * (Real.log C₀ + Real.log Kfac + 1) :=
          mul_nonneg hm1 h2
        have h4 : 0 ≤ ((m : ℝ) + 1) * L := mul_nonneg hm1 hL0
        have h5 : 0 ≤ Cs * s := mul_nonneg hCs0 hs0
        have h6 : 0 ≤ KB := hKB0
        linarith
    rw [hX0eq]
    linarith [hX, hN1]
  have hcsK : cs * s ≤ Kc * s :=
    mul_le_mul_of_nonneg_right (le_max_left cs 0) hs0
  have hAa : Aa = Real.log (max 1 M) + (nmax : ℝ) * X0 := rfl
  have hlogQ' : (N : ℝ) * Real.log (2 / δ) ≤
      (nmax : ℝ) * X0 + cc * L + (nmax : ℝ) * Cs * s := by
    have hsum0 : 0 ≤ X0 + ((m : ℝ) + 1) * L + Cs * s := by
      have h2 : 0 ≤ ((m : ℝ) + 1) * L := mul_nonneg (by positivity) hL0
      have h3 : 0 ≤ Cs * s := mul_nonneg hCs0 hs0
      linarith
    have h1 : (N : ℝ) * Real.log (2 / δ) ≤
        (N : ℝ) * (X0 + ((m : ℝ) + 1) * L + Cs * s) :=
      mul_le_mul_of_nonneg_left hlogQ (Nat.cast_nonneg _)
    have h2 : (N : ℝ) * (X0 + ((m : ℝ) + 1) * L + Cs * s) ≤
        (nmax : ℝ) * (X0 + ((m : ℝ) + 1) * L + Cs * s) :=
      mul_le_mul_of_nonneg_right hNle hsum0
    have h3 : (nmax : ℝ) * (X0 + ((m : ℝ) + 1) * L + Cs * s) =
        (nmax : ℝ) * X0 + cc * L + (nmax : ℝ) * Cs * s := by
      dsimp only [cc]
      ring
    linarith [h1, h2, h3.le, h3.ge]
  have habs : Aa + cc * L ≤ Ka * s := by
    have h := habsorb L (Real.exp L / (T.commonBound *
        Real.rpow L (T'.geometry.sidePower + 1))) T'.geometry.sidePower
      hlastReady T'.geometry.sidePower_upper le_rfl
    have h2 : Ka * (Real.exp L / (T.commonBound *
        Real.rpow L (T'.geometry.sidePower + 1))) ≤ Ka * s :=
      mul_le_mul_of_nonneg_left hbuffer hKa
    linarith [h, h2]
  have hfin : logPlusNorm (complexIndependentJet w
      (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α) x₀) ≤
      Aa + cc * L + cs * s := by
    have hcs : cs = c + (nmax : ℝ) * Cs := by
      dsimp only [cs]
    have h1 : Real.log (max 1 M) + c * s + (N : ℝ) * Real.log (2 / δ) ≤
        Real.log (max 1 M) + c * s +
          ((nmax : ℝ) * X0 + cc * L + (nmax : ℝ) * Cs * s) := by
      linarith [hlogQ']
    rw [hAa, hcs]
    linarith [hlogjet, h1]
  calc logPlusNorm (complexIndependentJet w
        (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α) x₀)
      ≤ Aa + cc * L + cs * s := hfin
    _ ≤ Ka * s + Kc * s := add_le_add habs hcsK
    _ = K₀ * s := by rw [show K₀ = Kc + Ka from rfl]; ring

end Hilbert16.OneRateLayers
