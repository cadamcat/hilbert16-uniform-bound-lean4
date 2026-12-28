import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.LeadFringeScales
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ChartDataRoomGerm
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.InverseClockArgument
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableExponentPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableExtractDomain
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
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
import Hilbert16.Retest.PrefixSupport
set_option maxHeartbeats 1600000

/-!
# Scales and arguments at the fringe of the leading band

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- An evaluation of a chart core along a test forces the band determinations of
the test to carry the chart backgrounds at its ordinary values on every room.
Proved directly, so that the estimate is self-contained. -/
private theorem chartBackground_of_evaluation' {a : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {b : Space n} {model : PrimitiveCertificate K}
    {C : RealFlagCoordinates F n b} {A : PrimitiveFlagMap model C} {word : List (Fin a)}
    {array : PairedArray m n b} {E : FlagChartExtension C}
    (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation (J.toCore hm) T) :
    ∀ sign j z, z ∈ (T.geometry.room sign j).domain → ∀ l,
      (T.geometry.determination sign j).background z l = E.background (T.ordinary.value z) l := by
  intro sign j z hz l
  obtain ⟨W, r, -, hzW, -, hpt⟩ := (Ev.background sign j l).locally_represented z hz
  have h1 := (hpt z ⟨hzW, hz⟩).2 []
  rw [Ev.background_identity sign j l z hz] at h1
  have h2 : ((J.toCore hm).background sign j l).value r (T.input z) =
      E.background (complexOrdinaryPart (T.input z)) l :=
    FlagRawJet.flagBackgroundRaw_zero (E := E) l j.castSucc r (T.input z)
  simp only [complexIndependentJet, h2] at h1
  rwa [show complexOrdinaryPart (T.input z) = T.ordinary.value z from by
    funext q; simp [complexOrdinaryPart, PacketTest.input]] at h1

/-- Membership in the gap comparisons, proved directly so that the estimate is
self-contained. -/
private theorem mem_allGapComparisons' {m : ℕ} {g : ℝ} {e : RateExpression m × ℝ} :
    e ∈ allGapComparisons m g ↔ ∃ a b : Fin m, a < b ∧ e = (gapExpression a b, g) := by
  unfold allGapComparisons
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, -, hb⟩
    rw [List.mem_filterMap] at hb
    obtain ⟨b, -, hb⟩ := hb
    by_cases hab : a < b
    · rw [if_pos hab] at hb
      exact ⟨a, b, hab, (Option.some.inj hb).symm⟩
    · rw [if_neg hab] at hb
      simp [hab] at hb
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨a, List.mem_finRange a, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨b, List.mem_finRange b, by rw [if_pos hab]⟩

/-- A fixed multiple of a high enough exponential dominates any constant times
a fixed power of `1 + L`: `exp L / (C (1 + L)^p)` eventually exceeds any
prescribed value. -/
private theorem exists_exp_div_pow_ge (p : ℕ) (C' B : ℝ) (hC' : 0 < C') :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ L : ℝ, T ≤ L → B ≤ Real.exp L / (C' * (1 + L) ^ p) := by
  have hB : Tendsto (fun L : ℝ => Real.exp L / L ^ (p + 1)) atTop atTop :=
    Real.tendsto_exp_div_pow_atTop (p + 1)
  have hev : ∀ᶠ L : ℝ in atTop,
      2 ^ (p + 1) * C' * max B 0 ≤ Real.exp L / L ^ (p + 1) :=
    tendsto_atTop.1 hB (2 ^ (p + 1) * C' * max B 0)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
  refine ⟨max 1 T₀, le_max_left _ _, ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have h6 : 2 ^ (p + 1) * C' * max B 0 ≤ Real.exp L / L ^ (p + 1) :=
    hT₀ L ((le_max_right _ _).trans hL)
  have hE0 : 0 ≤ Real.exp L / L ^ (p + 1) :=
    div_nonneg (Real.exp_pos L).le (by positivity)
  have hfac : 1 / (2 ^ (p + 1) * C') ≤ L ^ (p + 1) / (C' * (1 + L) ^ p) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpowp : (1 + L) ^ p ≤ 2 ^ p * L ^ p := by
      have h2 : 1 + L ≤ 2 * L := by linarith
      have h3 : 0 ≤ 1 + L := by linarith
      calc (1 + L) ^ p ≤ (2 * L) ^ p := pow_le_pow_left₀ h3 h2 p
        _ = 2 ^ p * L ^ p := by rw [mul_pow]
    have hLp : (0 : ℝ) < L ^ p := pow_pos (by linarith) p
    have hpp : L ^ p ≤ L ^ (p + 1) := by
      have h := mul_le_mul_of_nonneg_left hL1 (le_of_lt hLp)
      simpa [pow_succ] using h
    have hC1 : C' * (1 + L) ^ p ≤ C' * (2 ^ p * L ^ p) :=
      mul_le_mul_of_nonneg_left hpowp hC'.le
    have hC2 : C' * (2 ^ p * L ^ p) ≤ 2 ^ (p + 1) * C' * L ^ (p + 1) := by
      have hc : 0 ≤ C' * 2 ^ p := by positivity
      have hstep1 : (C' * 2 ^ p) * L ^ p ≤ (C' * 2 ^ p) * L ^ (p + 1) :=
        mul_le_mul_of_nonneg_left hpp hc
      have hnn : (0 : ℝ) ≤ (C' * 2 ^ p) * L ^ (p + 1) := by positivity
      have hLp1 : (1 : ℝ) ≤ L ^ (p + 1) := one_le_pow₀ hL1
      have hstep2 : (C' * 2 ^ p) * L ^ (p + 1) ≤ (C' * 2 ^ p) * L ^ (p + 1) * 2 := by
        nlinarith
      calc C' * (2 ^ p * L ^ p) = (C' * 2 ^ p) * L ^ p := by ring
        _ ≤ (C' * 2 ^ p) * L ^ (p + 1) := hstep1
        _ ≤ (C' * 2 ^ p) * L ^ (p + 1) * 2 := hstep2
        _ = 2 ^ (p + 1) * C' * L ^ (p + 1) := by rw [pow_succ]; ring
    have hmain : C' * (1 + L) ^ p ≤ 2 ^ (p + 1) * C' * L ^ (p + 1) := hC1.trans hC2
    nlinarith [hmain, hLp]
  have hstep : max B 0 ≤ (Real.exp L / L ^ (p + 1)) * (1 / (2 ^ (p + 1) * C')) := by
    rw [← div_eq_mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr
      (by nlinarith [h6, mul_comm (2 ^ (p + 1) * C') (max B 0)])
  have hprod : (Real.exp L / L ^ (p + 1)) * (1 / (2 ^ (p + 1) * C')) ≤
      (Real.exp L / L ^ (p + 1)) * (L ^ (p + 1) / (C' * (1 + L) ^ p)) :=
    mul_le_mul_of_nonneg_left hfac hE0
  have hEq : (Real.exp L / L ^ (p + 1)) * (L ^ (p + 1) / (C' * (1 + L) ^ p)) =
      Real.exp L / (C' * (1 + L) ^ p) := by
    field_simp
  calc B ≤ max B 0 := le_max_left _ _
    _ ≤ (Real.exp L / L ^ (p + 1)) * (1 / (2 ^ (p + 1) * C')) := hstep
    _ ≤ (Real.exp L / L ^ (p + 1)) * (L ^ (p + 1) / (C' * (1 + L) ^ p)) := hprod
    _ = Real.exp L / (C' * (1 + L) ^ p) := hEq

private theorem complexOrdinaryPart_input {F : FlagSignature m k} {b : Space n}
    {W : PacketRequest m n k b} (T : PacketTest F n b W) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext l
  simp [complexOrdinaryPart, PacketTest.input]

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

private theorem flagFirstIndex_lt_of_pos {m : ℕ} {ν : Space m}
    (hpos : 0 < exponentOfCoordinates m ν) : flagFirstIndex ν < m := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  exact flagFirstIndex_lt_of_exists hex

private theorem flagFirstIndex_pos {m : ℕ} {ν : Space m} (hpos : 0 < exponentOfCoordinates m ν)
    {hf : flagFirstIndex ν < m} : 0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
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

/-- Every small argument of a stable presentation has a first index below `m`,
with positive coefficient and vanishing earlier coefficients. -/
private theorem stableExponent_first {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) (t : Fin (m + 3)) :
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
  refine ⟨⟨flagFirstIndex (stableExponent A t), flagFirstIndex_lt_of_exists hex⟩, rfl, ?_, ?_⟩
  · exact flagFirstIndex_pos hpos
  · intro l hl
    exact flagFirstIndex_zero_of_lt l.isLt hl

private theorem flagShiftFrom_zero {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (ν : Space m) (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 ν x = Complex.exp (-∑ l : Fin m, (ν l : ℂ) * flagScales E x l) := by
  unfold flagShiftFrom
  have : (fun l : Fin m => (if 0 ≤ l.val then (ν l : ℂ) * flagScales E x l else 0)) =
      fun l => (ν l : ℂ) * flagScales E x l := by
    funext l
    simp
  rw [this]

/-- The holomorphic factors of the stable presentation are bounded on the
working ordinary rooms of the plan. -/
private theorem exists_stableFactor_bound (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    ∃ K₁ : ℝ, ∀ (R' : PacketRequest m n k b)
      (T : PacketTest F n b (stableRequestPlan X C hC A word R').working) sign (j : Fin m) z,
      z ∈ (T.geometry.room sign j).domain → ∀ t,
        ‖stableFactor (stableChartData A) t (T.ordinary.value z)‖ ≤ K₁ := by
  have hball : Metric.ball (complexify b) (2 * stableChartRadius A) ⊆
      (stableBaseChartData A).ordinaryDomain :=
    (Metric.ball_subset_ball (by linarith [stableChartRadius_pos A])).trans
      (ball_stableChartRadius A)
  obtain ⟨K₁, hK₁⟩ := exists_stableFactor_restrict_bound (stableBaseChartData A)
    (stableChartRadius_pos A) hball
  refine ⟨K₁, ?_⟩
  intro R' T sign j z hz t
  refine hK₁ _ ?_ t
  exact (fitPlanRoom_inside _ _ (isOpen_stablePlanRoom X C hC A word _)
    (germ_mem_stablePlanRoom X C hC A word _)
    ((T.room_ordinary_range hz).2)).1.1


/-- A positive linear combination of later real parts whose leading coefficient
at the first index dominates all later coefficients is nonnegative, and the
whole sum is at least half the leading term. -/
private theorem exponent_sum_lower {m : ℕ} (ν : Space m) (f : Fin m) (Z : Fin m → ℝ)
    (hfpos : 0 < ν f) (hfzero : ∀ l : Fin m, l.val < f.val → ν l = 0)
    (hZf : 0 ≤ Z f) (hZpos : ∀ l : Fin m, f < l → 0 ≤ Z l)
    (hratio : ∀ l : Fin m, f < l → Z l ≤
      (1 / (2 * (1 + ∑ s : Fin m, if f < s then |ν s| / ν f else 0))) * Z f) :
    ν f / 2 * Z f ≤ ∑ l, ν l * Z l := by
  classical
  set Fs : Finset (Fin m) := Finset.univ.filter (fun l => f < l) with hFs
  set S : ℝ := ∑ s : Fin m, if f < s then |ν s| / ν f else 0 with hS
  set c : ℝ := 1 / (2 * (1 + S)) with hc
  have hS0 : 0 ≤ S := by
    rw [hS]; exact Finset.sum_nonneg fun s _ => by split_ifs <;> positivity
  have hden : 0 < 1 + S := by linarith
  have hc_le : c * 2 * S ≤ 1 := by
    have hrew : 1 / (2 * (1 + S)) * 2 * S = S / (1 + S) := by
      field_simp
    rw [hc, hrew, div_le_one hden]
    linarith
  have hνf : ν f ≠ 0 := ne_of_gt hfpos
  have hsum_abs : (∑ l ∈ Fs, |ν l|) = ν f * S := by
    rw [hFs, hS, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hfl : f < l
    · rw [if_pos hfl, if_pos hfl]
      field_simp
    · rw [if_neg hfl, if_neg hfl, mul_zero]
  have hterm : ∀ l ∈ Finset.univ.erase f, -(c * |ν l| * Z f) ≤ ν l * Z l := by
    intro l hl
    have hne : l ≠ f := (Finset.mem_erase.mp hl).1
    by_cases hlf : l.val < f.val
    · rw [hfzero l hlf]; simp
    · have hfl : f < l := Fin.lt_def.mpr (by omega)
      have hZl := hZpos l hfl
      have h2 : |ν l| * Z l ≤ |ν l| * (c * Z f) :=
        mul_le_mul_of_nonneg_left (hratio l hfl) (abs_nonneg _)
      have h1 : -(c * |ν l| * Z f) ≤ -(|ν l| * Z l) := by nlinarith [h2]
      have h3 : -(|ν l| * Z l) ≤ ν l * Z l := by
        have h4 : -|ν l| ≤ ν l := neg_abs_le _
        have h5 := mul_le_mul_of_nonneg_right h4 hZl
        rwa [neg_mul] at h5
      exact h1.trans h3
  have hsubset : Fs ⊆ Finset.univ.erase f := by
    intro l hl
    rw [hFs, Finset.mem_filter] at hl
    exact Finset.mem_erase.mpr ⟨ne_of_gt hl.2, Finset.mem_univ l⟩
  have hsum_erase_abs : (∑ l ∈ Finset.univ.erase f, |ν l|) = ∑ l ∈ Fs, |ν l| := by
    have h := Finset.sum_sdiff (f := fun l => |ν l|) hsubset
    have hz : ∑ x ∈ Finset.univ.erase f \ Fs, |ν x| = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_sdiff] at hl
      obtain ⟨hl1, hl2⟩ := hl
      have hne : l ≠ f := (Finset.mem_erase.mp hl1).1
      have hnot : ¬ f < l := fun hlt =>
        hl2 (by rw [hFs, Finset.mem_filter]; exact ⟨Finset.mem_univ l, hlt⟩)
      have hle : l ≤ f := le_of_not_gt hnot
      have hlf : l.val < f.val := by
        rcases lt_or_eq_of_le (Fin.le_def.mp hle) with hh | hh
        · exact hh
        · exact absurd (Fin.ext hh) hne
      rw [hfzero l hlf, abs_zero]
    rw [← h]
    rw [hz, zero_add]
  have hsum_erase : -(c * Z f * (ν f * S)) ≤ ∑ l ∈ Finset.univ.erase f, ν l * Z l := by
    have h1 : -∑ l ∈ Finset.univ.erase f, (c * |ν l| * Z f) ≤
        ∑ l ∈ Finset.univ.erase f, ν l * Z l := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hterm
    have h2 : (∑ l ∈ Finset.univ.erase f, (c * |ν l| * Z f)) =
        c * Z f * (∑ l ∈ Finset.univ.erase f, |ν l|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [h2, hsum_erase_abs, hsum_abs] at h1
    linarith
  have hsplit : ∑ l, ν l * Z l = ν f * Z f + ∑ l ∈ Finset.univ.erase f, ν l * Z l := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ f)]
    ring
  rw [hsplit]
  have hkey : c * Z f * (ν f * S) ≤ ν f / 2 * Z f := by
    have heq : c * Z f * (ν f * S) = (c * 2 * S) * (ν f / 2 * Z f) := by ring
    rw [heq]
    have h2 : 0 ≤ ν f / 2 * Z f := mul_nonneg (by linarith) hZf
    calc (c * 2 * S) * (ν f / 2 * Z f) ≤ 1 * (ν f / 2 * Z f) :=
          mul_le_mul_of_nonneg_right hc_le h2
      _ = ν f / 2 * Z f := one_mul _
  linarith [hsum_erase, hkey]

/-- The triangular scale iteration is stable at a node once all later nodes have
been processed. -/
private theorem flagScaleStep_iterate_stable' {m k : ℕ} (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F B X)^[d + 1] 0 i = (flagScaleStep F B X)^[d] 0 i := by
  intro d
  induction d with
  | zero => intro i hi; omega
  | succ d ih =>
      intro i _
      let T := flagScaleStep F B X
      have ih' : ∀ j : Fin m, m - d ≤ j.val → (T^[d + 1] 0) j = (T^[d] 0) j := ih
      have hleft : (T^[d + 1 + 1] 0) i = flagScaleStep F B X (T^[d + 1] 0) i :=
        congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = flagScaleStep F B X (T^[d] 0) i :=
        congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dif_neg hfree]
        refine congrArg Complex.exp (congrArg (fun z : ℂ => z + B i) ?_)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · simp [F.triangular i j hji]
        · have hval : i.val < j.val := by
            simpa only [Fin.lt_def] using lt_of_not_ge hji
          rw [ih' j (by omega)]

/-- The complex flag scale at a dependent node is the exponential of its own
affine combination plus its chart background. -/
private theorem flagScales_dependent {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) {E : FlagChartExtension D}
    (x : ComplexSpace (n + k)) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScales E x i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScales E x j +
        E.background (complexOrdinaryPart x) i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x))^[m + 1] 0 j =
      (flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x))^[m] 0 j :=
    fun j => flagScaleStep_iterate_stable' F _ _ m j (by simp)
  have hfixed : flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x)
      (flagScaleVector F (E.background (complexOrdinaryPart x)) (complexFreePart x)) =
      flagScaleVector F (E.background (complexOrdinaryPart x)) (complexFreePart x) := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScales, flagScaleVector, flagScaleStep, dif_neg hi] using hcoord.symm

/-- The first index of the primary clock coefficient is the leading node. -/
private theorem flagFirstIndex_primary_coeff {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) :
    flagFirstIndex (stablePrimary A).coefficient = (stableLeadNode A).val := by
  have hspec := (stablePrimary A).positive_leading.choose_spec
  have hpos : 0 < (stablePrimary A).coefficient (stableLeadNode A) := by
    simpa only [stableLeadNode] using hspec.1
  have hzero : ∀ j, j < stableLeadNode A → (stablePrimary A).coefficient j = 0 := by
    simpa only [stableLeadNode] using hspec.2
  have hex : ∃ l : ℕ, ∃ hl : l < m, (stablePrimary A).coefficient ⟨l, hl⟩ ≠ 0 :=
    ⟨(stableLeadNode A).val, (stableLeadNode A).isLt, by simpa using hpos.ne'⟩
  rw [flagFirstIndex_eq_of_exists hex]
  apply le_antisymm
  · exact Nat.find_min' hex ⟨(stableLeadNode A).isLt, by simpa using hpos.ne'⟩
  · by_contra hnot
    push Not at hnot
    exact (Nat.find_spec hex).2 (by
      have := hzero ⟨Nat.find hex, (Nat.find_spec hex).1⟩ (Fin.lt_def.mpr hnot)
      simpa using this)

/-- The first index of the clock coefficient minus the leading row is the
leading node. -/
private theorem flagFirstIndex_subRow {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) :
    flagFirstIndex ((stablePrimary A).coefficient - F.coefficient (stableLeadNode A)) =
      (stableLeadNode A).val := by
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
  rw [flagFirstIndex_eq_of_exists hex]
  apply le_antisymm
  · exact Nat.find_min' hex ⟨(stableLeadNode A).isLt, by simpa using hA.ne'⟩
  · by_contra hnot
    push Not at hnot
    exact (Nat.find_spec hex).2 (by
      have := hz ⟨Nat.find hex, (Nat.find_spec hex).1⟩ hnot
      simpa using this)

/-- A tuple vanishing on the indices up to `N < m` has first index at least
`N + 1`. -/
private theorem flagFirstIndex_not_lt_of_vanish {m : ℕ} {ν : Space m} {N : ℕ} (hN : N < m)
    (hv : ∀ l : Fin m, l.val ≤ N → ν l = 0) : ¬ flagFirstIndex ν < N + 1 := by
  intro hlt
  classical
  by_cases h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0
  · have hff : flagFirstIndex ν < m := by
      rw [flagFirstIndex_eq_of_exists h]; exact (Nat.find_spec h).1
    have hffN : flagFirstIndex ν ≤ N := by omega
    have hz := hv ⟨flagFirstIndex ν, hff⟩ hffN
    have hidx : (⟨flagFirstIndex ν, hff⟩ : Fin m) = ⟨Nat.find h, (Nat.find_spec h).1⟩ :=
      Fin.ext (flagFirstIndex_eq_of_exists h)
    rw [hidx] at hz
    exact (Nat.find_spec h).2 hz
  · simp only [flagFirstIndex, dif_neg h] at hlt
    omega

/-- At the ratio slot of a used node, the exponent is the row difference. -/
private theorem stableExponent_ratioSlot {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) (l : Fin m) (hused : StableRatioUsed A l) :
    stableExponent A (stableRatioIndex l) =
      (fun j => F.coefficient (stableLeadNode A) j - F.coefficient l j) := by
  classical
  have hval : (stableRatioIndex l).val = l.val + 3 := rfl
  have h3 : 3 ≤ (stableRatioIndex l).val := by omega
  have hne0 : (stableRatioIndex l).val ≠ 0 := by omega
  have hne1 : (stableRatioIndex l).val ≠ 1 := by omega
  have hne2 : (stableRatioIndex l).val ≠ 2 := by omega
  funext j
  have hrn : stableRatioNode (stableRatioIndex l) h3 = l := by
    apply Fin.ext
    simp only [stableRatioNode, hval]
    omega
  simp only [stableExponent, hne0, hne1, hne2, dif_pos h3, hrn, hused, if_true]
  simp

/-- At the ratio slot of a used node the factor is the background ratio. -/
private theorem stableFactor_ratioSlot {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E)
    (l : Fin m) (w : ComplexSpace n) (hused : StableRatioUsed A l) :
    stableFactor Y (stableRatioIndex l) w =
      Complex.exp (E.background w l - E.background w (stableLeadNode A)) := by
  classical
  have hval : (stableRatioIndex l).val = l.val + 3 := rfl
  have h3 : 3 ≤ (stableRatioIndex l).val := by omega
  have hne0 : (stableRatioIndex l).val ≠ 0 := by omega
  have hne1 : (stableRatioIndex l).val ≠ 1 := by omega
  have hne2 : (stableRatioIndex l).val ≠ 2 := by omega
  have hrn : stableRatioNode (stableRatioIndex l) h3 = l := by
    apply Fin.ext
    simp only [stableRatioNode, hval]
    omega
  simp only [stableFactor, hne0, hne1, hne2, dif_pos h3, hrn, hused, if_true]
  simp

/-- The exponential of the row difference of the leading node and a dependent
node, times the background ratio, is the scale quotient. -/
private theorem exp_rowDiff_background {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (x : ComplexSpace (n + k)) {l : Fin m}
    (hi : stableLeadNode A ∉ Set.range F.freeNode) (hl : l ∉ Set.range F.freeNode) :
    Complex.exp (-∑ j, ((F.coefficient (stableLeadNode A) j - F.coefficient l j : ℝ) : ℂ) *
        flagScales E x j) *
      Complex.exp (E.background (complexOrdinaryPart x) l -
        E.background (complexOrdinaryPart x) (stableLeadNode A)) =
      flagScales E x l / flagScales E x (stableLeadNode A) := by
  have hiEq := flagScales_dependent A (E := E) x hi
  have hlEq := flagScales_dependent A (E := E) x hl
  set A' : ℂ := ∑ j, (F.coefficient (stableLeadNode A) j : ℂ) * flagScales E x j with hA'
  set C' : ℂ := ∑ j, (F.coefficient l j : ℂ) * flagScales E x j with hC'
  set Bi : ℂ := E.background (complexOrdinaryPart x) (stableLeadNode A) with hBi
  set Bl : ℂ := E.background (complexOrdinaryPart x) l with hBl
  have hsplit : (∑ j, ((F.coefficient (stableLeadNode A) j - F.coefficient l j : ℝ) : ℂ) *
      flagScales E x j) = A' - C' := by
    rw [hA', hC', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have hiZ : flagScales E x (stableLeadNode A) = Complex.exp (A' + Bi) := hiEq
  have hlZ : flagScales E x l = Complex.exp (C' + Bl) := hlEq
  rw [hsplit, hiZ, hlZ, ← Complex.exp_sub, ← Complex.exp_add]
  congr 1
  ring

/-- Slot `0` of the stable presentation is the primary clock coefficient. -/
private theorem stableExponent_zero_eq {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) :
    stableExponent A (⟨0, by omega⟩ : Fin (m + 3)) = (stablePrimary A).coefficient := by
  unfold stableExponent
  simp

/-- Slot `1` of the stable presentation is the primary clock coefficient minus
the leading row. -/
private theorem stableExponent_one_eq {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) :
    stableExponent A (⟨1, by omega⟩ : Fin (m + 3)) =
      ((stablePrimary A).coefficient - F.coefficient (stableLeadNode A)) := by
  unfold stableExponent
  simp

/-- Slot `0` of the stable presentation has first index the leading node, so it
is early at every band past the leading node. -/
private theorem stableEarly_zero {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) (X : StableChargeDescription Φ)
    (word : List (Fin a)) {E : FlagChartExtension D} (Y : StableChartData A E) {j : ℕ}
    (hj : (stableLeadNode A).val < j) :
    (stablePresentation X C word Y 0 0).Early j (0 : Fin (m + 3)) := by
  show flagFirstIndex (stableExponent A (0 : Fin (m + 3))) < j
  have h0 : stableExponent A (0 : Fin (m + 3)) = (stablePrimary A).coefficient := by
    unfold stableExponent; simp
  rw [h0, flagFirstIndex_primary_coeff]
  exact hj

/-- Slot `1` of the stable presentation has first index the leading node, so it
is early at every band past the leading node. -/
private theorem stableEarly_one {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) (X : StableChargeDescription Φ)
    (word : List (Fin a)) {E : FlagChartExtension D} (Y : StableChartData A E) {j : ℕ}
    (hj : (stableLeadNode A).val < j) :
    (stablePresentation X C word Y 0 0).Early j (1 : Fin (m + 3)) := by
  show flagFirstIndex (stableExponent A (1 : Fin (m + 3))) < j
  have h1 : stableExponent A (1 : Fin (m + 3)) =
      ((stablePrimary A).coefficient - F.coefficient (stableLeadNode A)) := by
    unfold stableExponent; simp
  rw [h1, flagFirstIndex_subRow]
  exact hj

/-- Slot `2` of the stable presentation has exponent the leading row. -/
private theorem stableExponent_two_eq {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) :
    stableExponent A (⟨2, by omega⟩ : Fin (m + 3)) = F.coefficient (stableLeadNode A) := by
  have h0 : (⟨2, by omega⟩ : Fin (m + 3)).val ≠ 0 := by simp
  have h1 : (⟨2, by omega⟩ : Fin (m + 3)).val ≠ 1 := by simp
  have h2 : (⟨2, by omega⟩ : Fin (m + 3)).val = 2 := rfl
  unfold stableExponent
  rw [if_neg h0, if_neg h1, if_pos h2]

/-- At band `i + 1` the argument of slot `2` is the inverse leading clock. -/
private theorem argument_two {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E)
    (x : ComplexSpace (n + k)) :
    (stablePresentation X C word Y 0 0).argument (2 : Fin (m + 3)) x =
      1 / ((stableLeadCoeff A : ℂ) * flagScales E x (stableLeadNode A)) :=
  stableArgument_two_eq X C word Y x

/-- The point of evaluation at band `j` of the stable presentation has, at a slot
that is not extracted there, the actual value of the small argument. -/
private theorem pointAt_of_not_early {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E)
    (j : ℕ) (s : Fin (m + 3)) (x : ComplexSpace (n + k))
    (h : ¬ (stablePresentation X C word Y 0 0).Early j s) :
    ((stablePresentation X C word Y 0 0).pointAt j x).1 s =
      (stablePresentation X C word Y 0 0).argument s x := by
  simp only [FlagPresentation.pointAt, dite_eq_left]
  exact if_neg h

/-- The late small argument at a used ratio slot of a dependent node is the
quotient of the two scales. -/
private theorem argument_ratioSlot {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E)
    (l : Fin m) (hused : StableRatioUsed A l) (x : ComplexSpace (n + k))
    (hi : stableLeadNode A ∉ Set.range F.freeNode) (hl : l ∉ Set.range F.freeNode) :
    (stablePresentation X C word Y 0 0).argument (stableRatioIndex l) x =
      flagScales E x l / flagScales E x (stableLeadNode A) := by
  show flagShiftFrom E 0 (stableExponent A (stableRatioIndex l)) x *
      stableFactor Y (stableRatioIndex l) (complexOrdinaryPart x) = _
  rw [stableExponent_ratioSlot A l hused, stableFactor_ratioSlot Y l _ hused,
    flagShiftFrom_zero]
  exact exp_rowDiff_background x hi hl

/-- The inverse leading clock has modulus at most the inverse of the leading
scale times the inverse coefficient, hence at most one once the leading scale
is at least `1/A₀`. -/
private theorem norm_inv_lead_clock_le {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (x : ComplexSpace (n + k))
    (hZ : 1 ≤ stableLeadCoeff A * ‖flagScales E x (stableLeadNode A)‖) :
    ‖1 / ((stableLeadCoeff A : ℂ) * flagScales E x (stableLeadNode A))‖ ≤ 1 := by
  have hA0 := stableLeadCoeff_pos A
  rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0]
  have hpos : 0 < stableLeadCoeff A * ‖flagScales E x (stableLeadNode A)‖ :=
    lt_of_lt_of_le zero_lt_one hZ
  rw [div_le_one hpos]
  exact hZ

/-- The late small argument of a used ratio slot at the dependence `l` of a used
node is the quotient of the scales, whose modulus is at most one when the later
scale is at most the leading one. -/
private theorem norm_ratioSlot_le {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E)
    (l : Fin m) (hused : StableRatioUsed A l) (x : ComplexSpace (n + k))
    (hi : stableLeadNode A ∉ Set.range F.freeNode) (hl : l ∉ Set.range F.freeNode)
    (hle : ‖flagScales E x l‖ ≤ ‖flagScales E x (stableLeadNode A)‖)
    (hzi : 0 < ‖flagScales E x (stableLeadNode A)‖) :
    ‖(stablePresentation X C word Y 0 0).argument (stableRatioIndex l) x‖ ≤ 1 := by
  rw [argument_ratioSlot X word Y l hused x hi hl, norm_div, div_le_one hzi]
  exact hle

/-- Every point of the stable plan's ordinary room lies in the stable prefix
domain, once its non-extracted small arguments are at most `δ` and its clock
remainder is bounded. -/
private theorem mem_prefixDomain {C : StableCertificate K S}
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (X : StableChargeDescription Φ) (j : ℕ) {x : ComplexSpace (n + k)} {K₀ : ℝ}
    (hord : complexOrdinaryPart x ∈ stableBoxRoom B (stableChartData A))
    (hK₀ : ‖(stableChartData A).clock.value (complexOrdinaryPart x)‖ ≤ K₀)
    (hsmall : ∀ s : Fin (m + 3),
      ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j s →
        ‖(stablePresentation X C word (stableChartData A) 0 0).argument s x‖ ≤
          1 / (4 * (1 + ∑ l, |stableRatioCoeff A l| + K₀))) :
    x ∈ stablePrefixDomain X C word (stableChartData A) j := by
  refine ⟨stablePresentation_mem_extractDomain X C word (stableChartData A) j hord hK₀ hsmall, ?_⟩
  have hm0 : 0 ≤ stableBoxMargin B A := le_max_left 0 _
  exact stableBoundedBox_mono (by linarith) (by linarith) hord.2

/-- The argument of slot `2` after the leading band is at most one, uniform in
the leading scale once the leading coefficient is at least one and the leading
scale exceeds one. -/
private theorem norm_inv_clock_mul_le {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (x : ComplexSpace (n + k))
    (hZ : 1 ≤ stableLeadCoeff A * ‖flagScales E x (stableLeadNode A)‖) :
    ‖1 / ((stableLeadCoeff A : ℂ) * flagScales E x (stableLeadNode A))‖ ≤ 1 :=
  norm_inv_lead_clock_le x hZ

/-- The argument at an unused ratio slot of a dependent leading node is early at
every band past the leading node. -/
private theorem stableEarly_ratioUnused {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) (X : StableChargeDescription Φ)
    (word : List (Fin a)) {E : FlagChartExtension D} (Y : StableChartData A E)
    {j : ℕ} (hj : (stableLeadNode A).val < j) (s : Fin (m + 3)) (h3 : 3 ≤ s.val)
    (hnot : ¬ StableRatioUsed A (stableRatioNode s h3)) :
    (stablePresentation X C word Y 0 0).Early j s := by
  show flagFirstIndex (stableExponent A s) < j
  have hexp : stableExponent A s = (stablePrimary A).coefficient := by
    unfold stableExponent
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), dif_pos h3, if_neg hnot]
  rw [hexp, flagFirstIndex_primary_coeff]
  exact hj

/-- The inverse index `σ(i)` lies strictly past the leading node, and the
leading row vanishes before it. -/
private theorem stableInverseIndex_spec {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) :
    ∃ (f : Fin m), stableInverseIndex A = f.val ∧ (stableLeadNode A).val < f.val ∧
      ∀ (l : Fin m), l.val < f.val → F.coefficient (stableLeadNode A) l = 0 := by
  have hdep : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs (stableLeadNode A) (ne_of_gt (stableLeadCoeff_pos A))
  obtain ⟨j', hij', hpos, hzero⟩ := F.leading (stableLeadNode A) hdep
  have hex : ∃ l : ℕ, ∃ hl : l < m, F.coefficient (stableLeadNode A) ⟨l, hl⟩ ≠ 0 :=
    ⟨j'.val, j'.isLt, by simpa using hpos.ne'⟩
  have hlt : stableInverseIndex A < m := by
    dsimp only [stableInverseIndex]; exact flagFirstIndex_lt_of_exists hex
  refine ⟨⟨stableInverseIndex A, hlt⟩, rfl, ?_, ?_⟩
  · dsimp only [stableInverseIndex]
    rw [flagFirstIndex_eq_of_exists hex]
    have hle : Nat.find hex ≤ j'.val :=
      Nat.find_min' hex ⟨j'.isLt, by simpa using hpos.ne'⟩
    have hlt'' : Nat.find hex < m := (Nat.find_spec hex).1
    have hne := (Nat.find_spec hex).2
    by_contra hnot
    push Not at hnot
    have hle2 : Nat.find hex < j'.val := by
      have := j'.isLt; omega
    exact hne (hzero ⟨Nat.find hex, hlt''⟩ hle2)
  · intro l hl
    dsimp only [stableInverseIndex] at hl
    exact flagFirstIndex_zero_of_lt l.isLt hl

/-- Slot `2` is not extracted at the band just past the leading node: its first
index is the inverse index `σ(i)`, which lies at or beyond that band. -/
private theorem stableEarly_two' {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) (X : StableChargeDescription Φ)
    (word : List (Fin a)) {E : FlagChartExtension D} (Y : StableChartData A E) :
    ¬ (stablePresentation X C word Y 0 0).Early ((stableLeadNode A).val + 1)
      (2 : Fin (m + 3)) := by
  show ¬ flagFirstIndex (stableExponent A (2 : Fin (m + 3))) < (stableLeadNode A).val + 1
  have h2 : (2 : Fin (m + 3)).val = 2 := rfl
  have h0 : (2 : Fin (m + 3)).val ≠ 0 := by rw [h2]; norm_num
  have h1 : (2 : Fin (m + 3)).val ≠ 1 := by rw [h2]; norm_num
  have hexp : stableExponent A (2 : Fin (m + 3)) = F.coefficient (stableLeadNode A) := by
    unfold stableExponent
    rw [if_neg h0, if_neg h1, if_pos h2]
  obtain ⟨f, hf, hlf, hzero⟩ := stableInverseIndex_spec A
  have hfi : flagFirstIndex (F.coefficient (stableLeadNode A)) = f.val := by
    dsimp only [stableInverseIndex] at hf
    exact hf
  rw [hexp, hfi]
  omega

/-- The inverse index `σ(i)` exceeds the leading node, so `i + 1 ≤ σ(i)`. -/
private theorem lead_succ_le_inverseIndex {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) :
    (stableLeadNode A).val + 1 ≤ stableInverseIndex A := by
  obtain ⟨f, hf, hlf, _⟩ := stableInverseIndex_spec A
  omega

/-- The small arguments at the band just past the leading node, other than the
inverse leading clock and the used ratios, are extracted there. -/
private theorem stableEarly_not_mem {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) (X : StableChargeDescription Φ)
    (word : List (Fin a)) {E : FlagChartExtension D} (Y : StableChartData A E)
    (s : Fin (m + 3)) (hs2 : s ≠ 2) (h3 : 3 ≤ s.val) :
    ¬ StableRatioUsed A (stableRatioNode s (by omega)) →
    (stablePresentation X C word Y 0 0).Early ((stableLeadNode A).val + 1) s := by
  intro hnot
  show flagFirstIndex (stableExponent A s) < (stableLeadNode A).val + 1
  have hexp : stableExponent A s = (stablePrimary A).coefficient := by
    unfold stableExponent
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), dif_pos h3, if_neg hnot]
  rw [hexp, flagFirstIndex_primary_coeff]
  omega

/-- Membership in the prefix domain of the next band from the small-argument
bound at that band, the box-room membership and the clock bound. -/
private theorem prefixDomain_of_nextBand {C : StableCertificate K S}
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (X : StableChargeDescription Φ) {x : ComplexSpace (n + k)} {K₀ : ℝ}
    (hord : complexOrdinaryPart x ∈ stableBoxRoom B (stableChartData A))
    (hK₀ : ‖(stableChartData A).clock.value (complexOrdinaryPart x)‖ ≤ K₀)
    (hsmall : ∀ s : Fin (m + 3),
      ¬ (stablePresentation X C word (stableChartData A) 0 0).Early ((stableLeadNode A).val + 1) s →
        ‖(stablePresentation X C word (stableChartData A) 0 0).argument s x‖ ≤
          1 / (4 * (1 + ∑ l, |stableRatioCoeff A l| + K₀))) :
    x ∈ stablePrefixDomain X C word (stableChartData A) ((stableLeadNode A).val + 1) :=
  mem_prefixDomain hC A word X ((stableLeadNode A).val + 1) hord hK₀ hsmall

/-- The scaling of the late arguments at the band just past the leading node:
`h₀` contributes `1/(A₀ ‖Z_i‖)` and each used ratio slot a factor
`‖Z_l‖/‖Z_i‖`, both at most `δ` once the leading scale is large and the ratio
of any later scale to the leading one is at most `δ/2`. -/
private theorem late_argument_nextBand_le_delta {C : StableCertificate K S}
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (X : StableChargeDescription Φ) {E : FlagChartExtension D} (Y : StableChartData A E)
    (x : ComplexSpace (n + k)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hLe : ∀ l : Fin m, StableRatioUsed A l → ‖flagScales E x l‖ ≤ δ / 2 * ‖flagScales E x (stableLeadNode A)‖)
    (hinv : ‖1 / ((stableLeadCoeff A : ℂ) * flagScales E x (stableLeadNode A))‖ ≤ δ)
    (hZiNe : flagScales E x (stableLeadNode A) ≠ 0)
    (hi : stableLeadNode A ∉ Set.range F.freeNode)
    (hl : ∀ l : Fin m, StableRatioUsed A l → l ∉ Set.range F.freeNode) :
    ∀ s : Fin (m + 3), ¬ (stablePresentation X C word Y 0 0).Early ((stableLeadNode A).val + 1) s →
      ‖(stablePresentation X C word Y 0 0).argument s x‖ ≤ δ := by
  intro s hs
  have hlead_lt : (stableLeadNode A).val < (stableLeadNode A).val + 1 := by omega
  by_cases hval : s.val = 0
  · have h0 := stableEarly_zero A X word Y hlead_lt
    rw [show s = 0 from Fin.ext hval] at hs
    exact absurd h0 hs
  by_cases hval1 : s.val = 1
  · have h1 := stableEarly_one A X word Y hlead_lt
    rw [show s = 1 from Fin.ext hval1] at hs
    exact absurd h1 hs
  by_cases hval2 : s.val = 2
  · have hs2 : s = (2 : Fin (m + 3)) := Fin.ext hval2
    rw [hs2, argument_two X word Y x]
    exact hinv
  · have h3 : 3 ≤ s.val := by omega
    have hlt3 : s.val - 3 < m := by omega
    let l : Fin m := ⟨s.val - 3, hlt3⟩
    have hs' : s = stableRatioIndex l := by
      apply Fin.ext
      show s.val = l.val + 3
      simp only [l]
      omega
    have hrn : stableRatioNode s h3 = l := by
      apply Fin.ext
      show s.val - 3 = l.val
      simp only [l]
    rw [hs']
    by_cases hused : StableRatioUsed A l
    · rw [argument_ratioSlot X word Y l hused x hi (hl l hused), norm_div]
      have hZi : (0:ℝ) < ‖flagScales E x (stableLeadNode A)‖ := norm_pos_iff.mpr hZiNe
      rw [div_le_iff₀ hZi]
      have hle := hLe l hused
      nlinarith [norm_nonneg (flagScales E x l)]
    · exfalso
      have hused' : ¬ StableRatioUsed A (stableRatioNode s h3) := by rw [hrn]; exact hused
      have hne2 : s ≠ 2 := by
        intro h
        rw [h] at hval2
        exact absurd hval2 (by norm_num)
      exact hs (stableEarly_not_mem A X word Y s hne2 h3 hused')


/-- On the fringe of the leading band, every used ratio slot has a later scale
not exceeding the leading one, once the gap of the reference logarithms is at
least `gL`. -/
private theorem ratioSlot_scale_le_fringe {n m k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {P : FreePath F} {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D}
    {DE : FlagChartExtension D}
    (G : AngularGeometry P) {sign : Bool} {z : ℂ}
    {x : ComplexSpace (n + k)}
    (hz : z ∈ (G.room sign (stableLeadNode A)).fringe)
    (hε : G.error.value z.re ≤ 1 / 10)
    (hscale : ∀ l, flagScales DE x l = (G.determination sign (stableLeadNode A)).scale l z)
    (hgap : ∀ l : Fin m, stableLeadNode A < l → (1 : ℝ) / 5 ≤
      P.referenceLog (stableLeadNode A) z.re - P.referenceLog l z.re) :
    ∀ l : Fin m, StableRatioUsed A l → ‖flagScales DE x l‖ ≤
      ‖flagScales DE x (stableLeadNode A)‖ := by
  intro l hused
  have hil : stableLeadNode A < l := by
    rcases lt_trichotomy (stableLeadNode A) l with h | h | h
    · exact h
    · exact absurd h.symm hused.1
    · exact absurd ((stablePrimary A).positive_leading.choose_spec.2 l h) hused.2
  rw [hscale l, hscale (stableLeadNode A)]
  have hZl : ‖(G.determination sign (stableLeadNode A)).scale l z‖ =
      Real.exp (((G.determination sign (stableLeadNode A)).logarithm l z).re) := by
    simp only [BandDetermination.scale, Complex.norm_exp]
  have hZi : ‖(G.determination sign (stableLeadNode A)).scale (stableLeadNode A) z‖ =
      Real.exp (((G.determination sign (stableLeadNode A)).logarithm (stableLeadNode A) z).re) := by
    simp only [BandDetermination.scale, Complex.norm_exp]
  rw [hZl, hZi, Real.exp_le_exp]
  have h1 := (abs_le.mp (G.angular_real sign (stableLeadNode A) l z hil.le hz.1)).2
  have h2 := (abs_le.mp (G.angular_real sign (stableLeadNode A) (stableLeadNode A) z le_rfl hz.1)).1
  have hg := hgap l hil
  linarith

/-- The leading scale is at least one, and at most the square of its own real
part, on the fringe of the leading band, beyond the leading-logarithm
threshold. -/
private theorem lead_scale_one_and_sq {m k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {i : Fin m} {z : ℂ}
    {Bx : ℝ} (hBx1 : 1 ≤ Bx)
    (hz : z ∈ (G.room sign i).fringe)
    (hε : G.error.value z.re ≤ 1 / 10)
    (hCb : G.constant ≤ Bx)
    (hL : Real.exp (1 / 10) ≤ Real.exp (P.referenceLog i z.re) /
      (Bx ^ 2 * (1 + P.referenceLog i z.re) ^ 10)) :
    1 ≤ ((G.determination sign i).scale i z).re ∧
      ‖(G.determination sign i).scale i z‖ ≤ (((G.determination sign i).scale i z).re) ^ 2 := by
  have hzD := hz.1
  have hside := hz.2.2
  set L := P.referenceLog i z.re with hLdef
  have hL1 : 1 ≤ L := by
    have := G.reference_positive sign i i z.re hzD.1
    linarith
  have hZi_norm : ‖(G.determination sign i).scale i z‖ =
      Real.exp (((G.determination sign i).logarithm i z).re) := by
    simp only [BandDetermination.scale, Complex.norm_exp]
  have hZi_ub : ‖(G.determination sign i).scale i z‖ ≤ Real.exp (L + 1 / 10) := by
    rw [hZi_norm]
    apply Real.exp_le_exp.mpr
    have h1 := (abs_le.mp (G.angular_real sign i i z le_rfl hzD)).2
    linarith
  have hZi_lb : Real.exp L / (Bx * (1 + L) ^ 5) ≤
      ((G.determination sign i).scale i z).re := by
    have hinward := G.inward_buffer sign i z hzD hside
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.univ.filter (i < ·),
        ((G.determination sign i).scale l z).re := by
      refine Finset.sum_nonneg fun l hl => ?_
      have hil : i ≤ l := (Finset.mem_filter.mp hl).2.le
      refine (lt_of_lt_of_le ?_ (G.retained_buffer sign i l z hil hzD)).le
      have hLl := G.reference_positive sign i l z.re hzD.1
      exact div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
    have hwSum : 0 ≤ G.sideWeight * (∑ l ∈ Finset.univ.filter (i < ·),
        ((G.determination sign i).scale l z).re) :=
      mul_nonneg G.sideWeight_positive.le hsum_nn
    have hmu : P.scale i z.re / (G.constant *
        Real.rpow (P.referenceLog i z.re) (G.sidePower + 1)) ≤
        ((G.determination sign i).scale i z).re := by linarith only [hinward, hwSum]
    rw [show P.scale i z.re = Real.exp L from rfl] at hmu
    have hrpow : Real.rpow L (G.sidePower + 1) ≤ (1 + L) ^ 5 := by
      have hsp : G.sidePower + 1 ≤ 5 := by linarith only [G.sidePower_upper]
      calc Real.rpow L (G.sidePower + 1) ≤ Real.rpow L 5 :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hsp
        _ = L ^ 5 := Real.rpow_natCast _ 5
        _ ≤ (1 + L) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
    have hden_le : G.constant * Real.rpow L (G.sidePower + 1) ≤ Bx * (1 + L) ^ 5 :=
      (mul_le_mul_of_nonneg_right hCb (Real.rpow_nonneg (by linarith) _)).trans
        (mul_le_mul_of_nonneg_left hrpow (by linarith))
    have hden_pos : 0 < G.constant * Real.rpow L (G.sidePower + 1) :=
      mul_pos G.constant_positive (Real.rpow_pos_of_pos (by linarith) _)
    exact (div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden_le).trans hmu
  have hone : 1 ≤ ((G.determination sign i).scale i z).re := by
    refine le_trans ?_ hZi_lb
    rw [le_div_iff₀ (by positivity)]
    have h3 : Real.exp (1 / 10) * (Bx ^ 2 * (1 + L) ^ 10) ≤ Real.exp L := by
      rw [le_div_iff₀ (by positivity)] at hL; linarith
    have hx1 : 1 ≤ Real.exp (1 / 10) := Real.one_le_exp (by norm_num)
    have h5 : (1 : ℝ) ≤ (1 + L) ^ 5 := one_le_pow₀ (by linarith)
    have hBx : (1 : ℝ) ≤ Bx := hBx1
    have hy1 : (1 : ℝ) ≤ Bx * (1 + L) ^ 5 := by nlinarith
    have hy2 : (1 : ℝ) ≤ (Bx * (1 + L) ^ 5) ^ 2 := by nlinarith [hy1]
    have heq : Bx ^ 2 * (1 + L) ^ 10 = (Bx * (1 + L) ^ 5) ^ 2 := by ring
    have h4 : (Bx * (1 + L) ^ 5) ^ 2 ≤ Real.exp L := by
      rw [show (Bx * (1 + L) ^ 5) ^ 2 = Bx ^ 2 * (1 + L) ^ 10 from heq.symm]
      calc Bx ^ 2 * (1 + L) ^ 10 = 1 * (Bx ^ 2 * (1 + L) ^ 10) := by ring
        _ ≤ Real.exp (1 / 10) * (Bx ^ 2 * (1 + L) ^ 10) :=
            mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ ≤ Real.exp L := h3
    nlinarith [h4, hy1, hy2]
  refine ⟨hone, ?_⟩
  have hEq : Real.exp L / (Bx ^ 2 * (1 + L) ^ 10) =
      Real.exp L / (Bx * (1 + L) ^ 5) / (Bx * (1 + L) ^ 5) := by
    rw [div_div]; ring_nf
  have h2 : Real.exp (1 / 10) ≤ Real.exp L / (Bx * (1 + L) ^ 5) /
      (Bx * (1 + L) ^ 5) := hEq ▸ hL
  have hsq : Real.exp (L + 1 / 10) ≤
      (Real.exp L / (Bx * (1 + L) ^ 5)) ^ 2 := by
    have hE : Real.exp (L + 1 / 10) = Real.exp L * Real.exp (1 / 10) := Real.exp_add _ _
    rw [hE, sq]
    calc Real.exp L * Real.exp (1 / 10)
        ≤ Real.exp L * (Real.exp L / (Bx * (1 + L) ^ 5) / (Bx * (1 + L) ^ 5)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp L / (Bx * (1 + L) ^ 5) * (Real.exp L / (Bx * (1 + L) ^ 5)) := by ring
  have hsq2 : (Real.exp L / (Bx * (1 + L) ^ 5)) ^ 2 ≤
      ((G.determination sign i).scale i z).re ^ 2 := by
    have h1 : 0 ≤ Real.exp L / (Bx * (1 + L) ^ 5) := by positivity
    exact pow_le_pow_left₀ h1 hZi_lb 2
  exact hZi_ub.trans (hsq.trans hsq2)

/- Proof sketch. Write `i := stableLeadNode A`, `x₀ := (T.test r).input z`. Chart backgrounds on the room
(`chartBackground_of_evaluation` for `seed r`, Pending/EvaluationChartBackground.lean) give
`flagScales (stableChartExtension A) x₀ l = (determination sign i).scale l z` for every `l`
(`flagScales_input_eq_scale`). (1) `‖Z_i‖ ≤ exp (L_i + error)` (`angular_real`) and `Re Z_i ≥ exp L_i / (C L_i^{s+1})`
(`inward_buffer`, fringe below the side, `C ≤ commonBound`, `s ≤ 4`), so `‖Z_i‖ ≤ (Re Z_i)^2` beyond a reference-log
threshold. (2) For `l > i`: `‖Z_l‖ / ‖Z_i‖ ≤ exp (-(L_i - L_l) + 2 error) ≤ 1` beyond gap thresholds (gap comparisons are
in the plan comparisons, `hT`). (3) Late arguments of the presentation at band `i + 1`: shift monomials of first index
`f ≥ i + 1` times bounded factors; their moduli are `exp (-ν_f Re Z_f - ∑_{l > f} ν_l Re Z_l) |factor|` and by
`chart_ratio_dominance` on the fringe (side weight `≥ stablePresentationSideWeight A`, `stableRequestPlan_sideWeight`) with
`Re Z_f ≥ 1` they are `≤ K₁ exp (-(ν_f/2) Re Z_f) ≤ 1` beyond a threshold (as `presentation_argument_small`). (4) The child
`(i + 1, 0)` is a truncation term of every transition at `(i, 0)` (cutoff `> 0`; `0` is a child: monoid identity) whose
use on the fringe is requested (`child_use`), so the fringe lies in the seed's domain of that label, whose raw domain is
`stablePrefixDomain … (i+1)` (`stableRaw`, `stablePrefixRaw`; `locally_represented` at `z`). -/
/-- On the fringe of the leading band of every test of a controlled family of a stable plan with a present transition
there, beyond one threshold of the family: the leading scale is at most the square of its real part, the later scales
are at most the leading one plus one, the late small arguments of the presentation at the next band are at most one,
and the test input lies in the prefix domain of the next band. -/
theorem stable_leadFringe_scales (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (seed : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = stableLeadNode A) :
    ∃ H₀ : RateThreshold m, (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ r z, z ∈ ((T.test r).geometry.room t.sign t.band).fringe → H₀.Ready (T.test r).path z.re →
        (∀ l, flagScales (stableChartExtension A) ((T.test r).input z) l =
          ((T.test r).geometry.determination t.sign t.band).scale l z) ∧
        ‖flagScales (stableChartExtension A) ((T.test r).input z) (stableLeadNode A)‖ ≤
          ((((T.test r).geometry.determination t.sign t.band).scale t.band z).re) ^ 2 ∧
        (∀ l, stableLeadNode A ≤ l → ‖flagScales (stableChartExtension A) ((T.test r).input z) l‖ ≤
          ‖flagScales (stableChartExtension A) ((T.test r).input z) (stableLeadNode A)‖ + 1) ∧
        (∀ u, ¬ (stablePresentation X C word (stableChartData A) 0 0).Early ((stableLeadNode A).val + 1) u →
          ‖((stablePresentation X C word (stableChartData A) 0 0).pointAt ((stableLeadNode A).val + 1)
            ((T.test r).input z)).1 u‖ ≤ 1) ∧
        (T.test r).input z ∈ stablePrefixDomain X C word (stableChartData A) ((stableLeadNode A).val + 1) := by
  classical
  have hball2 : Metric.ball (complexify b) (2 * stableChartRadius A) ⊆
      (stableBaseChartData A).ordinaryDomain :=
    (Metric.ball_subset_ball (by linarith [stableChartRadius_pos A])).trans
      (ball_stableChartRadius A)
  obtain ⟨K₀, hK₀⟩ := StableChartData.exists_restrict_clock_bound (stableBaseChartData A)
    (stableChartRadius_pos A) hball2
  obtain ⟨Ue, hUe⟩ : ∃ U, ∀ u ≥ U, T.geometry_error.value u ≤ 1 / 10 := by
    obtain ⟨U, hU⟩ := Filter.mem_atTop_sets.mp
      (T.geometry_error.tends_zero (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/10)))
    exact ⟨U, fun u hu => hU u hu⟩
  have hBx1 : 1 ≤ max 1 T.commonBound := le_max_left 1 _
  have hK₀nonneg : (0:ℝ) ≤ K₀ :=
    (norm_nonneg _).trans (hK₀ _ (germ_mem_stableChartData_ordinaryDomain (stableChartData A)))
  set Sfix : ℝ := ∑ l, |stableRatioCoeff A l| + K₀ with hSfixDef
  have hSfix0 : 0 ≤ Sfix := by
    rw [hSfixDef]
    have h1 : (0:ℝ) ≤ ∑ l, |stableRatioCoeff A l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hC₁ : (0:ℝ) ≤ 4 * (1 + Sfix) / stableLeadCoeff A :=
    div_nonneg (by linarith) (stableLeadCoeff_pos A).le
  obtain ⟨Texp0, hTexp01, hTexp02⟩ := exists_exp_div_pow_ge 10 ((max 1 T.commonBound) ^ 2)
    (max (Real.exp (1/10)) (4 * (1 + Sfix) / stableLeadCoeff A + 1)) (by positivity)
  obtain ⟨Texp, hTexpT1, hTexpT2⟩ := exists_exp_div_pow_ge 5 (max 1 T.commonBound)
    (max (Real.exp (1/10)) (4 * (1 + Sfix) / stableLeadCoeff A + 1)) (by positivity)
  let Texp' : ℝ := max Texp0 Texp
  have hTexp'1 : 1 ≤ Texp' := le_trans hTexp01 (le_max_left _ _)
  have hTexp2 : ∀ L : ℝ, Texp' ≤ L → Real.exp (1/10) ≤ Real.exp L /
      ((max 1 T.commonBound) ^ 2 * (1 + L) ^ 10) := fun L hL =>
    le_trans (le_max_left _ _) (hTexp02 L ((le_max_left _ _).trans hL))
  have hTexpLead : ∀ L : ℝ, Texp' ≤ L → 4 * (1 + Sfix) / stableLeadCoeff A ≤ Real.exp L /
      (max 1 T.commonBound * (1 + L) ^ 5) := by
    intro L hL
    have hin : 4 * (1 + Sfix) / stableLeadCoeff A ≤
        max (Real.exp (1/10)) (4 * (1 + Sfix) / stableLeadCoeff A + 1) := by
      have h1 : 4 * (1 + Sfix) / stableLeadCoeff A ≤ 4 * (1 + Sfix) / stableLeadCoeff A + 1 := by
        linarith
      exact h1.trans (le_max_right _ _)
    exact hin.trans (hTexpT2 L ((le_max_right Texp0 Texp).trans hL))
  have hTexp : ℝ := Texp'
  let last : Fin m := ⟨m - 1, by omega⟩
  set gL : ℝ := Real.log (8 * (1 + Sfix)) + 1 with hgLDef
  have hgL1 : 1 ≤ gL := by
    rw [hgLDef]
    have : (1:ℝ) ≤ 8 * (1 + Sfix) := by linarith
    have h := Real.log_nonneg this
    linarith
  let Hc : List (RateExpression m × ℝ) :=
    [(.logarithm (stableLeadNode A), Texp'), (.logarithm last, Real.exp Ue)] ++
      allGapComparisons m gL
  refine ⟨⟨Hc⟩, ?_, ?_⟩
  · intro e he
    simp only [Hc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (rfl | rfl) | he
    · obtain ⟨t', ht', hte⟩ := T.logarithm_comparisons (stableLeadNode A)
      exact ⟨t', ht', hte.symm⟩
    · obtain ⟨t', ht', hte⟩ := T.logarithm_comparisons last
      exact ⟨t', ht', hte.symm⟩
    · obtain ⟨a, b', hab, rfl⟩ := mem_allGapComparisons'.mp he
      obtain ⟨t', ht', hte⟩ := T.gap_comparisons a b' hab
      exact ⟨t', ht', hte.symm⟩
  · intro r z hz hR
    set G : AngularGeometry (T.test r).path := (T.test r).geometry with hG
    set x₀ : ComplexSpace (n + k) := (T.test r).input z with hx₀
    have hi : (stableLeadNode A).val < m := (stableLeadNode A).isLt
    have hzD0 : z ∈ ((T.test r).geometry.room t.sign t.band).domain := hz.1
    have hz' : z ∈ (G.room t.sign (stableLeadNode A)).fringe := by
      rw [show stableLeadNode A = t.band from hj.symm]
      exact hz
    have hzD := hz'.1
    have hstart : (T.test r).path.start < z.re := by
      have h1 : (G.room t.sign (stableLeadNode A)).start < z.re := hzD.1
      rw [G.common_start] at h1
      exact lt_of_le_of_lt G.path_start h1
    have herr : G.error.value z.re ≤ 1 / 10 := by
      have hmem : ((.logarithm last, Real.exp Ue) : RateExpression m × ℝ) ∈ Hc :=
        List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h1 := hR (.logarithm last, Real.exp Ue) hmem
      change Real.exp Ue ≤ (T.test r).path.referenceLog last z.re at h1
      have hlast : (T.test r).path.smallestNode = last := by
        apply Fin.ext
        have hh := (T.test r).path.smallest_last
        simp only [last]; omega
      rw [← hlast, (T.test r).path.smallest_log z.re hstart, Real.exp_le_exp] at h1
      exact (T.geometry_error_bound r z.re ((T.test r).cut_le_re_of_mem_room hzD0)).trans (hUe z.re h1)
    have hLexp : Real.exp (1/10) ≤ Real.exp ((T.test r).path.referenceLog
        (stableLeadNode A) z.re) / ((max 1 T.commonBound) ^ 2 *
          (1 + (T.test r).path.referenceLog (stableLeadNode A) z.re) ^ 10) := by
      have hmem : ((.logarithm (stableLeadNode A), Texp') : RateExpression m × ℝ) ∈ Hc :=
        List.mem_append_left _ List.mem_cons_self
      have h1 := hR (.logarithm (stableLeadNode A), Texp') hmem
      change Texp' ≤ (T.test r).path.referenceLog (stableLeadNode A) z.re at h1
      exact hTexp2 _ h1
    have hLexpT : Texp' ≤ (T.test r).path.referenceLog (stableLeadNode A) z.re := by
      have hmem : ((.logarithm (stableLeadNode A), Texp') : RateExpression m × ℝ) ∈ Hc :=
        List.mem_append_left _ List.mem_cons_self
      have h1 := hR (.logarithm (stableLeadNode A), Texp') hmem
      change Texp' ≤ (T.test r).path.referenceLog (stableLeadNode A) z.re at h1
      exact h1
    have hgap : ∀ l : Fin m, stableLeadNode A < l → gL ≤
        (T.test r).path.referenceLog (stableLeadNode A) z.re -
          (T.test r).path.referenceLog l z.re := by
      intro l hlt
      have hmem : (gapExpression (stableLeadNode A) l, gL) ∈ Hc :=
        List.mem_append_right _ (mem_allGapComparisons'.mpr ⟨stableLeadNode A, l, hlt, rfl⟩)
      have h1 := hR (gapExpression (stableLeadNode A) l, gL) hmem
      change gL ≤ (T.test r).path.referenceLog (stableLeadNode A) z.re +
        -1 * (T.test r).path.referenceLog l z.re at h1
      linarith
    have hbg0 : ∀ l, ((T.test r).geometry.determination t.sign t.band).background z l =
        (stableChartExtension A).background ((T.test r).ordinary.value z) l :=
      chartBackground_of_evaluation' (stableJet X C hC A word) (stableMap_nodes_pos A)
        (seed r) t.sign t.band z hzD0
    have hbg : ∀ l, (G.determination t.sign (stableLeadNode A)).background z l =
        (stableChartExtension A).background ((T.test r).ordinary.value z) l := by
      intro l
      rw [show stableLeadNode A = t.band from hj.symm]
      exact hbg0 l
    have hscale0 : ∀ l, flagScales (stableChartExtension A) x₀ l =
        ((T.test r).geometry.determination t.sign t.band).scale l z :=
      fun l => flagScales_input_eq_scale (stableChartExtension A) (T.test r)
        hzD0 hbg0 l
    have hscale : ∀ l, flagScales (stableChartExtension A) x₀ l =
        (G.determination t.sign (stableLeadNode A)).scale l z := by
      intro l
      rw [show stableLeadNode A = t.band from hj.symm]
      exact hscale0 l
    -- the leading scale and its square
    have hsq := lead_scale_one_and_sq (b := b) G (sign := t.sign) (i := stableLeadNode A)
      (Bx := max 1 T.commonBound) hBx1 hz' herr
      ((T.geometry_bound r).trans (le_max_right 1 T.commonBound)) hLexp
    have hZi_lb5 : Real.exp ((T.test r).path.referenceLog (stableLeadNode A) z.re) /
        (max 1 T.commonBound * (1 + (T.test r).path.referenceLog (stableLeadNode A) z.re) ^ 5) ≤
        ((G.determination t.sign (stableLeadNode A)).scale (stableLeadNode A) z).re := by
      have hinward := G.inward_buffer t.sign (stableLeadNode A) z hz'.1 hz'.2.2
      have hsum_nn : 0 ≤ ∑ l ∈ Finset.univ.filter (stableLeadNode A < ·),
          ((G.determination t.sign (stableLeadNode A)).scale l z).re := by
        refine Finset.sum_nonneg fun l hl => ?_
        have hil : stableLeadNode A ≤ l := (Finset.mem_filter.mp hl).2.le
        refine (lt_of_lt_of_le ?_ (G.retained_buffer t.sign (stableLeadNode A) l z hil hz'.1)).le
        have hLl := G.reference_positive t.sign (stableLeadNode A) l z.re hz'.1.1
        exact div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
      have hmu : (T.test r).path.scale (stableLeadNode A) z.re / (G.constant *
          Real.rpow ((T.test r).path.referenceLog (stableLeadNode A) z.re)
            (G.sidePower + 1)) ≤
          ((G.determination t.sign (stableLeadNode A)).scale (stableLeadNode A) z).re := by
        have hwSum : 0 ≤ G.sideWeight * (∑ l ∈ Finset.univ.filter (stableLeadNode A < ·),
            ((G.determination t.sign (stableLeadNode A)).scale l z).re) :=
          mul_nonneg G.sideWeight_positive.le hsum_nn
        linarith only [hinward, hwSum]
      rw [show (T.test r).path.scale (stableLeadNode A) z.re =
        Real.exp ((T.test r).path.referenceLog (stableLeadNode A) z.re) from rfl] at hmu
      have hrpow : Real.rpow ((T.test r).path.referenceLog (stableLeadNode A) z.re)
          (G.sidePower + 1) ≤ (1 + (T.test r).path.referenceLog (stableLeadNode A) z.re) ^ 5 := by
        have hsp : G.sidePower + 1 ≤ 5 := by linarith only [G.sidePower_upper]
        calc Real.rpow ((T.test r).path.referenceLog (stableLeadNode A) z.re) (G.sidePower + 1)
            ≤ Real.rpow ((T.test r).path.referenceLog (stableLeadNode A) z.re) 5 :=
              Real.rpow_le_rpow_of_exponent_le (by
                have := G.reference_positive t.sign (stableLeadNode A) (stableLeadNode A) z.re hz'.1.1
                linarith) hsp
          _ = ((T.test r).path.referenceLog (stableLeadNode A) z.re) ^ 5 := Real.rpow_natCast _ 5
          _ ≤ (1 + (T.test r).path.referenceLog (stableLeadNode A) z.re) ^ 5 :=
              pow_le_pow_left₀ (by
                have := G.reference_positive t.sign (stableLeadNode A) (stableLeadNode A) z.re hz'.1.1
                linarith) (by
                have := G.reference_positive t.sign (stableLeadNode A) (stableLeadNode A) z.re hz'.1.1
                linarith) 5
      have hden_le : G.constant * Real.rpow ((T.test r).path.referenceLog (stableLeadNode A) z.re)
          (G.sidePower + 1) ≤ max 1 T.commonBound *
            (1 + (T.test r).path.referenceLog (stableLeadNode A) z.re) ^ 5 :=
        (mul_le_mul_of_nonneg_right ((T.geometry_bound r).trans (le_max_right 1 T.commonBound))
          (Real.rpow_nonneg (by
            have := G.reference_positive t.sign (stableLeadNode A) (stableLeadNode A) z.re hz'.1.1
            linarith) _)).trans
          (mul_le_mul_of_nonneg_left hrpow (by linarith))
      have hden_pos : 0 < G.constant * Real.rpow ((T.test r).path.referenceLog
          (stableLeadNode A) z.re) (G.sidePower + 1) :=
        mul_pos G.constant_positive (Real.rpow_pos_of_pos (by
          have := G.reference_positive t.sign (stableLeadNode A) (stableLeadNode A) z.re hz'.1.1
          linarith) _)
      exact (div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden_le).trans hmu
    have hReZ : 4 * (1 + Sfix) / stableLeadCoeff A ≤
        ((G.determination t.sign (stableLeadNode A)).scale (stableLeadNode A) z).re :=
      (hTexpLead _ hLexpT).trans hZi_lb5
    -- slot-2 and ratio-slot arguments at the next band
    have hZiNe : flagScales (stableChartExtension A) x₀ (stableLeadNode A) ≠ 0 := by
      intro h0
      have h1 := hscale (stableLeadNode A)
      rw [h1] at h0
      exact Complex.exp_ne_zero _ h0
    -- the ratio bound `‖Z_l‖/‖Z_i‖ ≤ exp (-gL + 2ε) ≤ 1/(8 (1 + Sfix))`
    have hratio : ∀ l : Fin m, StableRatioUsed A l →
        ‖flagScales (stableChartExtension A) x₀ l‖ ≤
          (1 / (4 * (1 + Sfix))) / 2 * ‖flagScales (stableChartExtension A) x₀
            (stableLeadNode A)‖ := by
      intro l hused
      have hil : stableLeadNode A < l := by
        rcases lt_trichotomy (stableLeadNode A) l with h | h | h
        · exact h
        · exact absurd h.symm hused.1
        · exact absurd ((stablePrimary A).positive_leading.choose_spec.2 l h) hused.2
      have hZl : ‖flagScales (stableChartExtension A) x₀ l‖ ≤
          Real.exp ((T.test r).path.referenceLog l z.re + 1 / 10) := by
        rw [hscale l]
        simp only [BandDetermination.scale, Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have h1 := (abs_le.mp (G.angular_real t.sign (stableLeadNode A) l z hil.le hz'.1)).2
        linarith
      have hZi2 : Real.exp ((T.test r).path.referenceLog (stableLeadNode A) z.re - 1 / 10) ≤
          ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ := by
        rw [hscale (stableLeadNode A)]
        simp only [BandDetermination.scale, Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have h1 := (abs_le.mp (G.angular_real t.sign (stableLeadNode A) (stableLeadNode A) z
          le_rfl hz'.1)).1
        linarith
      have hg := hgap l hil
      have hgl : gL = Real.log (8 * (1 + Sfix)) + 1 := hgLDef.symm
      have hg2 := hg
      rw [hgl] at hg2
      -- `‖Z_l‖/‖Z_i‖ ≤ exp(-(L_i - L_l) + 1/5) ≤ 1/(8(1+Sfix)) ≤ δ/2`
      have h8pos : (0:ℝ) < 8 * (1 + Sfix) := by linarith [hSfix0]
      have hgL' : Real.log (8 * (1 + Sfix)) + 1 ≤
          (T.test r).path.referenceLog (stableLeadNode A) z.re -
            (T.test r).path.referenceLog l z.re := by
        have h := hg
        rw [hgLDef] at h
        exact h
      have hgapExp : Real.exp (-((T.test r).path.referenceLog (stableLeadNode A) z.re -
          (T.test r).path.referenceLog l z.re) + 1 / 5) ≤ (8 * (1 + Sfix))⁻¹ := by
        have hle : Real.exp (-((T.test r).path.referenceLog (stableLeadNode A) z.re -
            (T.test r).path.referenceLog l z.re) + 1 / 5) ≤
            Real.exp (-Real.log (8 * (1 + Sfix))) := by
          apply Real.exp_le_exp.mpr
          linarith
        have h2 : Real.exp (-Real.log (8 * (1 + Sfix))) = (8 * (1 + Sfix))⁻¹ := by
          rw [Real.exp_neg, Real.exp_log h8pos]
        rw [h2] at hle
        exact hle
      have hδhalf : (1 / (4 * (1 + Sfix))) / 2 = (8 * (1 + Sfix))⁻¹ := by
        rw [div_div, ← one_div]
        congr 1
        ring
      have hr : Real.exp ((T.test r).path.referenceLog l z.re + 1 / 10) ≤
          Real.exp ((T.test r).path.referenceLog (stableLeadNode A) z.re - 1 / 10) *
            (1 / (4 * (1 + Sfix)) / 2) := by
        have hfac : Real.exp ((T.test r).path.referenceLog l z.re + 1 / 10) ≤
            Real.exp ((T.test r).path.referenceLog (stableLeadNode A) z.re - 1 / 10) *
              Real.exp (-((T.test r).path.referenceLog (stableLeadNode A) z.re -
                (T.test r).path.referenceLog l z.re) + 1 / 5) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith [hgL']
        rw [hδhalf]
        exact hfac.trans (mul_le_mul_of_nonneg_left hgapExp (Real.exp_pos _).le)
      calc ‖flagScales (stableChartExtension A) x₀ l‖
          ≤ Real.exp ((T.test r).path.referenceLog l z.re + 1 / 10) := hZl
        _ ≤ Real.exp ((T.test r).path.referenceLog (stableLeadNode A) z.re - 1 / 10) *
              (1 / (4 * (1 + Sfix)) / 2) := hr
        _ ≤ ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ *
              (1 / (4 * (1 + Sfix)) / 2) := by
              apply mul_le_mul_of_nonneg_right hZi2 (by positivity)
        _ = (1 / (4 * (1 + Sfix))) / 2 * ‖flagScales (stableChartExtension A) x₀
              (stableLeadNode A)‖ := by ring
    have hδpos : (0:ℝ) < 1 / (4 * (1 + Sfix)) := by
      have h1 : (0:ℝ) < 1 + Sfix := by linarith
      positivity
    have hδle1 : 1 / (4 * (1 + Sfix)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [hSfix0]
    -- the inverse clock is at most `δ` (since `A₀ ‖Z_i‖ ≥ 1/A₀` is not needed:
    -- we use `A₀ ≥ 1` and `‖Z_i‖ ≥ 1`, but with the sharper `‖Z_i‖ ≥ 1/A₀`)
    have hinv : ‖1 / ((stableLeadCoeff A : ℂ) * flagScales (stableChartExtension A) x₀
        (stableLeadNode A))‖ ≤ 1 / (4 * (1 + Sfix)) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (stableLeadCoeff_pos A)]
      have hZi : 4 * (1 + Sfix) / stableLeadCoeff A ≤
          ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ := by
        rw [hscale (stableLeadNode A)]
        exact le_trans hReZ (Complex.re_le_norm _)
      have hden : 4 * (1 + Sfix) ≤ stableLeadCoeff A *
          ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ := by
        have hA0 := stableLeadCoeff_pos A
        calc 4 * (1 + Sfix) = stableLeadCoeff A * (4 * (1 + Sfix) / stableLeadCoeff A) := by
              field_simp
          _ ≤ stableLeadCoeff A * ‖flagScales (stableChartExtension A) x₀
                (stableLeadNode A)‖ := mul_le_mul_of_nonneg_left hZi hA0.le
      have hdenpos : (0:ℝ) < stableLeadCoeff A *
          ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ :=
        lt_of_lt_of_le (by linarith [hSfix0]) hden
      rw [div_le_iff₀ hdenpos]
      have hpos4 : (0:ℝ) < 4 * (1 + Sfix) := by linarith [hSfix0]
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos4]
      linarith [hden]
    have hlateBound : ∀ s : Fin (m + 3),
        ¬ (stablePresentation X C word (stableChartData A) 0 0).Early ((stableLeadNode A).val + 1) s →
          ‖(stablePresentation X C word (stableChartData A) 0 0).argument s x₀‖ ≤
            1 / (4 * (1 + Sfix)) := by
      intro s hs
      refine late_argument_nextBand_le_delta (n := n) (b := b) hC A word X
        (stableChartData A) x₀ hδpos hδle1 ?_ ?_ ?_ ?_ ?_ s hs
      · exact hratio
      · exact hinv
      · exact hZiNe
      · exact (stablePrimary A).primary_logs _ (ne_of_gt (stableLeadCoeff_pos A))
      · intro l hl
        exact (stablePrimary A).primary_logs l hl.2
    refine ⟨hscale0, ?_, ?_, ?_, ?_⟩
    · have h3 : ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ ≤
          (((G.determination t.sign (stableLeadNode A)).scale (stableLeadNode A) z).re) ^ 2 := by
        simpa only [hscale] using hsq.2
      rw [show stableLeadNode A = t.band from hj.symm] at h3 ⊢
      exact h3
    · intro l hil
      rcases eq_or_lt_of_le hil with heq | hlt
      · subst heq
        exact le_add_of_nonneg_right zero_le_one
      · have hZl_ub : ‖flagScales (stableChartExtension A) x₀ l‖ ≤
            Real.exp ((T.test r).path.referenceLog l z.re + 1 / 10) := by
          rw [hscale l]
          simp only [BandDetermination.scale, Complex.norm_exp]
          apply Real.exp_le_exp.mpr
          have h1 := (abs_le.mp (G.angular_real t.sign (stableLeadNode A) l z hlt.le hz'.1)).2
          linarith
        have hZi_lb : Real.exp ((T.test r).path.referenceLog (stableLeadNode A) z.re - 1 / 10) ≤
            ‖(G.determination t.sign (stableLeadNode A)).scale (stableLeadNode A) z‖ := by
          simp only [BandDetermination.scale, Complex.norm_exp]
          apply Real.exp_le_exp.mpr
          have h1 := (abs_le.mp (G.angular_real t.sign (stableLeadNode A) (stableLeadNode A) z
            le_rfl hz'.1)).1
          linarith
        have hg := hgap l hlt
        have hexp : Real.exp ((T.test r).path.referenceLog l z.re + 1 / 10) ≤
            Real.exp ((T.test r).path.referenceLog (stableLeadNode A) z.re - 1 / 10) := by
          apply Real.exp_le_exp.mpr
          linarith
        rw [hscale (stableLeadNode A)]
        have hnn : (0:ℝ) ≤ ‖(G.determination t.sign (stableLeadNode A)).scale
            (stableLeadNode A) z‖ := norm_nonneg _
        linarith [hZl_ub.trans (hexp.trans hZi_lb), hnn]
    · intro u hu
      rw [pointAt_of_not_early X word (stableChartData A) ((stableLeadNode A).val + 1) u x₀ hu]
      exact (hlateBound u hu).trans hδle1
    · -- membership in the prefix domain
      have hpart : (T.test r).ordinary.value z ∈ stableBoxRoom B (stableChartData A) :=
        (fitPlanRoom_inside _ _ (isOpen_stablePlanRoom X C hC A word _)
          (germ_mem_stablePlanRoom X C hC A word _)
          ((T.test r).room_ordinary_range hzD0).2).1
      refine mem_prefixDomain hC A word X ((stableLeadNode A).val + 1) ?_
        (K₀ := K₀) ?_ ?_
      · rw [show complexOrdinaryPart x₀ = (T.test r).ordinary.value z from
          complexOrdinaryPart_input (T.test r) z]
        exact hpart
      · rw [show complexOrdinaryPart x₀ = (T.test r).ordinary.value z from
          complexOrdinaryPart_input (T.test r) z]
        exact hK₀ _ hpart.1
      · intro s hs
        have h1 := hlateBound s hs
        rw [hSfixDef] at h1
        convert h1 using 2
        ring

end Hilbert16.OneRateLayers
