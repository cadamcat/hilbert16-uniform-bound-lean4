import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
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
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastChargeCutoffTail
import Hilbert16.MixedLayers.Weighted.Pending.FastFalseAnalyticWide
import Hilbert16.MixedLayers.Weighted.Pending.FastImbalanceOmega
import Hilbert16.MixedLayers.Weighted.Pending.FastJointWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotShiftZero
import Hilbert16.MixedLayers.Weighted.Pending.FastValueJointAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.Retest.PrefixSupport
/-!
# Extractions after the damping argument is dispersed

Once the band is past the first index of the damping argument `D` (the leading node of the other clock), the extraction
of a label reads only `D`-Taylor coefficients of bounded order. Before the bin transition those coefficients use only
charges below a bound depending on the label, so for large bins neighbouring cutoffs give the same extraction.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fastNB_smallTaylorCoeff_const_zero {p n' : ℕ}
    (y : (Fin p → ℂ) × ComplexSpace n') (β : Fin p → ℕ) :
    smallTaylorCoeff (fun _ : (Fin p → ℂ) × ComplexSpace n' => (0 : ℂ)) y β = 0 := by
  simp [smallTaylorCoeff]

private theorem fastNB_mixedOutputJet_zero (C : MixedCertificate K S) (word : List (Fin a)) :
    mixedOutputJet C (fun _ => (0 : ℂ)) word = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons j rest ih =>
      simp [mixedOutputJet, ih]

/-- The presentation value vanishes at a non-natural charge (both stages, every bin). -/
private theorem fastNB_fastValue_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (aword : List (Fin a)) (ν : ℝ)
    (hν : ¬ ∃ r : ℕ, (r : ℝ) = ν) (stage : Bool) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν stage p y = 0 := by
  unfold fastValue
  have hshift : fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν stage p y = fun _ => 0 := by
    funext v
    simp [fastValueShift, fastBaseValueAt, hν]
  rw [hshift]
  exact congrFun (fastNB_mixedOutputJet_zero C aword) 0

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

/-- Matched multi-indices have a uniform bound in each coordinate: the early exponents are triangular with
positive leading entries, so solving the prefix equations index by index bounds every early coordinate. -/
private theorem fastNB_matched_le {E : FlagChartExtension D} (P : FlagPresentation E) {j : ℕ}
    (hj : j ≤ m) (α : Space j) (t0 : Fin P.count) :
    ∃ s : ℕ, ∀ β : Fin P.count → ℕ, P.Matches j hj α β → β t0 ≤ s := by
  have hF2 : ∀ (t : Fin P.count) (l : ℕ) (hl : l < m), flagFirstIndex (P.exponent t) = l →
      0 < P.exponent t ⟨l, hl⟩ := by
    intro t l hl h
    subst h
    exact flagFirstIndex_pos (P.exponent_positive t)
  have hF3 : ∀ (t : Fin P.count) (l : ℕ) (hl : l < m), l < flagFirstIndex (P.exponent t) →
      P.exponent t ⟨l, hl⟩ = 0 := fun t l hl h => flagFirstIndex_zero_of_lt hl h
  have claim : ∀ l : ℕ, l ≤ j → ∃ B : ℝ, 0 ≤ B ∧ ∀ β : Fin P.count → ℕ, P.Matches j hj α β →
      ∀ t : Fin P.count, flagFirstIndex (P.exponent t) < l → (β t : ℝ) ≤ B := by
    intro l
    induction l with
    | zero =>
      intro _
      exact ⟨0, le_refl _, fun β _ t ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ l ih =>
      intro hl
      obtain ⟨B, hB0, hB⟩ := ih (by omega)
      have hlm : l < m := by omega
      have hlj : l < j := by omega
      let C₁ : ℝ := ∑ t : Fin P.count, |P.exponent t ⟨l, hlm⟩|
      let αl : ℝ := α ⟨l, hlj⟩
      let M : ℝ := αl + B * C₁
      let c : Fin P.count → ℝ := fun t =>
        if flagFirstIndex (P.exponent t) = l then P.exponent t ⟨l, hlm⟩ else 1
      have hc : ∀ t, 0 < c t := by
        intro t
        by_cases h : flagFirstIndex (P.exponent t) = l
        · simp only [c, if_pos h]
          exact hF2 t l hlm h
        · simp only [c, if_neg h]
          exact one_pos
      refine ⟨B + ∑ t : Fin P.count, |M| / c t,
        add_nonneg hB0 (Finset.sum_nonneg fun t _ => div_nonneg (abs_nonneg _) (hc t).le),
        fun β hβ t ht => ?_⟩
      have hEqn : ∑ t : Fin P.count, (β t : ℝ) * P.exponent t ⟨l, hlm⟩ = αl := hβ.2 ⟨l, hlj⟩
      have hnn : ∀ t : Fin P.count,
          0 ≤ (β t : ℝ) * P.exponent t ⟨l, hlm⟩ + B * |P.exponent t ⟨l, hlm⟩| := by
        intro t
        rcases lt_trichotomy (flagFirstIndex (P.exponent t)) l with hlt | hEq | hgt
        · have hbt := hB β hβ t hlt
          have hb0 : (0 : ℝ) ≤ (β t : ℝ) := Nat.cast_nonneg _
          have hneg : -|P.exponent t ⟨l, hlm⟩| ≤ P.exponent t ⟨l, hlm⟩ := neg_abs_le _
          nlinarith [mul_le_mul_of_nonneg_left hneg hb0, mul_le_mul_of_nonneg_right hbt (abs_nonneg (P.exponent t ⟨l, hlm⟩))]
        · have hpos := hF2 t l hlm hEq
          have hb0 : (0 : ℝ) ≤ (β t : ℝ) := Nat.cast_nonneg _
          have h1 := mul_nonneg hb0 hpos.le
          have h2 := mul_nonneg hB0 (abs_nonneg (P.exponent t ⟨l, hlm⟩))
          linarith
        · rw [hF3 t l hlm hgt]
          simp [hB0]
      have hsum : ∑ t : Fin P.count,
          ((β t : ℝ) * P.exponent t ⟨l, hlm⟩ + B * |P.exponent t ⟨l, hlm⟩|) = M := by
        rw [Finset.sum_add_distrib, hEqn, ← Finset.mul_sum]
      by_cases hl' : flagFirstIndex (P.exponent t) = l
      · have hct : c t = P.exponent t ⟨l, hlm⟩ := by simp only [c, if_pos hl']
        have hle : (β t : ℝ) * P.exponent t ⟨l, hlm⟩ + B * |P.exponent t ⟨l, hlm⟩| ≤ M := by
          rw [← hsum]
          exact Finset.single_le_sum (f := fun t' => (β t' : ℝ) * P.exponent t' ⟨l, hlm⟩ +
            B * |P.exponent t' ⟨l, hlm⟩|) (fun t' _ => hnn t') (Finset.mem_univ t)
        have hbt : (β t : ℝ) ≤ |M| / c t := by
          rw [le_div_iff₀ (hc t)]
          have h1 : (β t : ℝ) * c t ≤ M := by
            rw [hct]
            have h2 : 0 ≤ B * |P.exponent t ⟨l, hlm⟩| := mul_nonneg hB0 (abs_nonneg _)
            linarith
          exact h1.trans (le_abs_self M)
        have hsumle : |M| / c t ≤ ∑ t' : Fin P.count, |M| / c t' :=
          Finset.single_le_sum (f := fun t' => |M| / c t')
            (fun t' _ => div_nonneg (abs_nonneg _) (hc t').le) (Finset.mem_univ t)
        linarith
      · have hlt : flagFirstIndex (P.exponent t) < l := by omega
        have h1 := hB β hβ t hlt
        have h2 : 0 ≤ ∑ t' : Fin P.count, |M| / c t' :=
          Finset.sum_nonneg fun t' _ => div_nonneg (abs_nonneg _) (hc t').le
        linarith
  by_cases hE : flagFirstIndex (P.exponent t0) < j
  · obtain ⟨B, _, hB⟩ := claim j le_rfl
    refine ⟨⌈B⌉₊, fun β hβ => ?_⟩
    have h1 := hB β hβ t0 hE
    have h2 : (β t0 : ℝ) ≤ (⌈B⌉₊ : ℝ) := h1.trans (Nat.le_ceil B)
    exact_mod_cast h2
  · refine ⟨0, fun β hβ => ?_⟩
    have h1 := hβ.1 t0 hE
    simp [h1]

private theorem fastNB_flagFirstIndex_le {m' : ℕ} (ν : Space m') (l : ℕ) (hl : l < m')
    (hne : ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν ≤ l := by
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m', ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  unfold flagFirstIndex
  rw [dif_pos hex]
  exact Nat.find_min' hex ⟨hl, hne⟩

/-- The charge cutoff grows without bound in the bin, so its fraction of the omega step eventually exceeds any
fixed number. -/
private theorem fastNB_cutoff_ge (ε ω : ℝ) (hε : 0 < ε) (hω : 0 < ω) (s : ℕ) :
    ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p → s + 2 ≤ ⌊(fastCutoff ε p : ℝ) / ω⌋₊ := by
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (((s : ℝ) + 2) * ω / ε) (by norm_num : (1 : ℝ) < 2)
  refine ⟨(N₀ : ℤ), fun p hp => ?_⟩
  have hpow : (2 : ℝ) ^ (N₀ : ℤ) ≤ (2 : ℝ) ^ p := zpow_le_zpow_right₀ (by norm_num) hp
  rw [zpow_natCast] at hpow
  apply Nat.le_floor
  rw [le_div_iff₀ hω]
  have hkey : ((s : ℝ) + 2) * ω < ε * (2 : ℝ) ^ p := by
    have h1 : ((s : ℝ) + 2) * ω / ε < (2 : ℝ) ^ N₀ := hN₀
    rw [div_lt_iff₀ hε] at h1
    have h2 : ε * (2 : ℝ) ^ N₀ ≤ ε * (2 : ℝ) ^ p := mul_le_mul_of_nonneg_left hpow hε.le
    linarith
  have hfl := Nat.lt_floor_add_one (ε * (2 : ℝ) ^ p)
  unfold fastCutoff
  push_cast
  linarith

/-- The damping slot is early at every band after the leading node of its clock. -/
private theorem fastNB_shift_early {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (j : ℕ) (hlead : (g.leadingNode 0).val < j)
    (ν : ℝ) (hν : 0 ≤ ν) :
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j
      (fastSlotEquiv g ⟨.shift, trivial⟩) := by
  have hother : otherMixedClock (1 : Fin 2) = 0 := by decide
  have hsym : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨.shift, trivial⟩) = ⟨.shift, trivial⟩ :=
    Equiv.symm_apply_apply _ _
  unfold FlagPresentation.Early
  simp only [fastBasePres, hsym, fastSlotExponent, hother]
  have hle : flagFirstIndex ((fastOmega S : ℝ) • g.clockRow 0) ≤ (g.leadingNode 0).val := by
    apply fastNB_flagFirstIndex_le _ _ (g.leadingNode 0).isLt
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (ne_of_gt (fastOmega_pos S)) (ne_of_gt (g.leading_pos 0))
  omega

/-- The Taylor coefficients of a difference of analytic functions are the differences of the coefficients. -/
private theorem fastNB_smallTaylor_sub {p n' : ℕ} {f g : (Fin p → ℂ) × ComplexSpace n' → ℂ}
    {y : (Fin p → ℂ) × ComplexSpace n'} (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun z => f z - g z) y β = smallTaylorCoeff f y β - smallTaylorCoeff g y β := by
  unfold smallTaylorCoeff
  have hfc : ContDiffAt ℂ (multiIndexList β).length f y := hf.contDiffAt
  have hgc : ContDiffAt ℂ (multiIndexList β).length g y := hg.contDiffAt
  have h : iteratedFDeriv ℂ (multiIndexList β).length (fun z => f z - g z) y =
      iteratedFDeriv ℂ (multiIndexList β).length f y - iteratedFDeriv ℂ (multiIndexList β).length g y :=
    iteratedFDeriv_sub_apply hfc hgc
  rw [h, ContinuousMultilinearMap.sub_apply, sub_div]

/-- Slice directions of a word (the unit directions of the small arguments along the word). -/
private def fastNB_sliceDirs {p n' : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n' :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n'))

private theorem fastNB_sliceDirs_cons_zero {p n' : ℕ} (i : Fin p) (w : List (Fin p)) :
    fastNB_sliceDirs (n' := n') (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n')) := by
  simp [fastNB_sliceDirs]

private theorem fastNB_sliceDirs_cons_tail {p n' : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (fastNB_sliceDirs (n' := n') (i :: w)) = fastNB_sliceDirs w := by
  funext r
  change fastNB_sliceDirs (n' := n') (i :: w) r.succ = fastNB_sliceDirs (n' := n') w r
  simp [fastNB_sliceDirs]

private theorem fastNB_profileJet_slice {p n' : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n')} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n' → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n') (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (fastNB_sliceDirs word) := by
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
    have hev : complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[nhds X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (fastNB_sliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    change fderiv ℂ (complexProfileJet rest (fun Z => v (Z, c))) X (Pi.single i 1) = _
    rw [hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n' → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (fastNB_sliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (fastNB_sliceDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n') Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n')).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n') := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n') Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n')).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n')) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := fastNB_sliceDirs (n' := n') (i :: rest))
    rw [fastNB_sliceDirs_cons_zero, fastNB_sliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

private theorem fastNB_smallTaylor_eq_slice_jet {p n' : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n')} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n' → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n'} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := fastNB_profileJet_slice hroom hv y.2 (multiIndexList β) (hyeta.symm ▸ hy)
  unfold fastNB_sliceDirs at h
  rw [← h]

/-- A function on a power-series-like bound `a ≤ B t ^ n` for all small `t > 0` is zero when `a ≥ 0`. -/
private theorem fastNB_real_eq_zero_of_small_pow_bounds {a B δ : ℝ} {n : ℕ}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hδ : 0 < δ) (hn : 0 < n)
    (hbound : ∀ t : ℝ, 0 < t → t < δ → a ≤ B * t ^ n) : a = 0 := by
  by_contra hne
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  let t := min (min (δ / 2) 1) (a / (2 * (B + 1)))
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have hte : t < δ := by
    have hle : t ≤ δ / 2 :=
      (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have htA : t ≤ a / (2 * (B + 1)) := min_le_right _ _
  have hpow : t ^ n ≤ t := by
    cases n with
    | zero => omega
    | succ m =>
      rw [pow_succ]
      have hm : t ^ m ≤ 1 := by
        calc
          t ^ m ≤ 1 ^ m := pow_le_pow_left₀ ht.le ht1 m
          _ = 1 := one_pow _
      calc
        t ^ m * t ≤ 1 * t := mul_le_mul_of_nonneg_right hm ht.le
        _ = t := by ring
  have hcoeff : B / (2 * (B + 1)) ≤ (1 / 2 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * (B + 1)) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hmul : B * t ≤ a / 2 := by
    calc
      B * t ≤ B * (a / (2 * (B + 1))) := mul_le_mul_of_nonneg_left htA hB
      _ = (B / (2 * (B + 1))) * a := by field_simp
      _ ≤ (1 / 2 : ℝ) * a := mul_le_mul_of_nonneg_right hcoeff ha'.le
      _ = a / 2 := by ring
  have hsmall := hbound t ht hte
  have : a < a := by
    calc
      a ≤ B * t ^ n := hsmall
      _ ≤ B * t := mul_le_mul_of_nonneg_left hpow hB
      _ ≤ a / 2 := hmul
      _ < a := by linarith
  exact (lt_irrefl a) this

/-- Bound implies vanishing: a function that is at most `K ‖Y_{t0}‖ ^ e` on a closed polydisc about `y0`
(with `y0` in an open room where it is analytic) has vanishing small Taylor coefficient at every multi-index
`β` with `β t0 < e`. Cauchy estimates on polydiscs with radius `τ` in the direction `t0` and `R` elsewhere give
the bound `K Q τ ^ (e − β t0)`. -/
private theorem fastNB_smallTaylor_eq_zero {p n' : ℕ} (v : (Fin p → ℂ) × ComplexSpace n' → ℂ)
    (room : Set ((Fin p → ℂ) × ComplexSpace n')) (hroom : IsOpen room)
    (hv : AnalyticOnNhd ℂ v room) (y0 : (Fin p → ℂ) × ComplexSpace n') (hy0 : y0 ∈ room)
    (t0 : Fin p) (e : ℕ) {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hdisc : ∀ Y : Fin p → ℂ, (∀ i, ‖Y i - y0.1 i‖ ≤ R) → (Y, y0.2) ∈ room)
    (hbd : ∀ Y : Fin p → ℂ, (∀ i, ‖Y i - y0.1 i‖ ≤ R) → ‖v (Y, y0.2)‖ ≤ K * ‖Y t0 - y0.1 t0‖ ^ e)
    (β : Fin p → ℕ) (hβ : β t0 < e) :
    smallTaylorCoeff v y0 β = 0 := by
  classical
  have hQ0 : 0 ≤ ∏ i ∈ Finset.univ.erase t0, (R⁻¹) ^ β i :=
    Finset.prod_nonneg fun i _ => pow_nonneg (inv_nonneg.mpr hR.le) _
  have hslice : ∀ Y : Fin p → ℂ, (∀ i, ‖Y i - y0.1 i‖ ≤ R) →
      AnalyticAt ℂ (fun X => v (X, y0.2)) Y := by
    intro Y hY
    exact AnalyticAt.comp (x := Y) (f := fun X => (X, y0.2)) (hv (Y, y0.2) (hdisc Y hY))
      (analyticAt_id.prod analyticAt_const)
  have hcoeff : ∀ τ : ℝ, 0 < τ → τ ≤ R →
      ‖smallTaylorCoeff v y0 β‖ ≤ (K * ∏ i ∈ Finset.univ.erase t0, (R⁻¹) ^ β i) * τ ^ (e - β t0) := by
    intro τ hτ hτR
    have hτ0 : τ ≠ 0 := hτ.ne'
    let r : Fin p → ℝ := fun i => if i = t0 then τ else R
    have hr : ∀ i, 0 < r i := by
      intro i
      dsimp only [r]
      split_ifs
      · exact hτ
      · exact hR
    have hrR : ∀ i, r i ≤ R := by
      intro i
      dsimp only [r]
      split_ifs
      · exact hτR
      · exact le_refl R
    have hU : ∀ Y : Fin p → ℂ, (∀ i, ‖Y i - y0.1 i‖ ≤ r i) →
        Y ∈ {X : Fin p → ℂ | ∀ i, ‖X i - y0.1 i‖ ≤ R} :=
      fun Y hY i => (hY i).trans (hrR i)
    have hf : AnalyticOnNhd ℂ (fun X => v (X, y0.2)) {X : Fin p → ℂ | ∀ i, ‖X i - y0.1 i‖ ≤ R} :=
      fun Y hY => hslice Y hY
    have hM : ∀ Y : Fin p → ℂ, (∀ i, ‖Y i - y0.1 i‖ ≤ r i) → ‖v (Y, y0.2)‖ ≤ K * τ ^ e := by
      intro Y hY
      have hYR : ∀ i, ‖Y i - y0.1 i‖ ≤ R := fun i => (hY i).trans (hrR i)
      have ht0 : ‖Y t0 - y0.1 t0‖ ≤ τ := by
        have := hY t0
        simpa [r] using this
      calc ‖v (Y, y0.2)‖ ≤ K * ‖Y t0 - y0.1 t0‖ ^ e := hbd Y hYR
        _ ≤ K * τ ^ e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht0 e) hK
    have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le hf hr hU hM β
    have hprod : ∏ i, (r i)⁻¹ ^ β i = (τ⁻¹) ^ β t0 * ∏ i ∈ Finset.univ.erase t0, (R⁻¹) ^ β i := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (r i)⁻¹ ^ β i) (Finset.mem_univ t0)]
      congr 1
      · simp [r]
      · apply Finset.prod_congr rfl
        intro i hi
        have hit : i ≠ t0 := Finset.ne_of_mem_erase hi
        simp [r, hit]
    have h1 : τ ^ e * (τ⁻¹) ^ β t0 = τ ^ (e - β t0) := by
      have hτe : τ ^ e = τ ^ (e - β t0) * τ ^ β t0 := by
        rw [← pow_add]
        congr 1
        omega
      rw [hτe, inv_pow]
      field_simp
    rw [fastNB_smallTaylor_eq_slice_jet hroom hv hy0 β]
    refine le_trans hjet (le_of_eq ?_)
    rw [hprod]
    calc K * τ ^ e * ((τ⁻¹) ^ β t0 * ∏ i ∈ Finset.univ.erase t0, (R⁻¹) ^ β i)
        = (K * ∏ i ∈ Finset.univ.erase t0, (R⁻¹) ^ β i) * (τ ^ e * (τ⁻¹) ^ β t0) := by ring
      _ = (K * ∏ i ∈ Finset.univ.erase t0, (R⁻¹) ^ β i) * τ ^ (e - β t0) := by rw [h1]
  have hzero := fastNB_real_eq_zero_of_small_pow_bounds (norm_nonneg (smallTaylorCoeff v y0 β))
    (mul_nonneg hK hQ0) hR (by omega)
    (fun t ht htR => hcoeff t ht htR.le)
  exact norm_eq_zero.mp hzero

/-- Analyticity of a presentation value in the early coordinates on the room. -/
private theorem fastNB_slice_analytic {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (aword : List (Fin a)) (ν : ℝ) (p : ℤ)
    (Y : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n)
    (hY : (Y, w) ∈ fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p) :
    AnalyticAt ℂ (fun X => fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p (X, w)) Y := by
  have han : AnalyticOnNhd ℂ (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p) :=
    AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
      (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
  have hpair : AnalyticAt ℂ (fun X : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
      ((X, w) : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)) Y :=
    analyticAt_id.prod analyticAt_const
  exact AnalyticAt.comp (x := Y) (f := fun X => (X, w)) (han (Y, w) hY) hpair

/-- Two presentations with the same base agree on the extraction when their Taylor coefficients agree at every
matched multi-index: the extraction reads only the matched coefficients, the shifted base powers and the point. -/
private theorem fastNB_extract_eq {E : FlagChartExtension D} (P : FlagPresentation E)
    (R₁ R₂ : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hR₁ : IsOpen R₁) (hR₂ : IsOpen R₂)
    (V₁ V₂ : (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (hV₁ : AnalyticOnNhd ℂ V₁ R₁) (hV₂ : AnalyticOnNhd ℂ V₂ R₂)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hc : ∀ β : Fin P.count → ℕ, P.Matches j hj α β →
      smallTaylorCoeff V₁ (P.pointAt j x) β = smallTaylorCoeff V₂ (P.pointAt j x) β) :
    (P.withRoomValue R₁ hR₁ V₁ hV₁).extract j hj α x =
      (P.withRoomValue R₂ hR₂ V₂ hV₂).extract j hj α x := by
  unfold FlagPresentation.extract
  refine finsum_congr fun β => ?_
  by_cases hβ : P.Matches j hj α β
  · have h1 : (P.withRoomValue R₁ hR₁ V₁ hV₁).Matches j hj α β := hβ
    have h2 : (P.withRoomValue R₂ hR₂ V₂ hV₂).Matches j hj α β := hβ
    rw [if_pos h1, if_pos h2]
    congr 1
    all_goals first
      | exact hc β hβ
      | rfl
  · have h1 : ¬ (P.withRoomValue R₁ hR₁ V₁ hV₁).Matches j hj α β := hβ
    have h2 : ¬ (P.withRoomValue R₂ hR₂ V₂ hV₂).Matches j hj α β := hβ
    rw [if_neg h1, if_neg h2]

private def fastNB_fixedDirectionJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] : List E → (E → ℂ) → E → ℂ
  | [], f => f
  | v :: rest, f => fun x => fderiv ℂ (fastNB_fixedDirectionJet rest f) x v

private def fastNB_directionWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    List E → ℝ
  | [] => 1
  | v :: rest => (‖v‖ + 1) * fastNB_directionWeight rest

private theorem fastNB_directionWeight_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (directions : List E) : 0 < fastNB_directionWeight directions := by
  induction directions with
  | nil => simp [fastNB_directionWeight]
  | cons v rest ih =>
      rw [fastNB_directionWeight]
      exact mul_pos (by positivity) ih

private theorem fastNB_deriv_affine_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {G : E → ℂ} {y v : E}
    (hG : DifferentiableAt ℂ G y) :
    deriv (fun t : ℂ => G (y + t • v)) 0 = fderiv ℂ G y v := by
  let L : ℂ → E := fun t => y + t • v
  have hL : HasDerivAt L v 0 := by
    dsimp [L]
    simpa [add_comm] using ((hasDerivAt_id (0 : ℂ)).smul_const v).add_const y
  have hG' : HasFDerivAt G (fderiv ℂ G y) (L 0) := by
    simpa [L] using hG.hasFDerivAt
  have hcomp := HasFDerivAt.comp (x := (0 : ℂ)) hG' hL.hasFDerivAt
  calc
    deriv (fun t : ℂ => G (y + t • v)) 0 = deriv (G ∘ L) 0 := rfl
    _ = fderiv ℂ G y v := by
      rw [hcomp.hasDerivAt.deriv]
      simp

private theorem fastNB_fixedDirectionJet_analytic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U : Set E} (hU : IsOpen U)
    {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) (directions : List E) :
    AnalyticOnNhd ℂ (fastNB_fixedDirectionJet directions f) U := by
  induction directions with
  | nil => exact hf
  | cons v rest ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (fastNB_fixedDirectionJet rest f)) U :=
        ih.fderiv
      have happ : AnalyticOnNhd ℂ
          (fun x => fderiv ℂ (fastNB_fixedDirectionJet rest f) x v) U :=
        (ContinuousLinearMap.apply ℂ ℂ v).comp_analyticOnNhd hderiv
      simpa only [fastNB_fixedDirectionJet] using happ

private theorem fastNB_fixedDirectionJet_eq_mixedOutputJet (C : MixedCertificate K S)
    (f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ) (word : List (Fin a)) :
    fastNB_fixedDirectionJet
      (word.map fun j => mixedDirection (C.layout (Pi.single j 1))) f =
        mixedOutputJet C f word := by
  induction word with
  | nil => rfl
  | cons j rest ih =>
      funext p
      change fderiv ℂ
          (fastNB_fixedDirectionJet
            (rest.map fun j => mixedDirection (C.layout (Pi.single j 1))) f) p
          (mixedDirection (C.layout (Pi.single j 1))) =
        fderiv ℂ (mixedOutputJet C f rest) p
          (mixedDirection (C.layout (Pi.single j 1)))
      rw [ih]

private theorem fastNB_fixedDirectionJet_bound_of_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : E → ℂ} {ρ M δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) (hana : AnalyticOnNhd ℂ f (Metric.ball (0 : E) ρ))
    (hbnd : ∀ y ∈ Metric.ball (0 : E) ρ, ‖f y‖ ≤ M) (N : ℕ)
    (directions : List E) (hlen : directions.length ≤ N) {y : E}
    (hy : y ∈ Metric.ball (0 : E) (ρ - directions.length * δ)) :
    ‖fastNB_fixedDirectionJet directions f y‖ ≤
      M * δ⁻¹ ^ directions.length * fastNB_directionWeight directions := by
  induction directions generalizing y with
  | nil =>
      have hyρ : y ∈ Metric.ball (0 : E) ρ := by simpa using hy
      simpa [fastNB_fixedDirectionJet, fastNB_directionWeight] using hbnd y hyρ
  | cons v rest ih =>
      have hlen' : rest.length + 1 ≤ N := by simpa using hlen
      have hrest : rest.length ≤ N := by omega
      have hpoint : dist y 0 < ρ - ((rest.length : ℝ) + 1) * δ := by
        simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using
          (Metric.mem_ball.mp hy)
      let ε : ℝ := δ / (‖v‖ + 1)
      have hden : 0 < ‖v‖ + 1 := by positivity
      have hε : 0 < ε := div_pos hδ hden
      have hdisp : ε * ‖v‖ ≤ δ := by
        have hmul : δ * ‖v‖ ≤ δ * (‖v‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v]) hδ.le
        calc
          ε * ‖v‖ = (δ * ‖v‖) / (‖v‖ + 1) := by dsimp [ε]; ring
          _ ≤ δ := (div_le_iff₀ hden).2 (by simpa using hmul)
      have hmove (t : ℂ) (ht : ‖t‖ ≤ ε) :
          dist (y + t • v) 0 < ρ - (rest.length : ℝ) * δ := by
        have htri : dist (y + t • v) 0 ≤ dist y 0 + ‖t‖ * ‖v‖ := by
          calc
            dist (y + t • v) 0 = ‖(y + t • v) - 0‖ := dist_eq_norm _ _
            _ = ‖y + t • v‖ := by simp
            _ ≤ ‖y‖ + ‖t • v‖ := norm_add_le _ _
            _ = dist y 0 + ‖t‖ * ‖v‖ := by simp [dist_eq_norm, norm_smul]
        have hsmall : dist y 0 + ‖t‖ * ‖v‖ ≤ dist y 0 + δ := by
          have h1 : ‖t‖ * ‖v‖ ≤ ε * ‖v‖ :=
            mul_le_mul_of_nonneg_right ht (norm_nonneg v)
          nlinarith [h1, hdisp]
        have hstrict : dist y 0 + δ < ρ - (rest.length : ℝ) * δ := by
          linarith [hpoint]
        exact (htri.trans hsmall).trans_lt hstrict
      have hyρ : y ∈ Metric.ball (0 : E) ρ := by
        apply Metric.mem_ball.mpr
        have hnonneg : 0 ≤ ((rest.length : ℝ) + 1) * δ :=
          mul_nonneg (by positivity) hδ.le
        have hle : ρ - ((rest.length : ℝ) + 1) * δ ≤ ρ := by linarith
        exact lt_of_lt_of_le hpoint hle
      have hjetana : AnalyticOnNhd ℂ (fastNB_fixedDirectionJet rest f)
          (Metric.ball (0 : E) ρ) :=
        fastNB_fixedDirectionJet_analytic Metric.isOpen_ball hana rest
      have hdiffAt : DifferentiableAt ℂ (fastNB_fixedDirectionJet rest f) y :=
        (hjetana.differentiableOn).differentiableAt
          (Metric.isOpen_ball.mem_nhds hyρ)
      let G : E → ℂ := fastNB_fixedDirectionJet rest f
      let L : ℂ → E := fun t => y + t • v
      let g : ℂ → ℂ := fun t => G (L t)
      have hSana : AnalyticOnNhd ℂ g (L ⁻¹' Metric.ball (0 : E)
          (ρ - (rest.length : ℝ) * δ)) := by
        intro t ht
        have hline : AnalyticAt ℂ L t :=
          analyticAt_const.add (analyticAt_id.smul analyticAt_const)
        change L t ∈ Metric.ball (0 : E) (ρ - (rest.length : ℝ) * δ) at ht
        have hrad : ρ - (rest.length : ℝ) * δ ≤ ρ := by
          exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hδ.le)
        have htρ : L t ∈ Metric.ball (0 : E) ρ :=
          Metric.mem_ball.mpr ((Metric.mem_ball.mp ht).trans_le hrad)
        have hcomp := AnalyticAt.comp (g := G) (f := L) (x := t)
          (hjetana (L t) htρ) hline
        simpa only [Function.comp_def, g] using hcomp
      have hsub : Metric.closedBall (0 : ℂ) ε ⊆
          L ⁻¹' Metric.ball (0 : E) (ρ - (rest.length : ℝ) * δ) := by
        intro t ht
        have ht_norm : ‖t‖ ≤ ε := by
          have hmem := Metric.mem_closedBall.mp ht
          simpa [dist_eq_norm] using hmem
        exact Metric.mem_ball.mpr (hmove t ht_norm)
      have hdiffCl : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) ε) :=
        (hSana.differentiableOn).diffContOnCl_ball hsub
      have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) ε,
          ‖g z‖ ≤ M * δ⁻¹ ^ rest.length * fastNB_directionWeight rest := by
        intro z hz
        have hznorm : ‖z‖ = ε := by
          have hmem := Metric.mem_sphere.mp hz
          simpa [dist_eq_norm] using hmem
        have hzle : ‖z‖ ≤ ε := hznorm.le
        have hbound := ih hrest (y := L z) (Metric.mem_ball.mpr (hmove z hzle))
        simpa [g, G, L] using hbound
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        hε hdiffCl hsphere
      have hderivId : deriv g 0 = fderiv ℂ G y v := by
        simpa [g, G, L] using fastNB_deriv_affine_comp (G := G) (y := y) (v := v) hdiffAt
      have hrecip : ε⁻¹ = δ⁻¹ * (‖v‖ + 1) := by
        dsimp [ε]
        field_simp [hδ.ne', hden.ne']
      have hpow : (M * δ⁻¹ ^ rest.length * fastNB_directionWeight rest) / ε =
          M * δ⁻¹ ^ (rest.length + 1) * ((‖v‖ + 1) * fastNB_directionWeight rest) := by
        rw [div_eq_mul_inv, hrecip, pow_succ]
        ring
      calc
        ‖fastNB_fixedDirectionJet (v :: rest) f y‖ = ‖deriv g 0‖ := by
          rw [fastNB_fixedDirectionJet, hderivId]
        _ ≤ (M * δ⁻¹ ^ rest.length * fastNB_directionWeight rest) / ε := hcauchy
        _ = M * δ⁻¹ ^ (rest.length + 1) * ((‖v‖ + 1) * fastNB_directionWeight rest) := hpow
        _ = M * δ⁻¹ ^ (v :: rest).length * fastNB_directionWeight (v :: rest) := by
          simp [fastNB_directionWeight, List.length_cons]

/-- Cauchy estimate for jets along a word: a jet at zero of a function holomorphic and bounded by `M` on the ball of
radius `ρ` is at most a constant of the word times `M / ρ ^ (length)`. Source: `08-mixed.tex:1130–1135`. -/
private theorem fastNB_norm_mixedOutputJet_le (C : MixedCertificate K S) (word : List (Fin a)) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ) (ρ M : ℝ), 0 < ρ →
      AnalyticOnNhd ℂ f (Metric.ball 0 ρ) → (∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ, ‖f v‖ ≤ M) →
        ‖mixedOutputJet C f word 0‖ ≤ K₀ * M / ρ ^ word.length := by
  let directions : List ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    word.map fun j => mixedDirection (C.layout (Pi.single j 1))
  let N : ℕ := word.length
  let K₀ : ℝ := (((N : ℝ) + 1) ^ N) * fastNB_directionWeight directions
  have hK₀ : 0 ≤ K₀ := by
    dsimp [K₀]
    exact mul_nonneg (pow_nonneg (by positivity) _) (fastNB_directionWeight_pos directions).le
  refine ⟨K₀, hK₀, ?_⟩
  intro f ρ M hρ hana hbnd
  let δ : ℝ := ρ / ((N : ℝ) + 1)
  have hδ : 0 < δ := div_pos hρ (by positivity)
  have hcenter : (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ∈
      Metric.ball 0 (ρ - (directions.length : ℝ) * δ) := by
    apply Metric.mem_ball.mpr
    rw [dist_self]
    have hfrac : (N : ℝ) / ((N : ℝ) + 1) < 1 := by
      apply (div_lt_iff₀ (by positivity)).2
      linarith
    have hrad : (directions.length : ℝ) * δ < ρ := by
      have hlen : directions.length = N := by simp [N, directions]
      rw [hlen]
      calc
        (N : ℝ) * δ = ρ * ((N : ℝ) / ((N : ℝ) + 1)) := by
          dsimp [δ]
          ring
        _ < ρ * 1 := mul_lt_mul_of_pos_left hfrac hρ
        _ = ρ := by ring
    linarith
  have hgeneric := fastNB_fixedDirectionJet_bound_of_ball hρ hδ hana hbnd N directions
    (by simp [N, directions]) hcenter
  have hjet : fastNB_fixedDirectionJet directions f = mixedOutputJet C f word := by
    simpa [directions] using fastNB_fixedDirectionJet_eq_mixedOutputJet C f word
  have hδinv : δ⁻¹ = ((N : ℝ) + 1) / ρ := by
    dsimp [δ]
    field_simp [hρ.ne', show (0 : ℝ) < (N : ℝ) + 1 by positivity]
  have hformula : M * δ⁻¹ ^ directions.length * fastNB_directionWeight directions =
      K₀ * M / ρ ^ word.length := by
    rw [hδinv]
    dsimp [K₀]
    have hlen : directions.length = word.length := by simp [directions]
    rw [hlen, div_pow]
    field_simp [hρ.ne']
    ring
  simpa [hjet] using hgeneric.trans_eq hformula

/-- Word jets of a function analytic on an open set are analytic there. -/
private theorem fastNB_mixedOutputJet_analytic {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)}
    {f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ} (hf : AnalyticOnNhd ℂ f U) (word : List (Fin a)) :
    AnalyticOnNhd ℂ (mixedOutputJet C f word) U := by
  induction word with
  | nil => exact hf
  | cons j rest ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (mixedOutputJet C f rest)) U := ih.fderiv
      have happ : AnalyticOnNhd ℂ
          (fun x => fderiv ℂ (mixedOutputJet C f rest) x (mixedDirection (C.layout (Pi.single j 1)))) U :=
        (ContinuousLinearMap.apply ℂ ℂ (mixedDirection (C.layout (Pi.single j 1)))).comp_analyticOnNhd hderiv
      simpa only [mixedOutputJet] using happ

/-- Word jets are linear in the function, at points of an open set where the functions are analytic. -/
private theorem fastNB_mixedOutputJet_sub_apply {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)}
    (hU : IsOpen U) {f g : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (word : List (Fin a)) :
    ∀ x ∈ U, mixedOutputJet C (fun v => f v - g v) word x =
      mixedOutputJet C f word x - mixedOutputJet C g word x := by
  induction word with
  | nil => intro x _; rfl
  | cons j rest ih =>
      intro x hx
      have hfun : mixedOutputJet C (fun v => f v - g v) rest =ᶠ[nhds x]
          fun y => mixedOutputJet C f rest y - mixedOutputJet C g rest y := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      have hdf : DifferentiableAt ℂ (mixedOutputJet C f rest) x :=
        ((fastNB_mixedOutputJet_analytic hf rest) x hx).differentiableAt
      have hdg : DifferentiableAt ℂ (mixedOutputJet C g rest) x :=
        ((fastNB_mixedOutputJet_analytic hg rest) x hx).differentiableAt
      simp only [mixedOutputJet]
      rw [hfun.fderiv_eq, fderiv_fun_sub hdf hdg, ContinuousLinearMap.sub_apply]

/-- The frozen charge cutoff is monotone in the bin. -/
private theorem fastNB_cutoff_mono {ε : ℝ} (hε : 0 ≤ ε) {p p' : ℤ} (hpp : p ≤ p') :
    fastCutoff ε p ≤ fastCutoff ε p' := by
  unfold fastCutoff
  have h2 : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ p' := zpow_le_zpow_right₀ (by norm_num) hpp
  have hmul : ε * (2 : ℝ) ^ p ≤ ε * (2 : ℝ) ^ p' := mul_le_mul_of_nonneg_left h2 hε
  have hfl : ⌊ε * (2 : ℝ) ^ p⌋₊ ≤ ⌊ε * (2 : ℝ) ^ p'⌋₊ := Nat.floor_le_floor hmul
  omega

/-- Pointwise cutoff difference for the natural charge, stage `false`: the two base values differ by at most a
constant times `‖D‖ ^ (⌊N_p / ω⌋ − 1)`, where `N_p ≤ N_{p'}` are the cutoffs of the two bins. This is
`fastChargeTerm_cutoff_tail` at the charge `hν.choose`; the room conditions it needs are explicit hypotheses. -/
private theorem fastNB_base_cutoff_diff {A : PrimitiveFlagMap (.mixed S C) D} (h : S.damped = true)
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (ε ε' ν : ℝ) (hε : 0 ≤ ε)
    (hν : ∃ j : ℕ, (j : ℝ) = ν) (p p' : ℤ) (hpp : p ≤ p')
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S)
    (δ L₀ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hdom : ((fastPoleRatio g (fastExtension D)).value y, (0 : ℂ), pt.2.2.2) ∈
      mixedFastChartDomain S (fastCutoff ε p') (fastFiberOrder ν) (4 * Φ.parameterRadius))
    (hmarg : mixedChartPoleMargin S (fastFiberOrder ν)
      ((fastPoleRatio g (fastExtension D)).value y, (0 : ℂ), pt.2.2.2) δ)
    (hpole : ∀ z : ℂ, ‖z‖ ≤ ‖fastSlotAt g y.1 .shift trivial‖ →
      mixedChartPoleFree S (fastFiberOrder ν) ((fastPoleRatio g (fastExtension D)).value y) z)
    (hamp : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2) (hstate : ‖pt.2.2.1‖ < Φ.stateRadius)
    (hDv : ‖fastSlotAt g y.1 .shift trivial‖ ≤ 1 / 2) (hLD : ‖fastLDValue g y.1‖ ≤ L₀)
    (hq : ‖fastSlotAt g y.1 .charge trivial‖ ≤ 1) :
    ∃ (K : ℝ) (P : ℕ), 0 ≤ K ∧
      ‖fastBaseValueAt g (fastExtension D) Φ ε ε' ν false p y pt -
          fastBaseValueAt g (fastExtension D) Φ ε ε' ν false p' y pt‖ ≤
        K * (1 + ‖(fastPoleRatio g (fastExtension D)).value y‖ + δ⁻¹) ^ P *
          ‖fastSlotAt g y.1 .shift trivial‖ ^ (⌊(fastCutoff ε p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) := by
  have hr : ((hν.choose : ℕ) : ℝ) = ν := hν.choose_spec
  have hM : 1 ≤ fastFiberOrder ν := le_max_right _ _
  have hrM : hν.choose ≤ fastFiberOrder ν := by
    have h1 : ((hν.choose : ℕ) : ℝ) ≤ (⌈ν⌉₊ : ℝ) := by
      rw [hr]
      exact Nat.le_ceil ν
    have h2 : hν.choose ≤ ⌈ν⌉₊ := by exact_mod_cast h1
    exact h2.trans (le_max_left _ _)
  obtain ⟨K, P, hK, hbd⟩ :=
    fastChargeTerm_cutoff_tail h Φ (fastFiberOrder ν) hν.choose hM hrM L₀
  have hN : 1 ≤ fastCutoff ε p := Nat.le_add_left 1 _
  have hN' : 1 ≤ fastCutoff ε p' := Nat.le_add_left 1 _
  refine ⟨K, P, hK, ?_⟩
  unfold fastBaseValueAt
  simp only [dif_pos hν, Bool.false_eq_true, ↓reduceIte]
  exact hbd (fastCutoff ε p) (fastCutoff ε p') hN hN' (fastNB_cutoff_mono hε hpp)
    ((fastPoleRatio g (fastExtension D)).value y) (fastSlotAt g y.1 .shift trivial)
    (fastLDValue g y.1) (fastSlotAt g y.1 .charge trivial) pt δ hδ hδ1 hdom hmarg hpole hamp hstate hDv hLD hq

/-- A nonempty-or-empty finite set of positive reals has a positive common lower bound. -/
private theorem fastNB_finite_min {ι : Type*} (s : Set ι) (hs : s.Finite) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 < g i) : ∃ d : ℝ, 0 < d ∧ ∀ i ∈ s, d ≤ g i := by
  classical
  rcases Set.eq_empty_or_nonempty s with hE | hne
  · exact ⟨1, one_pos, fun i hi => by simp [hE] at hi⟩
  · obtain ⟨i1, hi1⟩ := hne
    have hFne : hs.toFinset.Nonempty := ⟨i1, hs.mem_toFinset.mpr hi1⟩
    obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image hs.toFinset g hFne
    exact ⟨g i0, hg i0 (hs.mem_toFinset.mp hi0), fun i hi => hmin i (hs.mem_toFinset.mpr hi)⟩

/-- Lattice lower bound: the imbalances lie in `ω ℤ`, and a complex shift `z` keeps every imbalance plus `z` away
from zero by a uniform amount. -/
private theorem fastNB_lattice_lower {ι : Type*} (ω : ℝ) (hω : 0 < ω) (imb : ι → ℝ)
    (hlat : ∀ μ, ∃ q : ℤ, imb μ = ω * q) (z : ℂ) (hz : ∀ μ, (imb μ : ℂ) + z ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ μ, d ≤ ‖(imb μ : ℂ) + z‖ := by
  classical
  choose q hq using hlat
  by_cases him : z.im = 0
  · obtain ⟨x, hx⟩ : ∃ x : ℝ, z = (x : ℂ) := ⟨z.re, Complex.ext (by simp) (by simp [him])⟩
    have hnorm : ∀ μ, ‖(imb μ : ℂ) + z‖ = |imb μ + x| := by
      intro μ
      have h1 : (imb μ : ℂ) + z = ((imb μ + x : ℝ) : ℂ) := by
        rw [hx]; push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
    have hpos : ∀ μ, 0 < |imb μ + x| := by
      intro μ
      have := norm_pos_iff.mpr (hz μ)
      rwa [hnorm μ] at this
    obtain ⟨N, hN⟩ := exists_nat_gt (|x| / ω + 1)
    have hfin : {k : ℤ | |ω * (k : ℝ) + x| < ω}.Finite := by
      apply (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset
      intro k hk
      have hk' : |ω * (k : ℝ) + x| < ω := hk
      have h1 : |ω * (k : ℝ)| ≤ |ω * (k : ℝ) + x| + |x| := by
        have := abs_sub (ω * (k : ℝ) + x) x
        rwa [add_sub_cancel_right] at this
      have h2 : |ω * (k : ℝ)| = ω * |(k : ℝ)| := by
        rw [abs_mul, abs_of_pos hω]
      have h3 : ω * ((|k| : ℤ) : ℝ) < ω + |x| := by
        rw [Int.cast_abs]
        linarith
      have h4 : ((|k| : ℤ) : ℝ) < N := by
        have h5 : ((|k| : ℤ) : ℝ) < (ω + |x|) / ω := by
          rw [lt_div_iff₀ hω]
          linarith
        have h6 : (ω + |x|) / ω = |x| / ω + 1 := by
          rw [add_div, div_self hω.ne']
          ring
        linarith
      have h7 : |k| < (N : ℤ) := by exact_mod_cast h4
      exact ⟨(abs_lt.mp h7).1.le, (abs_lt.mp h7).2.le⟩
    have hKfin : {k : ℤ | |ω * (k : ℝ) + x| < ω ∧ ∃ μ, q μ = k}.Finite :=
      hfin.subset fun k hk => hk.1
    obtain ⟨dK, hdK, hdKle⟩ := fastNB_finite_min _ hKfin (fun k => |ω * (k : ℝ) + x|)
      (fun k hk => by
        show 0 < |ω * (k : ℝ) + x|
        obtain ⟨μ, hμ⟩ := hk.2
        rw [← hμ]
        have := hpos μ
        rwa [hq μ] at this)
    refine ⟨min ω dK, lt_min hω hdK, fun μ => ?_⟩
    rw [hnorm μ]
    by_cases hlow : |imb μ + x| < ω
    · have hmem : q μ ∈ {k : ℤ | |ω * (k : ℝ) + x| < ω ∧ ∃ μ, q μ = k} := by
        refine ⟨?_, μ, rfl⟩
        rw [← hq μ]
        exact hlow
      have h1 := hdKle (q μ) hmem
      rw [hq μ]
      exact (min_le_right _ _).trans h1
    · rw [hq μ] at hlow ⊢
      exact (min_le_left _ _).trans (not_lt.mp hlow)
  · refine ⟨|z.im|, abs_pos.mpr him, fun μ => ?_⟩
    have h := Complex.abs_im_le_norm ((imb μ : ℂ) + z)
    have hIm : ((imb μ : ℂ) + z).im = z.im := by simp
    rw [hIm] at h
    exact h

/-- Uniform pole margin: if the imbalances plus `l c₀` avoid zero for every nonzero `l` with `|l| ≤ M`, then the
margin `δ` holds for every `c` in a fixed disc about `c₀`. -/
private theorem fastNB_margin_uniform {ι : Type*} (ω : ℝ) (hω : 0 < ω) (imb : ι → ℝ)
    (hlat : ∀ μ, ∃ q : ℤ, imb μ = ω * q) (M : ℕ) (c0 : ℂ)
    (hpf : ∀ μ (l : ℤ), l ≠ 0 → l.natAbs ≤ M → (imb μ : ℂ) + (l : ℂ) * c0 ≠ 0) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ c : ℂ, ‖c - c0‖ ≤ ε → ∀ μ (l : ℤ), l ≠ 0 → l.natAbs ≤ M →
      δ ≤ ‖(imb μ : ℂ) + (l : ℂ) * c‖ := by
  classical
  have hl : ∀ l : ℤ, ∃ d : ℝ, 0 < d ∧ (l ≠ 0 → l.natAbs ≤ M → ∀ μ, d ≤ ‖(imb μ : ℂ) + (l : ℂ) * c0‖) := by
    intro l
    by_cases hl : l ≠ 0 ∧ l.natAbs ≤ M
    · obtain ⟨d, hd, hdle⟩ := fastNB_lattice_lower ω hω imb hlat ((l : ℂ) * c0)
        (fun μ => hpf μ l hl.1 hl.2)
      exact ⟨d, hd, fun _ _ μ => hdle μ⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hl⟩
  choose dl hdl hdle using hl
  have hLfin : {l : ℤ | l ≠ 0 ∧ l.natAbs ≤ M}.Finite := by
    apply (Set.finite_Icc (-(M : ℤ)) (M : ℤ)).subset
    intro l hl
    have h1 : (l.natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast hl.2
    rcases Int.natAbs_eq l with h | h <;> constructor <;> omega
  obtain ⟨D0, hD0, hD0le⟩ := fastNB_finite_min _ hLfin dl (fun l _ => hdl l)
  refine ⟨D0 / 2, D0 / (2 * ((M : ℝ) + 1)), by positivity, by positivity, fun c hc μ l hl hlM => ?_⟩
  have hdl' : D0 ≤ dl l := hD0le l ⟨hl, hlM⟩
  have hbase : dl l ≤ ‖(imb μ : ℂ) + (l : ℂ) * c0‖ := hdle l hl hlM μ
  have hpert : ‖(imb μ : ℂ) + (l : ℂ) * c0‖ - ‖(l : ℂ) * (c - c0)‖ ≤ ‖(imb μ : ℂ) + (l : ℂ) * c‖ := by
    have hsplit : (imb μ : ℂ) + (l : ℂ) * c0 = ((imb μ : ℂ) + (l : ℂ) * c) - (l : ℂ) * (c - c0) := by
      ring
    have h2 := norm_sub_le ((imb μ : ℂ) + (l : ℂ) * c) ((l : ℂ) * (c - c0))
    rw [← hsplit] at h2
    linarith
  have hlabs : ‖(l : ℂ)‖ ≤ (M : ℝ) := by
    rw [Complex.norm_intCast]
    have h1 : |(l : ℝ)| = (l.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [h1]
    exact_mod_cast hlM
  have hnorm_l : ‖(l : ℂ) * (c - c0)‖ ≤ (M : ℝ) * (D0 / (2 * ((M : ℝ) + 1))) := by
    rw [norm_mul]
    exact mul_le_mul hlabs hc (norm_nonneg _) (by positivity)
  have hMeps : (M : ℝ) * (D0 / (2 * ((M : ℝ) + 1))) ≤ D0 / 2 := by
    have hM1 : (M : ℝ) / ((M : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc (M : ℝ) * (D0 / (2 * ((M : ℝ) + 1))) = (D0 / 2) * ((M : ℝ) / ((M : ℝ) + 1)) := by
          field_simp
      _ ≤ (D0 / 2) * 1 := mul_le_mul_of_nonneg_left hM1 (by positivity)
      _ = D0 / 2 := by ring
  linarith

/-- The clock shift has norm at most the norm of the shift pair. -/
private theorem fastNB_clockShift_norm_le (v : ℂ × ℂ) (c : Fin 2) :
    ‖fastClockShift v c‖ ≤ ‖v‖ := by
  unfold fastClockShift
  split_ifs
  · exact norm_fst_le v
  · exact norm_snd_le v

/-- The exponential is at most `2` on `(-∞, 1/2]`. -/
private theorem fastNB_exp_le_two (x : ℝ) (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h1 : -x + 1 ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 : (1 : ℝ) / 2 ≤ Real.exp (-x) := by linarith
  have hpos : 0 < Real.exp x := Real.exp_pos x
  nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr h3)]

/-- A small shift multiplies the damping argument by at most `2`. -/
private theorem fastNB_shift_slot_norm {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ω ν : ℝ) (hω : 0 < ω) (v : ℂ × ℂ) (hv : ω * ‖v‖ ≤ 1 / 2)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    ‖fastSlotAt g (fastSlotShift g ω ν v z) .shift trivial‖ ≤ 2 * ‖fastSlotAt g z .shift trivial‖ := by
  have hslot : fastSlotAt g (fastSlotShift g ω ν v z) .shift trivial =
      z (fastSlotEquiv g ⟨.shift, trivial⟩) *
        Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d)) := by
    have hsym : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨.shift, trivial⟩) = ⟨.shift, trivial⟩ :=
      Equiv.symm_apply_apply _ _
    simp only [fastSlotAt, fastSlotShift, hsym]
  have hexp : ‖Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖ ≤ 2 := by
    rw [Complex.norm_exp]
    have h1 : (-(ω : ℂ) * fastClockShift v (otherMixedClock d)).re ≤
        ‖-(ω : ℂ) * fastClockShift v (otherMixedClock d)‖ := Complex.re_le_norm _
    have h2 : ‖-(ω : ℂ) * fastClockShift v (otherMixedClock d)‖ ≤ ω * ‖v‖ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hω.le]
      have := fastNB_clockShift_norm_le v (otherMixedClock d)
      nlinarith [norm_nonneg (fastClockShift v (otherMixedClock d))]
    have h3 : Real.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d)).re ≤ 2 :=
      fastNB_exp_le_two _ (by linarith)
    exact h3
  rw [hslot, norm_mul]
  calc ‖z (fastSlotEquiv g ⟨.shift, trivial⟩)‖ *
        ‖Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖
      ≤ ‖z (fastSlotEquiv g ⟨.shift, trivial⟩)‖ * 2 :=
        mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    _ = 2 * ‖z (fastSlotEquiv g ⟨.shift, trivial⟩)‖ := by ring

/-- The chart domain grows with its parameter radius. -/
private theorem fastNB_chartDomain_mono (S : MixedSpec) (N M : ℕ) {r r' : ℝ} (hr : r ≤ r') :
    mixedFastChartDomain S N M r ⊆ mixedFastChartDomain S N M r' := by
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  exact ⟨h1, h2, h3, lt_of_lt_of_le h4 hr, h5, h6⟩

/-- The retained pole ratio is continuous along a continuous family of slot vectors at a point where its denominator
factors do not vanish (the ordinary part is fixed). -/
private theorem fastNB_value_continuousAt {d n' : ℕ} {X : Type*} [TopologicalSpace X]
    (Q : RationalPoleRatio d n') (w : ComplexSpace n') (a : X → (Fin d → ℂ)) (ha : Continuous a) (x0 : X)
    (hinv : a x0 Q.inverseSlot ≠ 0) (hden : 1 + ∑ t, Q.denominator t w * a x0 t ≠ 0) :
    ContinuousAt (fun x => Q.value (a x, w)) x0 := by
  unfold RationalPoleRatio.value
  have hnum : Continuous fun x => Q.unit w * (1 + ∑ t, Q.numerator t w * a x t) := by
    apply Continuous.mul continuous_const
    apply Continuous.add continuous_const
    exact continuous_finset_sum _ fun t _ => continuous_const.mul ((continuous_apply t).comp ha)
  have hden' : ContinuousAt (fun x => a x Q.inverseSlot * (1 + ∑ t, Q.denominator t w * a x t)) x0 := by
    apply ContinuousAt.mul
    · exact ((continuous_apply Q.inverseSlot).comp ha).continuousAt
    · exact (continuous_const.add
        (continuous_finset_sum _ fun t _ => continuous_const.mul ((continuous_apply t).comp ha))).continuousAt
  exact ContinuousAt.div hnum.continuousAt hden' (mul_ne_zero hinv hden)

/-- The clock shift is continuous in the shift pair. -/
private theorem fastNB_clockShift_continuous (c : Fin 2) :
    Continuous (fun v : ℂ × ℂ => fastClockShift v c) := by
  unfold fastClockShift
  split_ifs
  · exact continuous_fst
  · exact continuous_snd

/-- The slot shift is jointly continuous in the slot vector and the shift pair. -/
private theorem fastNB_slotShift_continuous {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ω ν : ℝ) :
    Continuous (fun x : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × (ℂ × ℂ) =>
      fastSlotShift g ω ν x.2 x.1) := by
  apply continuous_pi
  intro t
  have hz : Continuous (fun x : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × (ℂ × ℂ) => x.1 t) :=
    (continuous_apply t).comp continuous_fst
  have hsh : ∀ c : Fin 2, Continuous (fun x : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × (ℂ × ℂ) =>
      fastClockShift x.2 c) := fun c => (fastNB_clockShift_continuous c).comp continuous_snd
  have hslot : ∀ s : FastSlot m, (hs : FastSlot.Valid g s) →
      Continuous (fun x : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × (ℂ × ℂ) => fastSlotAt g x.1 s hs) :=
    fun s hs => (continuous_apply _).comp continuous_fst
  simp only [fastSlotShift]
  rcases h : ((fastSlotEquiv g).symm t).1 with (_ | _ | l | _ | _ | ⟨c, l⟩ | c | c) <;> dsimp only
  · exact hz.mul (Complex.continuous_exp.comp (continuous_const.mul (hsh d)))
  · exact hz.mul (Complex.continuous_exp.comp (continuous_const.mul (hsh (otherMixedClock d))))
  · exact hz.mul (Complex.continuous_exp.comp (continuous_const.mul (hsh (otherMixedClock d))))
  · exact ((hz.add ((hsh (otherMixedClock d)).mul (hslot FastSlot.shift trivial))).mul
      (Complex.continuous_exp.comp (continuous_const.mul (hsh (otherMixedClock d)))))
  · exact hz
  · exact hz
  · exact hz.add ((hsh c).mul (hslot (FastSlot.leadInverse c) trivial))
  · exact hz

set_option maxHeartbeats 1000000 in
/-- The retained pole ratio of the shifted slots is continuous at a point with regular denominators and the
ordinary part fixed. -/
private theorem fastNB_poleRatio_continuousAt {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D) (ω ν : ℝ) (w : ComplexSpace n)
    (Y0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hreg : (fastPoleRatio g E).Regular (Y0, w)) :
    ContinuousAt (fun x : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
      (fastPoleRatio g E).value (fastSlotShift g ω ν x.2.1 x.1, w)) (Y0, 0) := by
  have ha : Continuous (fun x : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S) => fastSlotShift g ω ν x.2.1 x.1) :=
    (fastNB_slotShift_continuous g ω ν).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h0 : fastSlotShift g ω ν (0 : ℂ × ℂ) Y0 = Y0 := fastSlotShift_zero g ω ν Y0
  have hinv : fastSlotShift g ω ν ((0 : (ℂ × ℂ) × MixedCoefficientPoint S).1) Y0 (fastPoleRatio g E).inverseSlot ≠ 0 := by
    rw [Prod.fst_zero, h0]
    exact hreg.1
  have hden : 1 + ∑ t, (fastPoleRatio g E).denominator t w *
      fastSlotShift g ω ν ((0 : (ℂ × ℂ) × MixedCoefficientPoint S).1) Y0 t ≠ 0 := by
    rw [Prod.fst_zero, h0]
    exact hreg.2
  exact fastNB_value_continuousAt (fastPoleRatio g E) w
    (fun x : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
      fastSlotShift g ω ν x.2.1 x.1) ha (Y0, 0) hinv hden

/-- The summed `L · D` argument is bounded by the number of its summands times the bound on the slots. -/
private theorem fastNB_LD_norm_le {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (y : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hy : ∀ t, ‖y t‖ ≤ B) : ‖fastLDValue g y‖ ≤ (Fintype.card (FastSlotIndex g) : ℝ) * B := by
  unfold fastLDValue
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ : FastSlotIndex g => B) fun s _ => ?_) ?_
  · obtain ⟨s1, hs1⟩ := s
    rw [norm_mul]
    cases s1 <;> simp [hy, hB]
  · exact le_of_eq (by simp [Finset.sum_const, nsmul_eq_mul])

/-- The core estimate: on a closed polydisc about a point of both rooms, with the damping coordinate of that point
zero, the two presentation values differ by at most `K ‖Y_D‖ ^ e`, where `e` is one less than the cutoff order
`⌊N_p / ω⌋`. Source: `08-mixed.tex:1032–1035`, via `fastChargeTerm_cutoff_tail` and Cauchy estimates in the
clock shift of the word jets. -/
private theorem fastNB_value_diff_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (aword : List (Fin a)) (h : S.damped = true) (ν : ℝ)
    (hnat : ∃ r : ℕ, (r : ℝ) = ν) (hν : 0 ≤ ν) (p p' : ℤ) (hpp' : p ≤ p')
    (y0 : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hy0 : y0 ∈ fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
    (hy0' : y0 ∈ fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p')
    (hD0 : y0.1 (fastSlotEquiv g ⟨.shift, trivial⟩) = 0) :
    ∃ K R : ℝ, 0 ≤ K ∧ 0 < R ∧ ∀ Y : Fin (Fintype.card (FastSlotIndex g)) → ℂ,
      (∀ i, ‖Y i - y0.1 i‖ ≤ R) →
        (Y, y0.2) ∈ fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p ∧
        (Y, y0.2) ∈ fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p' ∧
        ‖fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p (Y, y0.2) -
            fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p' (Y, y0.2)‖ ≤
          K * ‖Y (fastSlotEquiv g ⟨.shift, trivial⟩)‖ ^
            (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) := by
  classical
  -- analyticity and openness of the sets of shifted points, for both bins
  obtain ⟨hSo, hSan⟩ := analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p
    (fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
    (fastBaseValueAt_false_analytic_joint g Φ κ ν p)
  obtain ⟨hSo', hSan'⟩ := analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p'
    (fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p')
    (fastBaseValueAt_false_analytic_joint g Φ κ ν p')
  -- the base point lies in both sets
  have hJ0 : (y0, fastCoefficientPoint (fastChartData A) y0.2) ∈
      fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p :=
    mem_fastJointWideRoom_of_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p
      (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p hy0)
  have hJ0' : (y0, fastCoefficientPoint (fastChartData A) y0.2) ∈
      fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p' :=
    mem_fastJointWideRoom_of_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p'
      (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p' hy0')
  obtain ⟨ε1, hε1, hball⟩ := Metric.isOpen_iff.mp (hSo.inter hSo')
    (y0, (0 : (ℂ × ℂ) × MixedCoefficientPoint S))
    ⟨⟨hy0.1, by simp only [Prod.fst_zero, Prod.snd_zero, fastSlotShift_zero, add_zero]; exact hJ0⟩,
     ⟨hy0'.1, by simp only [Prod.fst_zero, Prod.snd_zero, fastSlotShift_zero, add_zero]; exact hJ0'⟩⟩
  obtain ⟨ε2, hε2, hball2⟩ := Metric.isOpen_iff.mp
    (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p) y0 hy0
  obtain ⟨ε3, hε3, hball3⟩ := Metric.isOpen_iff.mp
    (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p') y0 hy0'
  -- regularity at the base point and the pole margin there
  have hgood0 := hy0.2.2.2.2.2.2.1 rfl
  have hreg : (fastPoleRatio g (fastExtension D)).Regular (y0.1, y0.2) := hgood0.1
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℂ, c0 = (fastPoleRatio g (fastExtension D)).value (y0.1, y0.2) := ⟨_, rfl⟩
  have hlat : ∀ μ : MixedFastIndex S, ∃ q : ℤ,
      (((mixedChartImbalance S μ : ℚ) : ℝ)) = (fastOmega S : ℝ) * q := by
    intro μ
    obtain ⟨q, hq⟩ := mixedChartImbalance_mem_omega S μ
    exact ⟨q, by rw [hq]; push_cast; ring⟩
  have hPF0 : ∀ (μ : MixedFastIndex S) (l : ℤ), l ≠ 0 → l.natAbs ≤ fastFiberOrder ν →
      ((((mixedChartImbalance S μ : ℚ) : ℝ) : ℂ) + (l : ℂ) * c0) ≠ 0 := by
    intro μ l hl hlM
    have hPF : mixedChartPoleFree S (fastFiberOrder ν)
        ((fastPoleRatio g (fastExtension D)).value (y0.1, y0.2)) 0 := hgood0.2.1.2.2.2.2.2
    have h := hPF μ l hl hlM
    rw [Complex.ofReal_ratCast, hc0]
    simpa [sub_zero] using h
  obtain ⟨δ0, εM, hδ0, hεM, hmarg⟩ := fastNB_margin_uniform (fastOmega S : ℝ) (fastOmega_pos S)
    (fun μ => ((mixedChartImbalance S μ : ℚ) : ℝ)) hlat (fastFiberOrder ν) c0 hPF0
  -- continuity of the shifted pole ratio at the base point
  have hcont := fastNB_poleRatio_continuousAt g (fastExtension D) (fastOmega S : ℝ) ν y0.2 y0.1 hreg
  obtain ⟨δc, hδc, hcdist⟩ := Metric.continuousAt_iff.mp hcont (min εM 1) (lt_min hεM one_pos)
  have hcenter : (fastPoleRatio g (fastExtension D)).value
      (fastSlotShift g (fastOmega S : ℝ) ν ((0 : (ℂ × ℂ) × MixedCoefficientPoint S).1) y0.1, y0.2) = c0 := by
    rw [Prod.fst_zero, fastSlotShift_zero, hc0]
  -- the common radius
  obtain ⟨r, hr, hr1, hr2, hr3, hr4, hr5, hr6⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ ε1 / 2 ∧ r ≤ ε2 / 2 ∧ r ≤ ε3 / 2 ∧
      r ≤ δc / 2 ∧ r ≤ 1 / 4 ∧ r * (fastOmega S : ℝ) ≤ 1 / 2 := by
    refine ⟨min (min (min (ε1 / 2) (ε2 / 2)) (min (ε3 / 2) (δc / 2))) (min (1 / 4) (1 / (2 * (fastOmega S : ℝ)))),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (lt_min (half_pos hε1) (half_pos hε2)) (lt_min (half_pos hε3) (half_pos hδc)))
        (lt_min (by norm_num) (one_div_pos.mpr (mul_pos two_pos (fastOmega_pos S))))
    · simp [min_le_iff]
    · simp [min_le_iff]
    · simp [min_le_iff]
    · simp [min_le_iff]
    · simp [min_le_iff]
    · have hle : min (min (min (ε1 / 2) (ε2 / 2)) (min (ε3 / 2) (δc / 2))) (min (1 / 4) (1 / (2 * (fastOmega S : ℝ))))
          ≤ 1 / (2 * (fastOmega S : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
      have hω0 : (fastOmega S : ℝ) ≠ 0 := (fastOmega_pos S).ne'
      calc _ ≤ 1 / (2 * (fastOmega S : ℝ)) * (fastOmega S : ℝ) :=
            mul_le_mul_of_nonneg_right hle (fastOmega_pos S).le
        _ = 1 / 2 := by field_simp
  -- the uniform margin and the cutoff constants, fixed once
  obtain ⟨δ', hδ'pos, hδ'le1, hδ'le⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 ∧ δ' ≤ δ0 :=
    ⟨min δ0 1, lt_min hδ0 one_pos, min_le_right _ _, min_le_left _ _⟩
  have hM : 1 ≤ fastFiberOrder ν := le_max_right _ _
  have hrM : hnat.choose ≤ fastFiberOrder ν := by
    have h1 : ((hnat.choose : ℕ) : ℝ) ≤ (⌈ν⌉₊ : ℝ) := by
      rw [hnat.choose_spec]
      exact Nat.le_ceil ν
    exact (show hnat.choose ≤ ⌈ν⌉₊ from by exact_mod_cast h1).trans (le_max_left _ _)
  obtain ⟨K0, P0, hK0, hbd⟩ := fastChargeTerm_cutoff_tail h Φ (fastFiberOrder ν) hnat.choose hM hrM
    ((Fintype.card (FastSlotIndex g) : ℝ) * (2 * κ.slot))
  have hκp : 2 * κ.parameter ≤ 4 * Φ.parameterRadius := by
    have := κ.parameter_le
    have := κ.parameter_pos
    linarith
  have hK1 : 0 ≤ K0 * (1 + ‖c0‖ + 1 + δ'⁻¹) ^ P0 * 2 ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) := by
    have hbase : 0 ≤ 1 + ‖c0‖ + 1 + δ'⁻¹ :=
      add_nonneg (add_nonneg (add_nonneg zero_le_one (norm_nonneg _)) zero_le_one) (inv_nonneg.mpr hδ'pos.le)
    exact mul_nonneg (mul_nonneg hK0 (pow_nonneg hbase _)) (pow_nonneg (by norm_num) _)
  -- the pointwise bound on the shifts, uniformly on the polydisc and on the ball
  have hpoint : ∀ Y : Fin (Fintype.card (FastSlotIndex g)) → ℂ, dist Y y0.1 ≤ r →
      ∀ v : (ℂ × ℂ) × MixedCoefficientPoint S, ‖v‖ < r →
      ‖fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (Y, y0.2) v -
          fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p' (Y, y0.2) v‖ ≤
        K0 * (1 + ‖c0‖ + 1 + δ'⁻¹) ^ P0 * 2 ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) *
          ‖Y (fastSlotEquiv g ⟨.shift, trivial⟩)‖ ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) := by
    intro Y hY v hv
    have hmemball : ((Y, y0.2), v) ∈ Metric.ball ((y0.1, y0.2), (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) ε1 := by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, dist_self, dist_zero_right]
      exact max_lt (max_lt (by linarith) hε1) (by linarith)
    obtain ⟨hU1, hU2⟩ := hball hmemball
    obtain ⟨-, hamp1, hst1, -, hsl1, -, hstg1, -⟩ := hU1.2
    obtain ⟨-, -, -, -, -, -, hstg2, -⟩ := hU2.2
    obtain ⟨-, hdom1, hdisc1⟩ := hstg1 rfl
    obtain ⟨-, hdom2, -⟩ := hstg2 rfl
    -- the shifted ratio is close to the base ratio on the box
    have hxc : dist (Y, v) (y0.1, (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) < δc := by
      rw [Prod.dist_eq, dist_zero_right]
      exact max_lt (by linarith) (by linarith)
    have hcd := hcdist hxc
    dsimp only at hcd
    rw [hcenter, dist_eq_norm] at hcd
    have hcle : ‖(fastPoleRatio g (fastExtension D)).value
        (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2) - c0‖ ≤ εM :=
      (le_of_lt hcd).trans (min_le_left _ _)
    have hc1 : ‖(fastPoleRatio g (fastExtension D)).value
        (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2)‖ ≤ ‖c0‖ + 1 := by
      have h1 := norm_sub_norm_le ((fastPoleRatio g (fastExtension D)).value
        (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2)) c0
      have h2 : ‖(fastPoleRatio g (fastExtension D)).value
          (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2) - c0‖ ≤ 1 :=
        (le_of_lt hcd).trans (min_le_right _ _)
      linarith
    -- the margin at this point
    have hmargC : mixedChartPoleMargin S (fastFiberOrder ν)
        ((fastPoleRatio g (fastExtension D)).value (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2),
          (0 : ℂ), (fastCoefficientPoint (fastChartData A) y0.2 + v.2).2.2.2) δ' := by
      intro μ l hl hlM
      have h := hmarg _ hcle μ l hl hlM
      simp only [Complex.ofReal_ratCast] at h
      show δ' ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) *
        ((fastPoleRatio g (fastExtension D)).value (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2) - 0)‖
      rw [sub_zero]
      exact hδ'le.trans h
    -- the domain at the larger bin, from the joint room, at the larger parameter radius
    have hdomC := fastNB_chartDomain_mono S (fastCutoff κ.cutoff p') (fastFiberOrder ν) hκp hdom2
    -- the damping argument and the other slot bounds at this point
    have hωv : (fastOmega S : ℝ) * ‖v.1‖ ≤ 1 / 2 := by
      have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
      calc (fastOmega S : ℝ) * ‖v.1‖ ≤ (fastOmega S : ℝ) * r :=
            mul_le_mul_of_nonneg_left (h1.trans hv.le) (fastOmega_pos S).le
        _ ≤ 1 / 2 := by linarith [hr6, mul_comm r (fastOmega S : ℝ)]
    have hDv : ‖fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2).1 .shift trivial‖ ≤ 1 / 2 := by
      have h' : ‖fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2).1 .shift trivial‖ < 2 * κ.slot :=
        hsl1 (fastSlotEquiv g ⟨.shift, trivial⟩)
      linarith [κ.slot_le]
    have hq : ‖fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2).1 .charge trivial‖ ≤ 1 := by
      have h' : ‖fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2).1 .charge trivial‖ < 2 * κ.slot :=
        hsl1 (fastSlotEquiv g ⟨.charge, trivial⟩)
      linarith [κ.slot_le]
    have hLD : ‖fastLDValue g (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2).1‖ ≤
        (Fintype.card (FastSlotIndex g) : ℝ) * (2 * κ.slot) :=
      fastNB_LD_norm_le g _ (2 * κ.slot) (by linarith [κ.slot_pos]) (fun t => (hsl1 t).le)
    have hamp : ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y0.2 + v.2)‖ ≤ Φ.amplitude / 2 := by
      have := κ.amplitude_le
      linarith
    have hstate : ‖(fastCoefficientPoint (fastChartData A) y0.2 + v.2).2.2.1‖ < Φ.stateRadius := by
      have := κ.state_le
      linarith
    -- the cutoff difference at this point
    have hbdS := hbd (fastCutoff κ.cutoff p) (fastCutoff κ.cutoff p') (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
      (fastNB_cutoff_mono κ.cutoff_pos.le hpp')
      ((fastPoleRatio g (fastExtension D)).value (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2))
      (fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2).1 .shift trivial)
      (fastLDValue g (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2).1)
      (fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2).1 .charge trivial)
      (fastCoefficientPoint (fastChartData A) y0.2 + v.2) δ' hδ'pos hδ'le1 hdomC hmargC hdisc1 hamp hstate hDv hLD hq
    -- the shift of the damping argument, and the comparison of the constants
    have hA : (1 + ‖(fastPoleRatio g (fastExtension D)).value
          (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2)‖ + δ'⁻¹) ^ P0 ≤ (1 + ‖c0‖ + 1 + δ'⁻¹) ^ P0 :=
      pow_le_pow_left₀ (add_nonneg (add_nonneg zero_le_one (norm_nonneg _)) (inv_nonneg.mpr hδ'pos.le))
        (by linarith [hc1]) P0
    have h3 := fastNB_shift_slot_norm g (fastOmega S : ℝ) ν (fastOmega_pos S) v.1 hωv Y
    have hB : ‖fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1 Y, y0.2).1 .shift trivial‖ ^
        (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) ≤
        2 ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) *
          ‖Y (fastSlotEquiv g ⟨.shift, trivial⟩)‖ ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h3 _
    unfold fastValueShift fastBaseValueAt
    simp only [dif_pos hnat, Bool.false_eq_true, ↓reduceIte]
    refine le_trans hbdS ?_
    calc _ ≤ K0 * (1 + ‖c0‖ + 1 + δ'⁻¹) ^ P0 *
          (2 ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) *
            ‖Y (fastSlotEquiv g ⟨.shift, trivial⟩)‖ ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA hK0) hB (pow_nonneg (norm_nonneg _) _)
            (mul_nonneg hK0 (pow_nonneg (add_nonneg (add_nonneg (add_nonneg zero_le_one (norm_nonneg _))
              zero_le_one) (inv_nonneg.mpr hδ'pos.le)) _))
      _ = K0 * (1 + ‖c0‖ + 1 + δ'⁻¹) ^ P0 * 2 ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) *
          ‖Y (fastSlotEquiv g ⟨.shift, trivial⟩)‖ ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) := by
          ring
  -- the word jets: the difference of the two values is a jet of the difference of the shifted values
  obtain ⟨K₀, hK₀, hjet⟩ := fastNB_norm_mixedOutputJet_le C aword
  refine ⟨K₀ * (K0 * (1 + ‖c0‖ + 1 + δ'⁻¹) ^ P0 * 2 ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1)) /
      r ^ aword.length, r, div_nonneg (mul_nonneg hK₀ hK1) (pow_nonneg hr.le _), hr, ?_⟩
  intro Y hY
  have hdY : dist Y y0.1 ≤ r := (dist_pi_le_iff hr.le).2 fun i => by rw [dist_eq_norm]; exact hY i
  have hroom_pt : ∀ (ε : ℝ), 0 < ε → dist Y y0.1 < ε → (Y, y0.2) ∈ Metric.ball y0 ε := by
    intro ε hε hd
    show dist (Y, y0.2) (y0.1, y0.2) < ε
    rw [Prod.dist_eq, dist_self]
    exact max_lt hd hε
  refine ⟨hball2 (hroom_pt ε2 hε2 (by linarith)), hball3 (hroom_pt ε3 hε3 (by linarith)), ?_⟩
  -- analyticity in the shift on the ball, for both bins
  have hanaP : AnalyticOnNhd ℂ (fun v => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (Y, y0.2) v)
      (Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) r) := by
    intro v hv
    have hvr : ‖v‖ < r := by simpa [mem_ball_zero_iff] using hv
    have hmemv : ((Y, y0.2), v) ∈ Metric.ball ((y0.1, y0.2), (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) ε1 := by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, dist_self, dist_zero_right]
      exact max_lt (max_lt (by linarith [hdY]) hε1)
        (by linarith)
    exact AnalyticAt.comp (x := v) (f := fun v' => ((Y, y0.2), v')) (hSan ((Y, y0.2), v) (hball hmemv).1)
      (analyticAt_const.prod analyticAt_id)
  have hanaP' : AnalyticOnNhd ℂ (fun v => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p' (Y, y0.2) v)
      (Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) r) := by
    intro v hv
    have hvr : ‖v‖ < r := by simpa [mem_ball_zero_iff] using hv
    have hmemv : ((Y, y0.2), v) ∈ Metric.ball ((y0.1, y0.2), (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) ε1 := by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, dist_self, dist_zero_right]
      exact max_lt (max_lt (by linarith [hdY]) hε1)
        (by linarith)
    exact AnalyticAt.comp (x := v) (f := fun v' => ((Y, y0.2), v')) (hSan' ((Y, y0.2), v) (hball hmemv).2)
      (analyticAt_const.prod analyticAt_id)
  -- the jet of the difference
  have hid := fastNB_mixedOutputJet_sub_apply (C := C) Metric.isOpen_ball hanaP hanaP' aword 0
    (Metric.mem_ball_self hr)
  have hV : fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p (Y, y0.2) -
      fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p' (Y, y0.2) =
      mixedOutputJet C (fun v => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (Y, y0.2) v -
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p' (Y, y0.2) v) aword 0 := by
    unfold fastValue
    exact hid.symm
  rw [hV]
  have hG : AnalyticOnNhd ℂ (fun v => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (Y, y0.2) v -
      fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p' (Y, y0.2) v)
      (Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) r) :=
    fun v hv => (hanaP v hv).sub (hanaP' v hv)
  have hbnd : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) r,
      ‖fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (Y, y0.2) v -
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p' (Y, y0.2) v‖ ≤
        K0 * (1 + ‖c0‖ + 1 + δ'⁻¹) ^ P0 * 2 ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) *
          ‖Y (fastSlotEquiv g ⟨.shift, trivial⟩)‖ ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) := by
    intro v hv
    exact hpoint Y hdY v (by simpa [mem_ball_zero_iff] using hv)
  have hb := hjet _ r _ hr hG hbnd
  calc _ ≤ K₀ * (K0 * (1 + ‖c0‖ + 1 + δ'⁻¹) ^ P0 * 2 ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) *
          ‖Y (fastSlotEquiv g ⟨.shift, trivial⟩)‖ ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1)) /
          r ^ aword.length := hb
    _ = K₀ * (K0 * (1 + ‖c0‖ + 1 + δ'⁻¹) ^ P0 * 2 ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1)) /
          r ^ aword.length * ‖Y (fastSlotEquiv g ⟨.shift, trivial⟩)‖ ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) := by
          ring

/- Proof sketch. Source: `08-mixed.tex:1032–1035` (every fixed `D` degree uses only bounded output left and input right
charges, independent of the growing cutoff), `:1158–1163` (if `n < k`, `D` and `LD` are dispersed first; every fixed
coefficient then has bounded charges and no numerical cutoff). Non-natural `ν`: both values vanish
(`fastValue_zero_of_not_natural`, as in FastStageClose.lean), so both extractions are `0`. Natural `ν = r`:
(1) The shift slot `t_D := fastSlotEquiv g ⟨.shift, trivial⟩` is early at `j`: its exponent `ω • clockRow 0`
(`fastSlotExponent`) vanishes before `g.leadingNode 0` (`g.leading_before 0`) and is positive there (`g.leading_pos 0`),
so its first index is `g.leadingNode 0 < j`. Likewise the summand slots of `L·D` (`shiftNode`, `shiftOrdinary`).
(2) Matched multi-indices are bounded: the early exponents are triangular with positive first entries
(`exponent_positive`), so solving `Matches j α β` index by index from the first one bounds every `β t` by a constant
`s(α)`. Check this first; if some early slot breaks it, return.
(3) Choose `p₀` with `⌊fastCutoff κ.cutoff p₀ / ω⌋₊ ≥ s(α) + 2`; `fastCutoff` is monotone in `p`. For `p₀ ≤ p ≤ p'`
and `x` in both extraction domains, `pointAt j x` lies in both stage-false rooms, which are open; on a small polydisc
`U` about it in the early directions (shift slot included) the two rooms still hold and the shifted values of the word
jets are defined. By `fastChargeTerm_cutoff_tail` (FastChargeCutoffTail.lean; the chart of cutoff `N_p` against the
chart of cutoff `N_{p'}`, margin from the room's pole-free conditions near the point: the imbalances lie in `ω ℤ`,
`mixedChartImbalance_mem_omega`, so the margin at a regular point is positive), the difference of the two base values,
and with Cauchy in the clock shift of its word jets, is at most `K' ‖D‖^{s(α) + 1}` on `U`.
(4) An analytic function on a polydisc bounded by `K' ‖D‖^{e}` has zero Taylor coefficients of `D`-order `< e`
(Cauchy in `D` on circles of radius `→ 0`, the other variables fixed). So
`smallTaylorCoeff (value_p - value_{p'}) (pointAt j x) β = 0` for every matched `β`, and the two finsums of
`extract` (FlagPresentation.lean:103–107) agree term by term. The private lemma `fastValue_zero_of_not_natural`
(Weighted/Pending/FastStageClose.lean) may be copied into this file. -/
/-- Before the bin transition, on the bands after the leading node of the other clock, neighbouring bins from a bin
depending on the label on give the same extraction at every point of both extraction domains.
Source: `08-mixed.tex:1032–1035,1158–1163`. -/
theorem fastPreChart_extract_eq_of_shift_early (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (aword : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m) (α : Space j.val) (hlead : g.leadingNode 0 < j) :
    ∃ p₀ : ℤ, ∀ p p' : ℤ, p₀ ≤ p → p ≤ p' → ∀ x : ComplexSpace (n + k),
      x ∈ ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
          (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
          (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
          (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
          (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
            (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false
              p))).extractDomain j.val →
      x ∈ ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
          (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p')
          (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p')
          (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p')
          (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p')
            (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false
              p'))).extractDomain j.val →
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
          (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
          (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
          (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
          (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
            (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false
              p))).extract j.val (LT.lt.le j.isLt) α x =
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
          (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p')
          (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p')
          (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p')
          (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p')
            (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false
              p'))).extract j.val (LT.lt.le j.isLt) α x := by
  by_cases hnat : ∃ r : ℕ, (r : ℝ) = ν
  · obtain ⟨s, hs⟩ := fastNB_matched_le (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν)
      (LT.lt.le j.isLt) α (fastSlotEquiv g ⟨.shift, trivial⟩)
    obtain ⟨p₀, hp₀⟩ := fastNB_cutoff_ge κ.cutoff (fastOmega S : ℝ) κ.cutoff_pos (fastOmega_pos S) s
    refine ⟨p₀, fun p p' hp hpp' x hx hx' => ?_⟩
    have hy0 : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x ∈
        fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p := hx.2
    have hy0' : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x ∈
        fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p' := hx'.2
    have hD0 : ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x).1
        (fastSlotEquiv g ⟨.shift, trivial⟩) = 0 := by
      have hE := fastNB_shift_early g j.val (Fin.lt_iff_val_lt_val.mp hlead) ν hν
      simp [FlagPresentation.pointAt, hE]
    obtain ⟨K, R, hK, hR, hbd⟩ := fastNB_value_diff_bound g Φ κ aword h ν hnat hν p p' hpp' _ hy0 hy0' hD0
    have han_p : AnalyticOnNhd ℂ (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p) :=
      AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
    have han_p' : AnalyticOnNhd ℂ (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p')
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p') :=
      AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p')
        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p')
    have hfp : AnalyticAt ℂ (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x) :=
      han_p _ hy0
    have hfp' : AnalyticAt ℂ (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p')
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x) :=
      han_p' _ hy0'
    have hterm : ∀ β : Fin (Fintype.card (FastSlotIndex g)) → ℕ,
        (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Matches j.val (LT.lt.le j.isLt) α β →
        smallTaylorCoeff (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x) β =
          smallTaylorCoeff (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p')
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x) β := by
      intro β hβ
      have hβe : β (fastSlotEquiv g ⟨.shift, trivial⟩) <
          ⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1 := by
        have h1 := hs β hβ
        have h2 := hp₀ p hp
        omega
      have hW := fastNB_smallTaylor_eq_zero
        (fun z => fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p z -
          fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p' z)
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p ∩
          fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p')
        (IsOpen.inter
          (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
          (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p'))
        (fun z hz => (han_p z hz.1).sub (han_p' z hz.2))
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x) ⟨hy0, hy0'⟩
        (fastSlotEquiv g ⟨.shift, trivial⟩)
        (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) hR hK
        (fun Y hY => ⟨(hbd Y hY).1, (hbd Y hY).2.1⟩)
        (fun Y hY => by rw [hD0, sub_zero]; exact (hbd Y hY).2.2) β hβe
      rw [fastNB_smallTaylor_sub hfp hfp' β] at hW
      exact sub_eq_zero.mp hW
    exact fastNB_extract_eq (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν) _ _ _ _ _ _ _ _
      j.val (LT.lt.le j.isLt) α x hterm
  · refine ⟨0, fun p p' _ _ x _ _ => ?_⟩
    have hv : ∀ q : ℤ, fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false q =
        fun _ => (0 : ℂ) :=
      fun q => funext (fastNB_fastValue_zero g Φ κ aword ν hnat false q)
    exact fastNB_extract_eq (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν) _ _ _ _ _ _ _ _
      j.val (LT.lt.le j.isLt) α x (fun β _ => by
        rw [hv p, hv p'])

end Hilbert16.MixedLayers
