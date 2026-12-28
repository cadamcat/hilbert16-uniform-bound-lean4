import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PreparedMarkedExceptional
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.OwningSymbols.ColumnPoints
/-! # The column bounds already paid by ordinary growth

The fringe estimate has no exceptional term. In a band where that term
is at most the owning scale, the ordinary estimate also suffices at the
safe column. Thus only a band following an uncapped free node can need
the separate trial far out.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.ScaleLoss

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The ordinary growth pays a column in each fringe and each band
whose exceptional cost fits its owning scale. -/
theorem column_growth_of_ordinary {H : RateThreshold m} {K : ℝ} (K0 : 0 ≤ K)
    (bounds : PacketLabelGrowthAt A E R H K) {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (below : z ∈ ((A.test i).geometry.room sign j).belowSide) (window : (A.test i).InWindow H z.re)
    (paid : z ∈ ((A.test i).geometry.room sign j).fringe ∨
      (A.test i).path.enteringExceptional j ≤ (((A.test i).geometry.determination sign j).scale j z).re) :
    ColumnGrowthAtBand (E i) (2 * K) sign j z := by
  let scale := (((A.test i).geometry.determination sign j).scale j z).re
  have one : K * scale ≤ 2 * K * scale := by
    have nonnegative : 0 ≤ K * scale := mul_nonneg K0 ((A.test i).geometry.scale_re_positive le_rfl below.1).le
    linarith
  rcases paid with fringe | exceptional
  · exact ⟨fun α w hw demand _ => (bounds.side_growth i sign j α w hw z ⟨fringe, window⟩ demand).trans one,
      fun α l asked w hw demand _ => (bounds.background_raw_side i sign j α l asked w hw z fringe window demand).trans one⟩
  · have two : K * scale + K * (A.test i).path.enteringExceptional j ≤ 2 * K * scale := by
      have h := mul_le_mul_of_nonneg_left exceptional K0
      change K * (A.test i).path.enteringExceptional j ≤ K * scale at h
      linarith
    exact ⟨fun α w hw demand _ => (bounds.raw_growth i sign j α w hw z ⟨⟨below, window⟩, demand⟩).trans two,
      fun α l asked w hw demand _ => (bounds.background_raw_growth i sign j α l asked w hw z below window demand).trans two⟩

/-- If the exceptional cost exceeds the owning scale, a large-scale
point has a genuine uncapped entering predecessor. -/
theorem free_predecessor_of_expensive_column
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep))
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (large : 1 ≤ (((A.test i).geometry.determination sign j).scale j z).re)
    (expensive : (((A.test i).geometry.determination sign j).scale j z).re < (A.test i).path.enteringExceptional j) :
    ∃ hj : 0 < j.val, (⟨j.val - 1, by omega⟩ : Fin m) ∈ range F.freeNode ∧
      ∃ x, (A.test i).path.uncappedAnchor ⟨j.val - 1, by omega⟩ = some x := by
  have positive : 0 < j.val := by
    by_contra absent
    rw [FreePath.enteringExceptional, dif_neg absent] at expensive
    linarith
  obtain ⟨_, _, _, _, _, _, marks, _⟩ := explicit i
  have uncapped : ∃ x, (A.test i).path.uncappedAnchor ⟨j.val - 1, by omega⟩ = some x := by
    cases h : (A.test i).path.uncappedAnchor ⟨j.val - 1, by omega⟩ with
    | none =>
      rw [FreePath.enteringExceptional, dif_pos positive, FreePath.exceptional, h] at expensive
      exact False.elim ((not_lt_of_ge large) expensive)
    | some x => exact ⟨x, rfl⟩
  refine ⟨positive, ?_, uncapped⟩
  by_contra dependent
  obtain ⟨x, hx⟩ := uncapped
  rw [marks _ dependent] at hx
  cases hx

open Hilbert16.OwningSymbols in
/-- Once the ordinary growth is paid, only the below-fringe points where
the exceptional cost exceeds the scale require a separate column read. -/
theorem safeColumns_of_expensive_reads {H H₀ : RateThreshold m} {K K₀ : ℝ} (K0 : 0 ≤ K)
    (bounds : PacketLabelGrowthAt A E R H₀ K)
    (common : CommonFar A H) (common₀ : CommonFar A H₀)
    (coverage : ∀ i (z : ℂ), (A.test i).InWindow H z.re → (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z)
    (times : ι → Set ℝ)
    (quiet : ∀ i u, u ∈ times i → ∀ sign j z,
      z ∈ ((A.test i).geometry.room sign j).belowSide → (A.test i).InWindow H z.re → ColumnPoint (A.test i) u sign j z →
      z ∉ ((A.test i).geometry.room sign j).fringe →
      (((A.test i).geometry.determination sign j).scale j z).re < (A.test i).path.enteringExceptional j →
      ColumnGrowthAtBand (E i) K₀ sign j z) :
    let H' : RateThreshold m := ⟨H.comparisons ++ H₀.comparisons⟩
    CommonFar A H' ∧ ∀ i u, u ∈ times i → SafeColumn (E i) H' (max (2 * K) K₀) u := by
  classical
  let H' : RateThreshold m := ⟨H.comparisons ++ H₀.comparisons⟩
  have split {i : ι} {t : ℝ} (h : (A.test i).InWindow H' t) : (A.test i).InWindow H t ∧ (A.test i).InWindow H₀ t := by
    obtain ⟨first, second⟩ := (RateThreshold.ready_append H H₀).mp h.2
    exact ⟨⟨h.1, first⟩, h.1, second⟩
  have band (i : ι) (u : ℝ) (chosen : u ∈ times i) (sign : Bool) (j : Fin m) (z : ℂ)
      (below : z ∈ ((A.test i).geometry.room sign j).belowSide) (ready : (A.test i).InWindow H' z.re)
      (at' : ColumnPoint (A.test i) u sign j z) : ColumnGrowthAtBand (E i) (max (2 * K) K₀) sign j z := by
    have nonnegative := ((A.test i).geometry.scale_re_positive le_rfl below.1).le
    have raise {L : ℝ} (growth : ColumnGrowthAtBand (E i) L sign j z) (le : L ≤ max (2 * K) K₀) :
        ColumnGrowthAtBand (E i) (max (2 * K) K₀) sign j z :=
      ⟨fun α w hwnd used dom => (growth.raw α w hwnd used dom).trans (mul_le_mul_of_nonneg_right le nonnegative),
        fun α l asked w hwnd used dom =>
          (growth.background α l asked w hwnd used dom).trans (mul_le_mul_of_nonneg_right le nonnegative)⟩
    by_cases ordinary : z ∈ ((A.test i).geometry.room sign j).fringe ∨
        (A.test i).path.enteringExceptional j ≤ (((A.test i).geometry.determination sign j).scale j z).re
    · exact raise (column_growth_of_ordinary K0 bounds below (split ready).2 ordinary) (le_max_left _ _)
    · exact raise (quiet i u chosen sign j z below (split ready).1 at' (fun h => ordinary (Or.inl h))
        (lt_of_not_ge (fun h => ordinary (Or.inr h)))) (le_max_right _ _)
  refine ⟨common.append common₀, fun i u chosen =>
    safeColumn_of_band_growth (fun z ready => coverage i z (split ready).1) (fun z ready same => ?_) ?_⟩
  · exact ⟨fun sign j α w hw below => (band i u chosen sign j z below ready (Or.inl same)).raw α w hw,
      fun sign j α l asked w hw below => (band i u chosen sign j z below ready (Or.inl same)).background α l asked w hw⟩
  · intro sign j pos z ready active collar short
    have next : j.val - 1 + 1 < m := by omega
    have below := fringe_below_next (A.test i) (j := ⟨j.val - 1, by omega⟩) next (collar_subset_fringe (A.test i) sign _ collar)
    have index : (⟨j.val - 1 + 1, next⟩ : Fin m) = j := Fin.ext (by simp; omega)
    rw [index] at below
    exact band i u chosen sign j z below ready (Or.inr ⟨pos, active, collar, short⟩)

#print axioms column_growth_of_ordinary
#print axioms free_predecessor_of_expensive_column
#print axioms safeColumns_of_expensive_reads

end Hilbert16.CleanRoom.Series
