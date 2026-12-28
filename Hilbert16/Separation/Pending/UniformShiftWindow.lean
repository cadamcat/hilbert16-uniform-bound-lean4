import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.ProxyCutFrontierCommon
import Hilbert16.Separation.Pending.ProxyRegularOfReady
import Hilbert16.Separation.ShiftedCopies
import Hilbert16.Separation.UniformFamilies
/-!
# A common shift window for the left columns of a uniform prefix family

The left columns of the family-level coupling of a uniform prefix family are placed on a copy with
every working anchor moved by one common shift `ρ` and one backstep `Bk`. All starts, readiness,
barrier and frontier conditions of the columns hold from `w_q + ρ − Bk` on for one `ρ`: thresholds
over the family's expressions are ready there (the clock-free part by the forward thresholds on late
members, the clock part because the path anchor lies at or before the working anchor, the finitely
many early members one by one), and the narrowings start a bounded distance after the anchors.
Source: 03-separation.tex:106–112,443–499,799–817,1243–1256,1380–1392.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem uniform_threshold_ready_after_anchor
    {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    (forward : A.UniformClockFreeThresholds)
    (clock_split : ∀ e ∈ A.threshold.comparisons,
      e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor)
    (H : RateThreshold m) (hgate : familyGate A H) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ q u, (A.test q).workingAnchor + s ≤ u →
      H.Ready (A.test q).path u := by
  classical
  let Hcf : RateThreshold m := ⟨H.comparisons.filter fun e => e.1.ClockFree⟩
  have hcfClockFree : Hcf.ClockFree := by
    intro e he
    change e ∈ H.comparisons.filter (fun e => e.1.ClockFree) at he
    exact of_decide_eq_true (List.mem_filter.mp he).2
  have hcfGate : ∀ e ∈ Hcf.comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    change e ∈ H.comparisons.filter (fun e => e.1.ClockFree) at he
    exact hgate e (List.mem_filter.mp he).1
  obtain ⟨N, hN⟩ := forward Hcf hcfClockFree hcfGate (R.backstep + 1) le_rfl
  have hsingle : ∀ q : ℕ, ∃ T : ℝ, ∀ u : ℝ, T ≤ u → H.Ready (A.test q).path u := by
    intro q
    have hready : ∀ᶠ u : ℝ in atTop, H.Ready (A.test q).path u := by
      change ∀ᶠ u : ℝ in atTop, ∀ e ∈ H.comparisons,
        e.2 ≤ e.1.eval (A.test q).path u
      apply (eventually_all_finite (List.finite_toSet H.comparisons)).mpr
      intro e he
      obtain ⟨t, ht, hexpr⟩ := hgate e he
      have hb := (A.comparisons_diverge q t ht).eventually (eventually_ge_atTop e.2)
      rwa [← hexpr] at hb
    exact Filter.eventually_atTop.1 hready
  choose T hT using hsingle
  -- only the anchor-clock comparisons cost a length; the clock-free ones are paid by the forward readiness
  let clocks : List (RateExpression m × ℝ) :=
    H.comparisons.filter fun e => decide (e.1 = RateExpression.sinceAnchor)
  let clockCost : ℝ :=
    ∑ e ∈ clocks.toFinset, max 0 e.2
  let earlyCost : ℝ :=
    ∑ q ∈ Finset.range N, max 0 (T q + A.anchorFloor)
  let s : ℝ := 1 + clockCost + earlyCost
  have hclockCost_nonneg : 0 ≤ clockCost := by
    dsimp only [clockCost]
    exact Finset.sum_nonneg fun e _ => le_max_left 0 _
  have hearlyCost_nonneg : 0 ≤ earlyCost := by
    dsimp only [earlyCost]
    exact Finset.sum_nonneg fun q _ => le_max_left 0 _
  have hs_one : 1 ≤ s := by
    dsimp only [s]
    linarith
  have hclockBound : ∀ e, e ∈ H.comparisons → e.1 = RateExpression.sinceAnchor → e.2 ≤ s := by
    intro e he hc
    have he' : e ∈ clocks.toFinset := by simp [clocks, he, hc]
    have hsum := Finset.single_le_sum
      (f := fun x => max 0 x.2)
      (fun x _ => le_max_left 0 _) he'
    have hterm : e.2 ≤ max 0 e.2 :=
      le_max_right 0 _
    dsimp only [s, clockCost, earlyCost]
    linarith [hclockCost_nonneg, hearlyCost_nonneg]
  refine ⟨s, ?_, ?_⟩
  · dsimp only [s]
    linarith
  · intro q u hu
    by_cases hq : q < N
    · have hmem : q ∈ Finset.range N := Finset.mem_range.mpr hq
      have hsum := Finset.single_le_sum
        (f := fun r => max 0 (T r + A.anchorFloor))
        (fun r _ => le_max_left 0 _) hmem
      have hterm : T q + A.anchorFloor ≤ max 0 (T q + A.anchorFloor) := le_max_right 0 _
      have hTq : T q ≤ (A.test q).workingAnchor + s := by
        have hanchor : -A.anchorFloor ≤ (A.test q).workingAnchor := by
          have hfloor := A.anchor_floor q
          have htune := (A.test q).working_anchor_after_tuning
          linarith
        dsimp only [s, earlyCost, clockCost]
        linarith [hterm, hsum, hclockCost_nonneg, hanchor]
      exact hT q u (hTq.trans hu)
    · have hNq : N ≤ q := Nat.le_of_not_lt hq
      have hforward_ready := hN q hNq u (by
        have hanchor := hu
        have hs := hs_one
        have hback := R.backstep_nonnegative
        linarith)
      intro e he
      obtain ⟨t, ht, hexpr⟩ := hgate e he
      rcases clock_split t ht with hfree | hclock
      · have hefree : e.1.ClockFree := by rw [hexpr]; exact hfree
        exact hforward_ready e (by
          change e ∈ H.comparisons.filter (fun e => e.1.ClockFree)
          exact List.mem_filter.mpr ⟨he, by simpa using hefree⟩)
      · have heq : e.1 = RateExpression.sinceAnchor := hexpr.trans hclock
        have heval : e.1.eval (A.test q).path u = u - (A.test q).path.anchor := by
          rw [heq]
          rfl
        rw [heval]
        have hmargin := hclockBound e he heq
        have hanchor := (A.test q).working_anchor_after_tuning
        linarith

/-- One common shift window for the left columns of the family-level coupling of a uniform prefix
family, given a bound of the narrowing starts after the working anchors.
Source: 03-separation.tex:106–112,443–499,799–817,1243–1256,1380–1392. -/
theorem exists_uniform_shift_window {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (B₀ : CoupledProxyFamily P.coupling.coupled)
    (g₀ : CoupledProxyGrowth P.coupling.coupled B₀)
    (hnarrow : ∃ K T : ℝ, ∀ q,
      (B₀.narrowing q).geometry.commonStart ≤ max ((P.source.family.test q).workingAnchor + K) T) :
    ∃ Bk ρ : ℝ, CoupledShiftWindow P.coupling.coupled B₀ g₀ Bk ρ := by
  classical
  let A := P.source.family
  let R := P.request
  obtain ⟨K₁, T₁, hK₁⟩ := hnarrow
  -- the far position is absorbed through the anchor floor of the family
  let K : ℝ := |K₁| + |T₁| + |A.anchorFloor|
  have hK : ∀ q, (B₀.narrowing q).geometry.commonStart ≤ (A.test q).workingAnchor + K := by
    intro q
    have hfloor := A.anchor_floor q
    have hwork := (A.test q).working_anchor_after_tuning
    refine (hK₁ q).trans (max_le ?_ ?_)
    · show _ ≤ (A.test q).workingAnchor + (|K₁| + |T₁| + |A.anchorFloor|)
      linarith [le_abs_self K₁, abs_nonneg T₁, abs_nonneg A.anchorFloor]
    · show _ ≤ (A.test q).workingAnchor + (|K₁| + |T₁| + |A.anchorFloor|)
      linarith [le_abs_self T₁, abs_nonneg K₁, le_abs_self A.anchorFloor]
  obtain ⟨sGrowth, hsGrowth, hGrowthReady⟩ :=
    uniform_threshold_ready_after_anchor A P.source.forward P.source.clock_split
      g₀.far.threshold g₀.far.expressions
  obtain ⟨farRegular, hbarrierRegular⟩ := proxy_barrier_regular_of_ready B₀
  obtain ⟨sRegular, hsRegular, hRegularReady⟩ :=
    uniform_threshold_ready_after_anchor A P.source.forward P.source.clock_split
      farRegular.threshold farRegular.expressions
  obtain ⟨T, hfrontier⟩ := proxy_cut_frontier_clean_common B₀
  let s : ℝ := max sGrowth sRegular
  let Bk : ℝ := max R.backstep
    (R.safeIntervalLength + D.uniform_forward_anchors.rateConstant * Real.log 4 + 1)
  let ρ : ℝ := Bk + |s| + |T| + |K| + |P.source.controls.start| +
    |A.anchorFloor| + |g₀.backstep| + |R.backstep| + 10
  have hbackstep_nonneg : 0 ≤ R.backstep := R.backstep_nonnegative
  have hBk_backstep : R.backstep ≤ Bk := le_max_left _ _
  have hBk_shift : Bk ≤ ρ := by
    dsimp only [ρ]
    linarith [abs_nonneg s, abs_nonneg T, abs_nonneg K,
      abs_nonneg P.source.controls.start, abs_nonneg A.anchorFloor,
      abs_nonneg g₀.backstep, abs_nonneg R.backstep]
  have hs_abs : s ≤ |s| := le_abs_self _
  have hT_abs : T ≤ |T| := le_abs_self _
  have hK_abs : K ≤ |K| := le_abs_self _
  have hstart_abs : P.source.controls.start ≤ |P.source.controls.start| := le_abs_self _
  have hfloor_abs : A.anchorFloor ≤ |A.anchorFloor| := le_abs_self _
  have hgrowth_abs : g₀.backstep ≤ |g₀.backstep| := le_abs_self _
  have hρ_ready : Bk + s + 1 ≤ ρ := by
    dsimp only [ρ]
    linarith [hs_abs, abs_nonneg T, abs_nonneg K,
      abs_nonneg P.source.controls.start, abs_nonneg A.anchorFloor,
      abs_nonneg g₀.backstep, abs_nonneg R.backstep]
  have hρ_growth_path : Bk - R.backstep + g₀.backstep ≤ ρ := by
    dsimp only [ρ]
    linarith [hgrowth_abs, hbackstep_nonneg, abs_nonneg s, abs_nonneg T,
      abs_nonneg K, abs_nonneg P.source.controls.start, abs_nonneg A.anchorFloor,
      abs_nonneg R.backstep]
  have hρ_growth_fixed : Bk + P.source.controls.start + A.anchorFloor +
      g₀.backstep ≤ ρ := by
    dsimp only [ρ]
    linarith [hgrowth_abs, hstart_abs, hfloor_abs, abs_nonneg s, abs_nonneg T,
      abs_nonneg K, abs_nonneg R.backstep]
  have hρ_frontier : T + Bk + A.anchorFloor ≤ ρ := by
    dsimp only [ρ]
    linarith [hT_abs, hfloor_abs, abs_nonneg s, abs_nonneg K,
      abs_nonneg P.source.controls.start, abs_nonneg g₀.backstep, abs_nonneg R.backstep]
  have hρ_narrowing : K + Bk + 1 ≤ ρ := by
    dsimp only [ρ]
    linarith [hK_abs, abs_nonneg s, abs_nonneg T, abs_nonneg P.source.controls.start,
      abs_nonneg A.anchorFloor, abs_nonneg g₀.backstep, abs_nonneg R.backstep]
  have hwidth : ∃ c : ℕ → ℝ, (∀ q, 0 < c q) ∧
      (∀ q (u : ℝ), (A.test q).geometry.commonStart < u →
        (A.test q).path.referenceLog p u ≤ c q * (A.test q).path.rate p u) ∧
      ∀ q, R.safeIntervalLength + c q * Real.log 4 + 1 ≤ Bk :=
    ⟨fun _ => D.uniform_forward_anchors.rateConstant,
      fun _ => D.uniform_forward_anchors.rateConstant_positive,
      fun q u hu => P.source.rate q p u hu, fun _ => le_max_right _ _⟩
  have hcommon_bound (q : ℕ) : (A.test q).geometry.commonStart ≤
      max ((A.test q).workingAnchor - R.backstep) P.source.controls.start := by
    rw [(A.test q).geometry_backstep]
    exact le_max_left _ _
  have hworking_floor (q : ℕ) : -A.anchorFloor ≤ (A.test q).workingAnchor := by
    have hanchor := A.anchor_floor q
    have htune := (A.test q).working_anchor_after_tuning
    linarith
  have hwindow_ready_start (q : ℕ) :
      (A.test q).workingAnchor + s ≤
        (A.test q).workingAnchor + ρ - Bk - 1 := by
    have h := hρ_ready
    linarith
  have hwindow_growth_start (q : ℕ) :
      (A.test q).geometry.commonStart + g₀.backstep ≤
        (A.test q).workingAnchor + ρ - Bk := by
    have hmax : max ((A.test q).workingAnchor - R.backstep) P.source.controls.start ≤
        (A.test q).workingAnchor + ρ - Bk - g₀.backstep := max_le (by
          have h := hρ_growth_path
          linarith) (by
          have hw := hworking_floor q
          have h := hρ_growth_fixed
          linarith)
    calc
      (A.test q).geometry.commonStart + g₀.backstep ≤
          max ((A.test q).workingAnchor - R.backstep) P.source.controls.start + g₀.backstep :=
        add_le_add (hcommon_bound q) le_rfl
      _ ≤ (A.test q).workingAnchor + ρ - Bk := by linarith
  refine ⟨Bk, ρ, {
    backstep_le := hBk_backstep
    width := hwidth
    shift_le := hBk_shift
    ordinary_start := ?_
    path_start := ?_
    room_start := ?_
    narrowing_start := ?_
    growth_start := hwindow_growth_start
    ready := ?_
    regular := ?_
    frontier_clean := ?_
  }⟩
  · intro q
    have hstart := (A.test q).backstep_room
    have hwindow : (A.test q).workingAnchor - R.backstep ≤
        (A.test q).workingAnchor + ρ - Bk := by
      have h := hBk_shift
      linarith [hbackstep_nonneg]
    exact hstart.trans hwindow
  · intro q
    have hstart := (A.test q).path_backstep
    have hwindow : (A.test q).workingAnchor - R.backstep ≤
        (A.test q).workingAnchor + ρ - Bk := by
      have h := hBk_shift
      linarith [hbackstep_nonneg]
    exact hstart.trans hwindow
  · intro q sign j
    rw [(A.test q).geometry.common_start]
    exact (A.test q).commonStart_lt_workingAnchor.trans_le (by linarith [hBk_shift])
  · intro q
    have hn := hK q
    have hmargin : K < ρ - Bk := by linarith [hρ_narrowing]
    linarith
  · intro q u hu
    have hreadyGrowth : (A.test q).workingAnchor + sGrowth ≤ u := by
      have hle : sGrowth ≤ s := le_max_left _ _
      have hstart := hwindow_ready_start q
      linarith
    exact hGrowthReady q u hreadyGrowth
  · intro q L hL
    apply hbarrierRegular q L
    intro u hu
    have hreadyRegular : (A.test q).workingAnchor + sRegular ≤ u := by
      have hle : sRegular ≤ s := le_max_right _ _
      have hstart := hwindow_ready_start q
      linarith
    exact hRegularReady q u hreadyRegular
  · intro q col hleftcol z hz
    have hTleft : T ≤ (A.test q).workingAnchor + ρ - Bk := by
      have hw := hworking_floor q
      have hr := hρ_frontier
      linarith
    have hNarrowleft : (B₀.narrowing q).geometry.commonStart + 1 ≤
        (A.test q).workingAnchor + ρ - Bk := by
      have hn := hK q
      have hr := hρ_narrowing
      linarith
    apply hfrontier q col
    · exact hTleft.trans hleftcol
    · exact hNarrowleft.trans hleftcol
    · exact hz

end Hilbert16.Separation
