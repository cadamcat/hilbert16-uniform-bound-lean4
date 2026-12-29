import Hilbert16.CleanRoom.Calculus.TerminalRatiosClock
import Hilbert16.CleanRoom.Calculus.AngularMeasuredSourceBaseline
import Hilbert16.CleanRoom.Calculus.AngularMeasuredLateCutoffClock
import Hilbert16.CleanRoom.Calculus.AngularMeasuredJoinBounded
import Hilbert16.CleanRoom.Calculus.AngularMeasuredEarlyCutoffClock
import Hilbert16.CleanRoom.Calculus.AngularMeasuredEqualCutoffClock
import Hilbert16.CleanRoom.Calculus.AngularMeasuredJoinCentral
/-! # The measured bounded-slope source ratios

A fixed numerical floor pays the critical sources. The other cutoffs
pay any fixed coefficient by increasing the readiness threshold. The
weighted cost retains the precision of the active source.
Source: 03-separation.tex:521–700,1335–1427.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The physical floor on sources of the immediately preceding seam. -/
def PrecedingJoinSourceFloor (G : CoupledFamily A E p ell) (r : ℝ) : Prop :=
  ∀ i sign (hp : 0 < p.val) q z, ((G.packet i sign).source q).value z ≠ 0 →
    ((G.packet i sign).source q).mechanism.joinIndex = some (previousLevel p hp) →
    r ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).costLower

/-- The gap gain multiplies the physical floor at older seams. -/
def JoinSourceFloorWithGain (G : CoupledFamily A E p ell) (r gain : ℝ) : Prop :=
  ∀ i sign (hp : 0 < p.val) q z, ((G.packet i sign).source q).value z ≠ 0 →
    ∀ j, j ≤ previousLevel p hp →
      ((G.packet i sign).source q).mechanism.joinIndex = some j →
      r ≤ (if j < previousLevel p hp then gain else 1) *
        (((G.packet i sign).source q).precision * ((G.packet i sign).source q).costLower)

/-- An older seam can pay its own loss with a common tail gain. -/
theorem PrecedingJoinSourceFloor.withGain {r gain : ℝ}
    (paid : PrecedingJoinSourceFloor G r) (gains : r ≤ gain * G.sourcePrecision ^ 2)
    (gain0 : 0 ≤ gain) : JoinSourceFloorWithGain G r gain := by
  intro i sign hp q z active j earlier jIndex
  rcases earlier.lt_or_eq with before | here
  · rw [if_pos before]
    apply gains.trans
    apply mul_le_mul_of_nonneg_left _ gain0
    rw [pow_two]
    exact mul_le_mul (G.source_precision i sign q) (G.source_cost i sign q)
      G.sourcePrecision_positive.le
      (G.sourcePrecision_positive.le.trans (G.source_precision i sign q))
  · subst j
    rw [if_neg (lt_irrefl _), one_mul]
    exact paid i sign hp q z active jIndex

private theorem measured_cost_of_far_ratio (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} {q : Fin (G.packet i sign).sourceCount} {z : ℂ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (active : ((G.packet i sign).source q).value z ≠ 0) {x : ℝ}
    (bound : (1 / G.sourcePrecision) * x ≤ ((G.packet i sign).source q).cost z) :
    x ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).cost z := by
  have hcost := proxy_source_cost_positive B hz active
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ G.sourcePrecision_positive] at bound
  rw [mul_comm (((G.packet i sign).source q).cost z) G.sourcePrecision] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (G.source_precision i sign q) hcost.le)

/-- The measured ratio on the bounded-slope fringe, with a floor only on gluing sources. -/
theorem exists_bounded_slope_source_ratio_measured_clockWithin_withOlderGain (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (far : CoupledFarThreshold G)
    {v : ℝ} (farClock : ClockValuesAtMost far.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v)
    (controlClock : ClockValuesAtMost Q.far.threshold v)
    (e : ℝ) (he : 0 < e) (heps : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j)
    {d older : ℝ} (hd : 0 < d) (older0 : 0 < older)
    (gain : ∀ i (j r : Fin m) (u : ℝ), j < r → (A.test i).geometry.commonStart < u →
      (A.test i).path.referenceLog r u ≤ (A.test i).path.referenceLog j u →
      older ≤ Real.exp (((A.test i).path.referenceLog j u -
        (A.test i).path.referenceLog r u) / 2))
    (paid : JoinSourceFloorWithGain G d older) :
    ∀ ρ M : ℝ, 0 < ρ → 0 < M →
      ∃ H : CoupledFarThreshold G, ClockValuesAtMost H.threshold v ∧
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i sign (hp : 0 < p.val) a,
          a ∈ precedingFringeTargets B i sign hp → H.threshold.Ready (A.test i).path a.re →
          precedingSlope (A.test i).path p hp a.re ≤ M →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            (A.test i).geometry.commonStart + 1 ≤ z.re →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            boundedSlopeFactor d B.comparison ρ M (∑ j, Q.epsilon j) e *
              Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).precision * ((G.packet i sourceSign).source q).cost z := by
  intro ρ M hρ hM
  let multiplier (i : ι) (sign : Bool) (q : Fin (G.packet i sign).sourceCount) :=
    ((G.packet i sign).source q).precision
  let early := 1 / G.sourcePrecision
  have early0 : 0 < early := one_div_pos.mpr G.sourcePrecision_positive
  obtain ⟨H₁, clock₁, h₁, hjoin⟩ := exists_bounded_slope_ratio_join_baseline_of_window_absolute_withOlderFactor_clockWithin G Q B far farClock proxyClock controlClock older0 gain ρ M hρ hM
  obtain ⟨farc, fClock, _, hfringe⟩ := exists_proxy_fringe_comparisons_absolute_clockWithin Q B proxyClock controlClock
  obtain ⟨H₂, clock₂, _, hlt⟩ := exists_bounded_slope_ratio_cutoff_lt_of_window_arbitrary_clockWithin G Q B far farClock proxyClock controlClock early early0 ρ M hρ hM
  obtain ⟨H₃, clock₃, h₃, heq⟩ := exists_bounded_cutoff_eq_ratio_core_arbitrary_clockWithin G Q B (combineCoupledFarThreshold far farc)
    (clockValuesAtMost_combine farClock fClock) early early0
    ρ M proxyFringeComparison hρ hM proxyFringeComparison_pos
  obtain ⟨H₄, clock₄, h₄, hgt⟩ := exists_bounded_cutoff_gt_ratio_core_clockWithin_of_spare G Q B
    (combineCoupledFarThreshold far farc) (clockValuesAtMost_combine farClock fClock) e he heps hd G.sourcePrecision_positive multiplier G.source_precision ρ M proxyFringeComparison hρ hM proxyFringeComparison_pos
  refine ⟨combineCoupledFarThreshold H₁ (combineCoupledFarThreshold H₂ (combineCoupledFarThreshold H₃ H₄)),
    clockValuesAtMost_combine clock₁ (clockValuesAtMost_combine clock₂ (clockValuesAtMost_combine clock₃ clock₄)),
    fun i u h => h₁ i u (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i sign hp a ha hready hslope sourceSign q z hz hmz hnz hx
  have hr₁ := combineCoupledFarThreshold_ready hready
  have hr₂ := combineCoupledFarThreshold_ready hr₁.2
  have hr₃ := combineCoupledFarThreshold_ready hr₂.2
  have hadom : a ∈ B.domain i := ⟨sign, ha.1⟩
  have hxa := B.positive i a hadom
  have hxz : 0 ≤ B.x i z := le_trans (mul_pos hρ hxa).le hx
  have hfactor : 0 ≤ Real.exp (precedingGap (A.test i).path p hp a.re) /
      precedingGapSpeed (A.test i).path p hp a.re * B.x i z :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le
      (precedingGapSpeed_pos_of_proxy B hp hadom).le) hxz
  set f := boundedSlopeFactor d B.comparison ρ M (∑ j, Q.epsilon j) e with hf
  have hmono : ∀ c, f ≤ c →
      f * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
      c * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re * B.x i z := by
    intro c hc
    have := mul_le_mul_of_nonneg_right hc hfactor
    calc _ = f * (Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re * B.x i z) := by ring
      _ ≤ c * (Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re * B.x i z) := this
      _ = _ := by ring
  cases hmech : ((G.packet i sourceSign).source q).mechanism with
  | cutoff rule r hrj hr hbefore cosineNode hlater =>
    obtain ⟨child, _, hpositive, hchildbefore⟩ := F.leading r hr
    rcases le_or_gt child p with hchild | hchild
    · rcases lt_or_eq_of_le hchild with hlt' | heq'
      · exact (hmono 1 ((min_le_right _ _).trans (min_le_left _ _))).trans
          (measured_cost_of_far_ratio B hz hnz (by
            simpa only [early, mul_assoc, mul_div_assoc, one_mul] using (hlt i sign hp a ha hr₂.1 hslope sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode
            hlater hmech child hpositive hchildbefore hlt')))
      · rw [heq'] at hpositive hchildbefore
        exact (hmono 1 ((min_le_right _ _).trans (min_le_left _ _))).trans
          (measured_cost_of_far_ratio B hz hnz (by
            simpa only [early, mul_assoc, mul_div_assoc, one_mul] using (heq i hp a hadom hr₃.1 hslope
            (hfringe proxyFringeComparison le_rfl i sign hp a ha
              (combineCoupledFarThreshold_ready (h₃ i a.re hr₃.1)).2).1
            sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater hmech hpositive hchildbefore)))
    · exact (hmono _ ((min_le_right _ _).trans (min_le_right _ _))).trans
        (hgt i hp a hadom hr₃.2 hslope
          (hfringe proxyFringeComparison le_rfl i sign hp a ha
            (combineCoupledFarThreshold_ready (h₄ i a.re hr₃.2)).2).1
          sourceSign q z hz hmz hnz hx rule r hrj hr hbefore cosineNode hlater hmech child hpositive
          hchildbefore hchild)
  | join t ht =>
    let r := previousLevel p hp
    let multiplier := if t < r then older else 1
    have order : t ≤ r := by
      have bound := (G.packet i sourceSign).sourceBand_le q
      change t.val ≤ p.val - 1
      change t.val < ((G.packet i sourceSign).sourceBand q).val at ht
      change ((G.packet i sourceSign).sourceBand q).val ≤ p.val at bound
      omega
    have multiplier0 : 0 ≤ multiplier := by
      dsimp only [multiplier]
      split <;> positivity
    have physical := paid i sourceSign hp q z hnz t order (by rw [hmech]; rfl)
    let x := boundedJoinFactor 1 B.comparison ρ M (∑ j, Q.epsilon j) *
      Real.exp (precedingGap (A.test i).path p hp a.re) /
      precedingGapSpeed (A.test i).path p hp a.re * B.x i z
    have eps0 : 0 ≤ ∑ j, Q.epsilon j := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
    have x0 : 0 ≤ x := by
      convert mul_nonneg (boundedJoinFactor_pos (comparison := B.comparison) (ρ := ρ)
        (high := M) one_pos eps0).le hfactor using 1
      dsimp only [x]
      ring
    have base := hjoin i sign hp a ha hr₁.1 hslope sourceSign q z hz hnz hx t ht hmech
    have hbase : multiplier * x ≤ ((G.packet i sourceSign).source q).mechanism.baseline sourceSign (A.test i) z := by
      rw [hmech]
      exact base
    refine (hmono _ (min_le_left _ _)).trans ?_
    let src := (G.packet i sourceSign).source q
    have product0 : 0 ≤ src.precision * src.costLower :=
      mul_nonneg src.precision_positive.le src.costLower_positive.le
    have paidSource := le_measured_proxy_source_cost_of_baseline B hz hnz
      (le_rfl : src.precision * src.costLower ≤ _) hbase (mul_nonneg multiplier0 x0) product0
    have payment : d * x ≤ src.precision * src.cost z := by
      calc
        _ ≤ (multiplier * (src.precision * src.costLower)) * x :=
          mul_le_mul_of_nonneg_right physical x0
        _ = (src.precision * src.costLower) * (multiplier * x) := by ring
        _ ≤ _ := paidSource
    convert payment using 1
    dsimp only [x]
    unfold boundedJoinFactor
    ring

/-- The measured ratio on the bounded-slope central part, with a floor only on gluing sources. -/
theorem exists_bounded_central_slope_source_ratio_measured_clockWithin_withOlderGain (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (far : CoupledFarThreshold G)
    {v : ℝ} (farClock : ClockValuesAtMost far.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v)
    (e : ℝ) (he : 0 < e) (heps : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j)
    {d older : ℝ} (hd : 0 < d) (older0 : 0 < older)
    (gain : ∀ i (j r : Fin m) (u : ℝ), j < r → (A.test i).geometry.commonStart < u →
      (A.test i).path.referenceLog r u ≤ (A.test i).path.referenceLog j u →
      older ≤ Real.exp (((A.test i).path.referenceLog j u -
        (A.test i).path.referenceLog r u) / 2))
    (paid : JoinSourceFloorWithGain G d older) :
    ∀ ρ low high : ℝ, 0 < ρ → 0 < low → low ≤ high →
      ∃ H : CoupledFarThreshold G, ClockValuesAtMost H.threshold v ∧
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
          H.threshold.Ready (A.test i).path a.re →
          low ≤ precedingSlope (A.test i).path p hp a.re →
          precedingSlope (A.test i).path p hp a.re ≤ high →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            (A.test i).geometry.commonStart + 1 ≤ z.re →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            boundedCentralSlopeFactor d B.comparison ρ high (∑ j, Q.epsilon j) e *
              Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).precision * ((G.packet i sourceSign).source q).cost z := by
  intro ρ low high hρ hlow hlh
  have hhigh : 0 < high := hlow.trans_le hlh
  let multiplier (i : ι) (sign : Bool) (q : Fin (G.packet i sign).sourceCount) :=
    ((G.packet i sign).source q).precision
  let early := 1 / G.sourcePrecision
  have early0 : 0 < early := one_div_pos.mpr G.sourcePrecision_positive
  obtain ⟨H₁, clock₁, h₁, hjoin⟩ :=
    exists_bounded_central_slope_ratio_join_baseline_of_window_absolute_withOlderFactor_clockWithin G Q B far farClock proxyClock older0 gain ρ low high hρ hlow hlh
  obtain ⟨farc, fClock, _, hcentral⟩ := exists_proxy_central_comparisons_explicit_clockWithin B proxyClock
  set compc : ℝ := proxyCentralComparison B.comparison with hcompcdef
  have hcompc : 0 < compc := proxyCentralComparison_pos B.comparison_positive
  obtain ⟨H₂, clock₂, _, hlt⟩ :=
    exists_bounded_central_slope_ratio_cutoff_lt_of_window_arbitrary_clockWithin G Q B far farClock proxyClock early early0 ρ low high hρ hlow hlh
  obtain ⟨H₃, clock₃, h₃, heq⟩ := exists_bounded_cutoff_eq_ratio_core_arbitrary_clockWithin G Q B (combineCoupledFarThreshold far farc)
    (clockValuesAtMost_combine farClock fClock) early early0
    ρ high compc hρ hhigh hcompc
  obtain ⟨H₄, clock₄, h₄, hgt⟩ := exists_bounded_cutoff_gt_ratio_core_clockWithin_of_spare G Q B
    (combineCoupledFarThreshold far farc) (clockValuesAtMost_combine farClock fClock) e he heps hd G.sourcePrecision_positive multiplier G.source_precision ρ high compc hρ hhigh hcompc
  refine ⟨combineCoupledFarThreshold H₁ (combineCoupledFarThreshold H₂ (combineCoupledFarThreshold H₃ H₄)),
    clockValuesAtMost_combine clock₁ (clockValuesAtMost_combine clock₂ (clockValuesAtMost_combine clock₃ clock₄)),
    fun i u h => h₁ i u (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i hp a ha hready hlowa hslope sourceSign q z hz hmz hnz hx
  have hr₁ := combineCoupledFarThreshold_ready hready
  have hr₂ := combineCoupledFarThreshold_ready hr₁.2
  have hr₃ := combineCoupledFarThreshold_ready hr₂.2
  have hadom : a ∈ B.domain i := ha.1
  have hxa := B.positive i a hadom
  have hxz : 0 ≤ B.x i z := le_trans (mul_pos hρ hxa).le hx
  have hfactor : 0 ≤ Real.exp (precedingGap (A.test i).path p hp a.re) /
      precedingGapSpeed (A.test i).path p hp a.re * B.x i z :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le
      (precedingGapSpeed_pos_of_proxy B hp hadom).le) hxz
  have hr0 : 0 < precedingSlope (A.test i).path p hp a.re := hlow.trans_le hlowa
  have hexpected : ∀ x0, (A.test i).path.scale p a.re / compc ≤ x0 →
      (A.test i).path.scale p a.re * precedingSlope (A.test i).path p hp a.re /
        (1 + precedingSlope (A.test i).path p hp a.re) / compc ≤ x0 := by
    intro x0 hx0
    refine le_trans (div_le_div_of_nonneg_right ?_ hcompc.le) hx0
    rw [div_le_iff₀ (by linarith)]
    have := Real.exp_pos ((A.test i).path.referenceLog p a.re)
    change Real.exp _ * _ ≤ Real.exp _ * (1 + _)
    nlinarith
  set f := boundedCentralSlopeFactor d B.comparison ρ high (∑ j, Q.epsilon j) e with hf
  have hmono : ∀ c, f ≤ c →
      f * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
      c * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re * B.x i z := by
    intro c hc
    have := mul_le_mul_of_nonneg_right hc hfactor
    calc _ = f * (Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re * B.x i z) := by ring
      _ ≤ c * (Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re * B.x i z) := this
      _ = _ := by ring
  cases hmech : ((G.packet i sourceSign).source q).mechanism with
  | cutoff rule r hrj hr hbefore cosineNode hlater =>
    obtain ⟨child, _, hpositive, hchildbefore⟩ := F.leading r hr
    rcases le_or_gt child p with hchild | hchild
    · rcases lt_or_eq_of_le hchild with hlt' | heq'
      · exact (hmono 1 ((min_le_right _ _).trans (min_le_left _ _))).trans
          (measured_cost_of_far_ratio B hz hnz (by
            simpa only [early, mul_assoc, mul_div_assoc, one_mul] using (hlt i hp a ha hr₂.1 hlowa hslope sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode
            hlater hmech child hpositive hchildbefore hlt')))
      · rw [heq'] at hpositive hchildbefore
        exact (hmono 1 ((min_le_right _ _).trans (min_le_left _ _))).trans
          (measured_cost_of_far_ratio B hz hnz (by
            simpa only [early, mul_assoc, mul_div_assoc, one_mul] using (heq i hp a hadom hr₃.1 hslope
            (hexpected _ (hcentral i a ha (combineCoupledFarThreshold_ready (h₃ i a.re hr₃.1)).2).1)
            sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater hmech hpositive hchildbefore)))
    · exact (hmono _ ((min_le_right _ _).trans (min_le_right _ _))).trans
        (hgt i hp a hadom hr₃.2 hslope
          (hexpected _ (hcentral i a ha (combineCoupledFarThreshold_ready (h₄ i a.re hr₃.2)).2).1)
          sourceSign q z hz hmz hnz hx rule r hrj hr hbefore cosineNode hlater hmech child hpositive
          hchildbefore hchild)
  | join t ht =>
    let r := previousLevel p hp
    let multiplier := if t < r then older else 1
    have order : t ≤ r := by
      have bound := (G.packet i sourceSign).sourceBand_le q
      change t.val ≤ p.val - 1
      change t.val < ((G.packet i sourceSign).sourceBand q).val at ht
      change ((G.packet i sourceSign).sourceBand q).val ≤ p.val at bound
      omega
    have multiplier0 : 0 ≤ multiplier := by
      dsimp only [multiplier]
      split <;> positivity
    have physical := paid i sourceSign hp q z hnz t order (by rw [hmech]; rfl)
    let x := boundedCentralJoinFactor 1 B.comparison ρ high (∑ j, Q.epsilon j) *
      Real.exp (precedingGap (A.test i).path p hp a.re) /
      precedingGapSpeed (A.test i).path p hp a.re * B.x i z
    have eps0 : 0 ≤ ∑ j, Q.epsilon j := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
    have anglePos : 0 < (∑ j, Q.epsilon j) + 2 := by linarith
    have join0 : 0 ≤ boundedCentralJoinFactor 1 B.comparison ρ high (∑ j, Q.epsilon j) := by
      unfold boundedCentralJoinFactor
      positivity
    have x0 : 0 ≤ x := by
      convert mul_nonneg join0 hfactor using 1
      dsimp only [x]
      ring
    have base := hjoin i hp a ha hr₁.1 hlowa hslope sourceSign q z hz hnz hx t ht hmech
    have hbase : multiplier * x ≤ ((G.packet i sourceSign).source q).mechanism.baseline sourceSign (A.test i) z := by
      rw [hmech]
      exact base
    refine (hmono _ (min_le_left _ _)).trans ?_
    let src := (G.packet i sourceSign).source q
    have product0 : 0 ≤ src.precision * src.costLower :=
      mul_nonneg src.precision_positive.le src.costLower_positive.le
    have paidSource := le_measured_proxy_source_cost_of_baseline B hz hnz
      (le_rfl : src.precision * src.costLower ≤ _) hbase (mul_nonneg multiplier0 x0) product0
    have payment : d * x ≤ src.precision * src.cost z := by
      calc
        _ ≤ (multiplier * (src.precision * src.costLower)) * x :=
          mul_le_mul_of_nonneg_right physical x0
        _ = (src.precision * src.costLower) * (multiplier * x) := by ring
        _ ≤ _ := paidSource
    convert payment using 1
    dsimp only [x]
    unfold boundedCentralJoinFactor
    ring

end Hilbert16.CleanRoom
