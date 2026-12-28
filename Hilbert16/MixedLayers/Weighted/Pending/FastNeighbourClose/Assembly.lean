import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastNaturalStageBall.PolydiscRoom
import Hilbert16.MixedLayers.Weighted.Pending.FastNeighbourClose.CutoffTaylor
import Hilbert16.MixedLayers.Weighted.Pending.FastNeighbourClose.PointFacts
import Hilbert16.MixedLayers.Weighted.Pending.FastNeighbourClose.ShiftMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastNeighbourClose.TruncTaylor
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseFirst
import Hilbert16.MixedLayers.Weighted.Pending.FastWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
import Hilbert16.OneRateLayers.Pending.MatchesFinite
/-!
# Neighbouring bins on a small ball

The extractions of the bins `p` and `p + 1` at a band with bins are finite sums over the matched multi-indices of the
Taylor coefficients of the two values at the band point times the powers of the extracted bases. On a small ball about
a point of bin `p` every band point keeps the hypotheses of the coefficient comparisons, so the difference of the
extractions is holomorphic on the ball and bounded there: before the bin transition by the omitted charges
`(6 ‖D‖)^{⌊N_p/ω⌋ - 1}` of the damping argument `D` at the centre, after it by the truncation `2^{-Q_p}`.
Source: `08-mixed.tex:646–675,707–768,1032–1048,1166–1183,1197–1210`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem nbA_cutoff_mono (ε : ℝ) (hε : 0 < ε) (p : ℤ) : fastCutoff ε p ≤ fastCutoff ε (p + 1) := by
  unfold fastCutoff
  have h2 : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (p + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h : ε * (2 : ℝ) ^ p ≤ ε * (2 : ℝ) ^ (p + 1) := mul_le_mul_of_nonneg_left h2 hε.le
  have := Nat.floor_le_floor h
  omega

/-- The wide room of stage `false` shrinks with the bin. -/
private theorem nbA_wide_mono {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ) :
    fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false (p + 1) ⊆
      fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p := by
  intro q hq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq
  refine ⟨h1, h2, h3, h4, h5, h6, fun hs => ?_, h8⟩
  obtain ⟨hreg, hdom, hpf⟩ := h7 hs
  refine ⟨hreg, ?_, hpf⟩
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hdom
  refine ⟨?_, d2, d3, d4, d5, d6⟩
  have hN : (fastCutoff κ.cutoff p : ℝ) ≤ fastCutoff κ.cutoff (p + 1) := by
    exact_mod_cast nbA_cutoff_mono κ.cutoff κ.cutoff_pos p
  linarith

private theorem nbA_zeroShift {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) (ν : ℝ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotShift g (fastOmega S : ℝ) ν (0 : ℂ × ℂ) z = z := by
  funext t
  cases hc : ((fastSlotEquiv g).symm t).1 <;> simp [fastSlotShift, hc, fastClockShift]

private theorem nbA_flagFirstIndex_smul_clockRow {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) {ω : ℝ} (hω : 0 < ω) :
    flagFirstIndex (ω • g.clockRow c) = (g.leadingNode c).val := by
  classical
  have hne : (ω • g.clockRow c) (g.leadingNode c) ≠ 0 := by
    rw [Pi.smul_apply, smul_eq_mul]
    exact ne_of_gt (mul_pos hω (g.leading_pos c))
  have hex : ∃ l : ℕ, ∃ hl : l < m, (ω • g.clockRow c) ⟨l, hl⟩ ≠ 0 :=
    ⟨(g.leadingNode c).val, (g.leadingNode c).isLt, hne⟩
  rw [flagFirstIndex, dif_pos hex]
  refine Nat.le_antisymm (Nat.find_min' hex ⟨(g.leadingNode c).isLt, hne⟩) ?_
  by_contra hcon
  have hcon' : Nat.find hex < (g.leadingNode c).val := Nat.lt_of_not_le hcon
  obtain ⟨hlt, hz⟩ := Nat.find_spec hex
  refine hz ?_
  have hb : g.clockRow c ⟨Nat.find hex, hlt⟩ = 0 := g.leading_before c ⟨Nat.find hex, hlt⟩ hcon'
  rw [Pi.smul_apply, smul_eq_mul, hb, mul_zero]

/-- Up to the last band with bins the inverse slot is late. -/
theorem fastNeighbour_inverse_late {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ g.retirementNode.val) :
    ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j
      (fastPoleRatio g (fastExtension D)).inverseSlot := by
  have h : flagFirstIndex ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
      (fastPoleRatio g (fastExtension D)).inverseSlot) = g.retirementNode.val + 1 - 1 :=
    fastPreChart_pole_inverse_first g ν hν
  unfold FlagPresentation.Early
  omega

/-- Up to the leading node of the other clock the damping argument is late. -/
theorem fastNeighbour_shift_late {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ (g.leadingNode (otherMixedClock 1)).val) :
    ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j (fastSlotEquiv g ⟨.shift, trivial⟩) := by
  have hsym : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨.shift, trivial⟩) = ⟨.shift, trivial⟩ :=
    Equiv.symm_apply_apply _ _
  unfold FlagPresentation.Early
  simp only [fastBasePres, hsym, fastSlotExponent]
  rw [nbA_flagFirstIndex_smul_clockRow g (otherMixedClock 1) (fastOmega_pos S)]
  omega

set_option maxHeartbeats 3200000 in
/-- Before the bin transition, at a band up to the leading node of the other clock, the extractions of the bins `p`
and `p + 1` differ, on the ball of radius `c₀ δ / (W^{m+1} 2^p)` about a separated point of the room of bin `p`, by
at most `K δ^{-N₁} W^{N₁} (1 + U₀ 2^p)^{N₁} (6 ‖D‖)^{⌊N_p/ω⌋ - 1}`, `D` the damping argument at the centre; the
difference is holomorphic there. Source: `08-mixed.tex:646–675,1032–1048`. -/
theorem fastNeighbour_lead_ball (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (aword : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m) (α : Space j.val)
    (hjlead : j.val ≤ (g.leadingNode (otherMixedClock 1)).val) (hjret : j.val ≤ g.retirementNode.val) :
    ∃ (K c₀ U₀ T₀ : ℝ) (N₁ : ℕ), 0 ≤ K ∧ 0 < c₀ ∧ 0 ≤ U₀ ∧ 0 < T₀ ∧
      ∀ (p : ℤ) (W δ : ℝ) (x : ComplexSpace (n + k)),
        T₀ ≤ (2 : ℝ) ^ p → 1 ≤ W → 0 < δ → δ ≤ 1 →
        poleRatioSector (1 / 256) ((fastPoleRatio g (fastExtension D)).value
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x)) →
        (fastPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x)) δ →
        complexOrdinaryPart x ∈ κ.box →
        (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x ∈
          fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p →
        binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
        (∀ t, ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).shifted j.val t x‖ ≤ W) →
        (∀ l : Fin m, j.val ≤ l.val → ‖flagScales (fastExtension D) x l‖ ≤ W) →
        AnalyticOnNhd ℂ (fun y : ComplexSpace (n + k) =>
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
              (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
              (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                false p)
              (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
              (fastValue_analytic_wide g Φ κ aword ν false p)).extract j.val (LT.lt.le j.isLt) α y -
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
              (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false
                (p + 1))
              (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                false (p + 1))
              (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false (p + 1))
              (fastValue_analytic_wide g Φ κ aword ν false (p + 1))).extract j.val (LT.lt.le j.isLt) α y)
          (Metric.ball x (c₀ * δ / (W ^ (m + 1) * 2 ^ p))) ∧
        ∀ y ∈ Metric.ball x (c₀ * δ / (W ^ (m + 1) * 2 ^ p)),
          ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
              (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
              (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                false p)
              (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
              (fastValue_analytic_wide g Φ κ aword ν false p)).extract j.val (LT.lt.le j.isLt) α y -
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
              (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false
                (p + 1))
              (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                false (p + 1))
              (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false (p + 1))
              (fastValue_analytic_wide g Φ κ aword ν false (p + 1))).extract j.val (LT.lt.le j.isLt) α y‖ ≤
            K * δ⁻¹ ^ N₁ * W ^ N₁ * (1 + U₀ * 2 ^ p) ^ N₁ *
              (6 * ‖fastSlotAt g ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x).1
                .shift trivial‖) ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) := by
  classical
  set B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with hB
  obtain ⟨c₀, U₀, K₆, T₀, hc₀, hU₀, hK₆, hT₀, hpts⟩ := fastNeighbour_point_facts g Φ κ ν hν
  obtain ⟨c₁, hc₁, hshb⟩ := fastNeighbour_shift_ball g Φ κ
  obtain ⟨c₂, hc₂, hroom⟩ := fastStageDiff_polydisc_room g Φ κ ν
  let early := B.Early j.val
  let decEarly : DecidablePred early := fun t => Classical.propDecidable (early t)
  have hinvLate : ¬ early (fastPoleRatio g (fastExtension D)).inverseSlot :=
    fastNeighbour_inverse_late g ν hν j.val hjret
  have hshiftLate : ¬ early (fastSlotEquiv g ⟨.shift, trivial⟩) :=
    fastNeighbour_shift_late g ν hν j.val hjlead
  have hcoefAll := @fastValue_cutoff_diff_smallTaylorCoeff m n k F b D S a K C h A g Φ κ aword ν early decEarly
    hinvLate hshiftLate
  have hfin := B.matches_finite j.val (LT.lt.le j.isLt) α
  set T := hfin.toFinset with hTdef
  have hTβ : ∀ β ∈ T, ∀ t, β t ≠ 0 → early t := by
    intro β hβT t ht
    have hm : B.Matches j.val (LT.lt.le j.isLt) α β := (Set.Finite.mem_toFinset hfin).mp hβT
    by_contra hE
    exact ht (hm.1 t hE)
  have key := fun β (hβT : β ∈ T) => hcoefAll β (hTβ β hβT)
  choose M₀f N₀f hM₀f hbdf using key
  set K₆' : ℝ := max 1 K₆ with hK₆'
  have hK₆'1 : 1 ≤ K₆' := le_max_left _ _
  set N₁ : ℕ := ∑ β ∈ T.attach, (N₀f β.1 β.2 + ∑ t, β.1 t) with hN₁
  set Kc : ℝ := ∑ β ∈ T.attach, M₀f β.1 β.2 * 2 ^ N₀f β.1 β.2 * K₆' ^ (∑ t, β.1 t) with hKc
  have hKc0 : 0 ≤ Kc := Finset.sum_nonneg fun β _ => by have := hM₀f β.1 β.2; positivity
  set c : ℝ := min c₀ c₁ with hc
  have hc0 : 0 < c := lt_min hc₀ hc₁
  set T₁ : ℝ := max T₀ 1 with hT₁
  refine ⟨Kc, c, U₀, T₁, N₁, hKc0, hc0, hU₀.le, lt_max_of_lt_right one_pos, ?_⟩
  intro p W δ x hpT hW hδ hδ1 hsec hsep hbox hroomX hbin hshift hscale
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  have hp0 : T₀ ≤ (2 : ℝ) ^ p := (le_max_left _ _).trans hpT
  have hp1 : 1 ≤ (2 : ℝ) ^ p := (le_max_right _ _).trans hpT
  set Tp : ℝ := (2 : ℝ) ^ p with hTp
  have hTp0 : 0 < Tp := by positivity
  have hXslot : ∀ t, ‖(B.pointAt j.val x).1 t‖ < κ.slot := hroomX.2.2.2.2.1
  have hXpf := (hroomX.2.2.2.2.2.2.1 rfl).2.2
  have hsubBall : ∀ y ∈ Metric.ball x (c * δ / (W ^ (m + 1) * Tp)),
      y ∈ Metric.ball x (c₀ * δ / (W ^ (m + 1) * Tp)) ∧ y ∈ Metric.ball x (c₁ * δ / (W ^ (m + 1) * Tp)) := by
    intro y hy
    have hd : 0 < W ^ (m + 1) * Tp := by positivity
    refine ⟨Metric.ball_subset_ball ?_ hy, Metric.ball_subset_ball ?_ hy⟩
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ.le) hd.le
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.le) hd.le
  have hfacts := fun y (hy : y ∈ Metric.ball x (c * δ / (W ^ (m + 1) * Tp))) =>
    hpts j.val p W δ x hjret hp0 hW hδ hδ1 hbox hXslot hbin hscale hshift y (hsubBall y hy).1
  have hDball := fun y (hy : y ∈ Metric.ball x (c * δ / (W ^ (m + 1) * Tp))) =>
    (hshb ν hν j.val p W δ x hjlead hp1 hW hδ hδ1 hbox hscale y (hsubBall y hy).2).2
  set W' : ℝ := (1 + U₀ * Tp) * W with hW'
  have hW'1 : 1 ≤ W' := by
    have : 1 ≤ 1 + U₀ * Tp := by have := mul_pos hU₀ hTp0; linarith
    nlinarith
  have hTp1 : (2 : ℝ) ^ (p + 1) = 2 * Tp := by rw [hTp, zpow_add₀ two_ne_zero, zpow_one]; ring
  -- the band points lie in the wide room of bin `p + 1`
  have hwide1 : ∀ y ∈ Metric.ball x (c * δ / (W ^ (m + 1) * Tp)),
      B.pointAt j.val y ∈
        fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false (p + 1) := by
    intro y hy
    obtain ⟨hOrd, _hcb, hunit, hamp, hstate, hparam, hslots, hreg', h600, h240, hCU, _hYX, _hsh, hfalse⟩ :=
      hfacts y hy
    obtain ⟨hsec3, hmar, hpf⟩ := hfalse hsec hsep hXpf
    set Y := B.pointAt j.val y with hY
    have hCW : ‖(fastPoleRatio g (fastExtension D)).value Y‖ ≤ W' := by
      refine hCU.trans ?_
      have : U₀ * Tp ≤ (1 + U₀ * Tp) * W := by nlinarith [mul_pos hU₀ hTp0]
      linarith
    have h300 : 300 * κ.cutoff * (2 : ℝ) ^ (p + 1) ≤ ‖(fastPoleRatio g (fastExtension D)).value Y‖ := by
      rw [hTp1]; linarith
    have hr : 0 < c₂ * (δ / 2) / W' := by positivity
    have hq := (@hroom (p + 1) W' (δ / 2) hW'1 (by positivity) (by linarith) Y hOrd hunit hamp hstate hparam hslots
      hreg' h300 h240 hsec3 hCW hmar hpf early decEarly hinvLate Y rfl (fun t => by simpa using hr.le) 0
      (by simpa using hr)).1
    simp only [ite_self, Prod.fst_zero, Prod.snd_zero, add_zero, nbA_zeroShift] at hq
    exact hq
  set PFw := B.withRoomValue
    (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
    (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
    (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p) (fastValue_analytic_wide g Φ κ aword ν false p)
    with hPFw
  set PTw := B.withRoomValue
    (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false (p + 1))
    (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false (p + 1))
    (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false (p + 1))
    (fastValue_analytic_wide g Φ κ aword ν false (p + 1)) with hPTw
  refine ⟨?_, ?_⟩
  · have hsubF : Metric.ball x (c * δ / (W ^ (m + 1) * Tp)) ⊆ PFw.extractDomain j.val :=
      fun y hy => ⟨(hfacts y hy).1, nbA_wide_mono g Φ κ ν p (hwide1 y hy)⟩
    have hsubT : Metric.ball x (c * δ / (W ^ (m + 1) * Tp)) ⊆ PTw.extractDomain j.val :=
      fun y hy => ⟨(hfacts y hy).1, hwide1 y hy⟩
    exact ((PFw.analyticOnNhd_extract _ (LT.lt.le j.isLt) α).mono hsubF).sub
      ((PTw.analyticOnNhd_extract _ (LT.lt.le j.isLt) α).mono hsubT)
  · intro y hy
    obtain ⟨hOrd, _hcb, hunit, hamp, hstate, hparam, hslots, hreg', h600, h240, hCU, _hYX, hsh, hfalse⟩ :=
      hfacts y hy
    obtain ⟨hsec3, hmar, hpf⟩ := hfalse hsec hsep hXpf
    have hDY := hDball y hy
    set Y := B.pointAt j.val y with hY
    have hCW : ‖(fastPoleRatio g (fastExtension D)).value Y‖ ≤ W' := by
      refine hCU.trans ?_
      have : U₀ * Tp ≤ (1 + U₀ * Tp) * W := by nlinarith [mul_pos hU₀ hTp0]
      linarith
    have h300 : 300 * κ.cutoff * (2 : ℝ) ^ (p + 1) ≤ ‖(fastPoleRatio g (fastExtension D)).value Y‖ := by
      rw [hTp1]; linarith
    have hEF : PFw.extract j.val (LT.lt.le j.isLt) α y = ∑ β ∈ T,
        smallTaylorCoeff (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p) Y β *
          ∏ t, B.shifted j.val t y ^ β t :=
      PFw.extract_eq_sum _ (LT.lt.le j.isLt) α hfin y
    have hET : PTw.extract j.val (LT.lt.le j.isLt) α y = ∑ β ∈ T,
        smallTaylorCoeff (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false (p + 1)) Y β *
          ∏ t, B.shifted j.val t y ^ β t :=
      PTw.extract_eq_sum _ (LT.lt.le j.isLt) α hfin y
    rw [hEF, hET, ← Finset.sum_sub_distrib]
    set s : ℕ := ⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1 with hs
    set dX : ℝ := ‖fastSlotAt g (B.pointAt j.val x).1 .shift trivial‖ with hdX
    have hd1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
    have hU1 : 1 ≤ 1 + U₀ * Tp := by have := mul_pos hU₀ hTp0; linarith
    have hterm : ∀ β (hβT : β ∈ T),
        ‖smallTaylorCoeff (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p) Y β *
            ∏ t, B.shifted j.val t y ^ β t -
          smallTaylorCoeff (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false (p + 1)) Y β *
            ∏ t, B.shifted j.val t y ^ β t‖ ≤
        M₀f β hβT * 2 ^ N₀f β hβT * K₆' ^ (∑ t, β t) *
          δ⁻¹ ^ N₁ * W ^ N₁ * (1 + U₀ * Tp) ^ N₁ * (6 * dX) ^ s := by
      intro β hβT
      have hcf := hbdf β hβT p W' (δ / 2) hW'1 (by positivity) (by linarith) Y hOrd hunit hamp hstate hparam
        hslots hreg' h300 h240 hsec3 hCW hmar hpf
      set N₀ := N₀f β hβT
      set M₀ := M₀f β hβT
      have hM₀ := hM₀f β hβT
      have hprod : ‖∏ t, B.shifted j.val t y ^ β t‖ ≤ (K₆' * W) ^ (∑ t, β t) := by
        rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) fun t _ => ?_
        rw [norm_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ((hsh t).trans ?_) _
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hWpos.le
      have hNle : N₀ + ∑ t, β t ≤ N₁ := by
        have := Finset.single_le_sum (f := fun β : T => N₀f β.1 β.2 + ∑ t, β.1 t) (fun _ _ => Nat.zero_le _)
          (Finset.mem_attach T ⟨β, hβT⟩)
        simpa [hN₁] using this
      have hN0le : N₀ ≤ N₁ := le_trans (Nat.le_add_right _ _) hNle
      have hW1 : W ^ (N₀ + ∑ t, β t) ≤ W ^ N₁ := pow_le_pow_right₀ hW hNle
      have hd2 : δ⁻¹ ^ N₀ ≤ δ⁻¹ ^ N₁ := pow_le_pow_right₀ hd1 hN0le
      have hUle : (1 + U₀ * Tp) ^ N₀ ≤ (1 + U₀ * Tp) ^ N₁ := pow_le_pow_right₀ hU1 hN0le
      have hDle : (3 * ‖fastSlotAt g Y.1 .shift trivial‖) ^ s ≤ (6 * dX) ^ s := by
        refine pow_le_pow_left₀ (by positivity) ?_ s
        rw [hdX]; linarith
      rw [← sub_mul, norm_mul]
      have hW'pow : W' ^ N₀ = (1 + U₀ * Tp) ^ N₀ * W ^ N₀ := by rw [hW', mul_pow]
      have hδ2 : (δ / 2)⁻¹ ^ N₀ = 2 ^ N₀ * δ⁻¹ ^ N₀ := by
        rw [inv_div, div_eq_mul_inv, mul_pow]
      have hK6W : (K₆' * W) ^ (∑ t, β t) = K₆' ^ (∑ t, β t) * W ^ (∑ t, β t) := mul_pow _ _ _
      calc _ ≤ M₀ * W' ^ N₀ * (δ / 2)⁻¹ ^ N₀ * (3 * ‖fastSlotAt g Y.1 .shift trivial‖) ^ s *
            (K₆' * W) ^ (∑ t, β t) :=
            mul_le_mul hcf hprod (norm_nonneg _) (by positivity)
        _ = M₀ * 2 ^ N₀ * K₆' ^ (∑ t, β t) * δ⁻¹ ^ N₀ * W ^ (N₀ + ∑ t, β t) *
              (1 + U₀ * Tp) ^ N₀ * (3 * ‖fastSlotAt g Y.1 .shift trivial‖) ^ s := by
            rw [hW'pow, hδ2, hK6W, pow_add]; ring
        _ ≤ M₀ * 2 ^ N₀ * K₆' ^ (∑ t, β t) * δ⁻¹ ^ N₁ * W ^ N₁ * (1 + U₀ * Tp) ^ N₁ * (6 * dX) ^ s := by
            gcongr
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_attach T]
    refine (Finset.sum_le_sum fun β _ => hterm β.1 β.2).trans (le_of_eq ?_)
    rw [hKc, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]

set_option maxHeartbeats 3200000 in
/-- After the bin transition, at a band up to the last band with bins, the extractions of the bins `p` and `p + 1`
differ, on the ball of radius `c₀ / (W^{m+1} 2^p)` about a point of the stage-true room, by at most
`K W^{N₁} 2^{-Q_p}`; the difference is holomorphic there. Source: `08-mixed.tex:1166–1183,1197–1210`. -/
theorem fastNeighbour_ratio_ball {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (aword : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m) (α : Space j.val)
    (hjret : j.val ≤ g.retirementNode.val) :
    ∃ (K c₀ T₀ : ℝ) (N₁ : ℕ), 0 ≤ K ∧ 0 < c₀ ∧ 0 < T₀ ∧
      ∀ (p : ℤ) (W : ℝ) (x : ComplexSpace (n + k)),
        T₀ ≤ (2 : ℝ) ^ p → 1 ≤ W →
        complexOrdinaryPart x ∈ κ.box →
        (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x ∈
          fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p →
        binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
        (∀ t, ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).shifted j.val t x‖ ≤ W) →
        (∀ l : Fin m, j.val ≤ l.val → ‖flagScales (fastExtension D) x l‖ ≤ W) →
        AnalyticOnNhd ℂ (fun y : ComplexSpace (n + k) =>
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
              (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
              (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                true p)
              (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p)
              (fastValue_analytic_wide g Φ κ aword ν true p)).extract j.val (LT.lt.le j.isLt) α y -
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
              (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true
                (p + 1))
              (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                true (p + 1))
              (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true (p + 1))
              (fastValue_analytic_wide g Φ κ aword ν true (p + 1))).extract j.val (LT.lt.le j.isLt) α y)
          (Metric.ball x (c₀ / (W ^ (m + 1) * 2 ^ p))) ∧
        ∀ y ∈ Metric.ball x (c₀ / (W ^ (m + 1) * 2 ^ p)),
          ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
              (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
              (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                true p)
              (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p)
              (fastValue_analytic_wide g Φ κ aword ν true p)).extract j.val (LT.lt.le j.isLt) α y -
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
              (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true
                (p + 1))
              (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                true (p + 1))
              (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true (p + 1))
              (fastValue_analytic_wide g Φ κ aword ν true (p + 1))).extract j.val (LT.lt.le j.isLt) α y‖ ≤
            K * W ^ N₁ * (1 / 2) ^ fastGevreyDegree κ.gevrey p := by
  classical
  set B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with hB
  obtain ⟨c₀, U₀, K₆, T₀, hc₀, _hU₀, hK₆, hT₀, hpts⟩ := fastNeighbour_point_facts g Φ κ ν hν
  let early := B.Early j.val
  let decEarly : DecidablePred early := fun t => Classical.propDecidable (early t)
  have hinvLate : ¬ early (fastPoleRatio g (fastExtension D)).inverseSlot :=
    fastNeighbour_inverse_late g ν hν j.val hjret
  obtain ⟨M₁, hM₁, hcoef⟩ := @fastValue_trunc_diff_smallTaylorCoeff m n k F b D S a K C A g Φ κ aword ν early decEarly
    hinvLate
  have hfin := B.matches_finite j.val (LT.lt.le j.isLt) α
  set T := hfin.toFinset with hTdef
  have hTβ : ∀ β ∈ T, ∀ t, β t ≠ 0 → early t := by
    intro β hβT t ht
    have hm : B.Matches j.val (LT.lt.le j.isLt) α β := (Set.Finite.mem_toFinset hfin).mp hβT
    by_contra hE
    exact ht (hm.1 t hE)
  set K₆' : ℝ := max 1 K₆ with hK₆'
  have hK₆'1 : 1 ≤ K₆' := le_max_left _ _
  set N₁ : ℕ := ∑ β ∈ T, ∑ t, β t with hN₁
  set Kc : ℝ := ∑ β ∈ T, M₁ * (64 / κ.slot * K₆') ^ (∑ t, β t) with hKc
  have hsl := κ.slot_pos
  have hKc0 : 0 ≤ Kc := Finset.sum_nonneg fun β _ => by positivity
  refine ⟨Kc, c₀, T₀, N₁, hKc0, hc₀, hT₀, ?_⟩
  intro p W x hpT hW hbox hroomX hbin hshift hscale
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  have hXslot : ∀ t, ‖(B.pointAt j.val x).1 t‖ < κ.slot := hroomX.2.2.2.2.1
  have hball1 : Metric.ball x (c₀ / (W ^ (m + 1) * 2 ^ p)) = Metric.ball x (c₀ * 1 / (W ^ (m + 1) * 2 ^ p)) := by
    rw [mul_one]
  have hfacts := fun y (hy : y ∈ Metric.ball x (c₀ / (W ^ (m + 1) * 2 ^ p))) =>
    hpts j.val p W 1 x hjret hpT hW one_pos le_rfl hbox hXslot hbin hscale hshift y (by rw [← hball1]; exact hy)
  have hwide : ∀ (q : ℤ) (y), y ∈ Metric.ball x (c₀ / (W ^ (m + 1) * 2 ^ p)) →
      B.pointAt j.val y ∈
        fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true q := by
    intro q y hy
    obtain ⟨hOrd, _hcb, hunit, hamp, hstate, hparam, hslots, _⟩ := hfacts y hy
    exact fastNeighbour_mem_wide_true g Φ κ ν q _ hOrd hunit hamp hstate hparam
      (fun t => (hslots t).trans (by linarith))
  set PFw := B.withRoomValue
    (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
    (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
    (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p) (fastValue_analytic_wide g Φ κ aword ν true p)
    with hPFw
  set PTw := B.withRoomValue
    (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true (p + 1))
    (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true (p + 1))
    (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true (p + 1))
    (fastValue_analytic_wide g Φ κ aword ν true (p + 1)) with hPTw
  refine ⟨?_, ?_⟩
  · have hsubF : Metric.ball x (c₀ / (W ^ (m + 1) * 2 ^ p)) ⊆ PFw.extractDomain j.val :=
      fun y hy => ⟨(hfacts y hy).1, hwide p y hy⟩
    have hsubT : Metric.ball x (c₀ / (W ^ (m + 1) * 2 ^ p)) ⊆ PTw.extractDomain j.val :=
      fun y hy => ⟨(hfacts y hy).1, hwide (p + 1) y hy⟩
    exact ((PFw.analyticOnNhd_extract _ (LT.lt.le j.isLt) α).mono hsubF).sub
      ((PTw.analyticOnNhd_extract _ (LT.lt.le j.isLt) α).mono hsubT)
  · intro y hy
    obtain ⟨hOrd, _hcb, hunit, hamp, hstate, hparam, hslots, hreg', h600, _h240, _hCU, _hYX, hsh, _⟩ :=
      hfacts y hy
    set Y := B.pointAt j.val y with hY
    have hEF : PFw.extract j.val (LT.lt.le j.isLt) α y = ∑ β ∈ T,
        smallTaylorCoeff (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p) Y β *
          ∏ t, B.shifted j.val t y ^ β t :=
      PFw.extract_eq_sum _ (LT.lt.le j.isLt) α hfin y
    have hET : PTw.extract j.val (LT.lt.le j.isLt) α y = ∑ β ∈ T,
        smallTaylorCoeff (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true (p + 1)) Y β *
          ∏ t, B.shifted j.val t y ^ β t :=
      PTw.extract_eq_sum _ (LT.lt.le j.isLt) α hfin y
    rw [hEF, hET, ← Finset.sum_sub_distrib]
    set Q := fastGevreyDegree κ.gevrey p with hQ
    have hterm : ∀ β ∈ T,
        ‖smallTaylorCoeff (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p) Y β *
            ∏ t, B.shifted j.val t y ^ β t -
          smallTaylorCoeff (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true (p + 1)) Y β *
            ∏ t, B.shifted j.val t y ^ β t‖ ≤
        M₁ * (64 / κ.slot * K₆') ^ (∑ t, β t) * W ^ N₁ * (1 / 2) ^ Q := by
      intro β hβT
      have hcf := hcoef β (hTβ β hβT) p Y hOrd hunit hamp hstate hparam hslots hreg' h600
      have hprod : ‖∏ t, B.shifted j.val t y ^ β t‖ ≤ (K₆' * W) ^ (∑ t, β t) := by
        rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) fun t _ => ?_
        rw [norm_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ((hsh t).trans ?_) _
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hWpos.le
      have hNle : ∑ t, β t ≤ N₁ := Finset.single_le_sum (f := fun β => ∑ t, β t) (fun _ _ => Nat.zero_le _) hβT
      have hW1 : W ^ (∑ t, β t) ≤ W ^ N₁ := pow_le_pow_right₀ hW hNle
      rw [← sub_mul, norm_mul]
      calc _ ≤ M₁ * (64 / κ.slot) ^ (∑ t, β t) * (1 / 2) ^ Q * (K₆' * W) ^ (∑ t, β t) :=
            mul_le_mul hcf hprod (norm_nonneg _) (by positivity)
        _ = M₁ * (64 / κ.slot * K₆') ^ (∑ t, β t) * W ^ (∑ t, β t) * (1 / 2) ^ Q := by
            rw [mul_pow, mul_pow]; ring
        _ ≤ M₁ * (64 / κ.slot * K₆') ^ (∑ t, β t) * W ^ N₁ * (1 / 2) ^ Q := by gcongr
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [hKc, Finset.sum_mul, Finset.sum_mul]

end Hilbert16.MixedLayers
