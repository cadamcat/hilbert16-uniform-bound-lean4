import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.InnerSourceCosines
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.Pending.AdmissibleTubeGeometry
import Hilbert16.Separation.Pending.InnerSourceCosineCollar
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.RectangleLaterCutoffLogs
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SmallReferenceTaylor
/-!
Small-reference cutoff sources pay the preceding rectangle scale.
Half of the reference gap absorbs the secondary-rate ratio for inner
sources; outer secondary phases stay central on the preceding tube.
All source prefactors and thresholds remain common.
Source: §3, lines 988–997.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- Half an exponential gap absorbs one plus every rate gap with a fixed
logarithmic polynomial bound. -/
theorem exists_half_exp_gap_ge_one_add_polylog_bound (D : ℝ) (N : ℕ) (hD : 0 < D) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ g L : ℝ, T ≤ g →
      L ≤ D * g * (1 + Real.log g) ^ N → 1 + L ≤ Real.exp (g / 2) := by
  have hM : 0 < 1 + D := by linarith only [hD]
  have hpoly := ((isLittleO_pow_exp_pos_mul_atTop (N + 1)
    (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul_left (1 + D)).bound zero_lt_one
  obtain ⟨T, hT⟩ := eventually_atTop.mp hpoly
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro g L hg hrate
  have hg1 : 1 ≤ g := (le_max_left _ _).trans hg
  have hg0 : 0 ≤ g := zero_le_one.trans hg1
  have hlog0 := Real.log_nonneg hg1
  have hlogle := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hg1)
  have hpow : (1 + Real.log g) ^ N ≤ g ^ N := pow_le_pow_left₀
    (by linarith only [hlog0]) (by linarith only [hlogle]) N
  have hupper : L ≤ D * g ^ (N + 1) := by
    calc
      _ ≤ D * g * (1 + Real.log g) ^ N := hrate
      _ ≤ D * g * g ^ N := mul_le_mul_of_nonneg_left hpow (mul_nonneg hD.le hg0)
      _ = _ := by rw [pow_succ]; ring
  have hb := hT g ((le_max_right _ _).trans hg)
  rw [Real.norm_of_nonneg (mul_nonneg hM.le (pow_nonneg hg0 _)),
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
    show (1 / 2 : ℝ) * g = g / 2 by ring] at hb
  have hpower : 1 ≤ g ^ (N + 1) := one_le_pow₀ hg1
  exact (show 1 + L ≤ (1 + D) * g ^ (N + 1) by
    nlinarith only [hupper, hpower]).trans hb

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every earlier-to-later actual rate ratio is absorbed by half its
reference gap on one permitted common threshold. -/
theorem exists_rate_ratio_half_gap_threshold (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r s : Fin m) (u : ℝ), (A.test i).geometry.commonStart < u →
        far.threshold.Ready (A.test i).path u → r ≤ s →
        (A.test i).path.rate r u ≤ (A.test i).path.rate s u *
          Real.exp (((A.test i).path.referenceLog r u - (A.test i).path.referenceLog s u) / 2) := by
  obtain ⟨T, hT, hscalar⟩ := exists_half_exp_gap_ge_one_add_polylog_bound
    A.commonBound Q.polylogPower A.commonBound_positive
  let far := enlargeCoupledFarThreshold base T
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i r s u hu hready hrs
  rcases lt_or_eq_of_le hrs with hrs | rfl
  · have hroom : ((A.test i).geometry.room true r).start < u := by
      rwa [(A.test i).geometry.common_start]
    have hrate := (A.test i).geometry.rates_positive true s u
      (by rwa [(A.test i).geometry.common_start])
    have horder := (A.test i).geometry.real_rate_order true r r s u hroom hrs
    have hspeed : 1 ≤ (A.test i).path.rate s u := by
      obtain ⟨e, he, hexpr⟩ := A.speed_comparisons s
      have h := raiseComparisonThreshold_level hready he
      rw [hexpr] at h
      exact hT.trans h
    have hgap : T ≤ (A.test i).path.referenceLog r u - (A.test i).path.referenceLog s u := by
      obtain ⟨e, he, hexpr⟩ := A.gap_comparisons r s hrs
      have h := raiseComparisonThreshold_level hready he
      rw [hexpr] at h
      dsimp only [RateExpression.eval] at h
      linarith only [h]
    have hbound := hscalar _ _ hgap (rate_gap_le_common_polylog Q hu hrs (hT.trans hgap))
    have hscaled := mul_le_mul_of_nonneg_left hbound hrate.le
    have hproduct := mul_nonneg (sub_nonneg.mpr hspeed) (sub_nonneg.mpr horder.le)
    nlinarith only [hscaled, hproduct]
  · simp only [sub_self, zero_div, Real.exp_zero, mul_one, le_refl]

/-- Every actual later-child cutoff in the small-reference regime pays
the preceding real scale divided by its rate with one common coefficient. -/
theorem exists_small_reference_cutoffSource_reference_bound
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W : ℝ} (hW : 0 < W) :
    ∃ d : ℝ, 0 < d ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sign).sourceBand q)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism =
          .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → p ≤ child → ∀ z : ℂ,
          z ∈ coupledDomain (A.test i).geometry sign p →
          far.threshold.Ready (A.test i).path z.re →
          (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          (A.test i).path.referenceLog r z.re ≤
            Real.rpow ((A.test i).path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2) →
          ((G.packet i sign).source q).value z ≠ 0 →
          d * Real.exp ((A.test i).path.referenceLog (previousLevel p hp) z.re) /
            (A.test i).path.rate (previousLevel p hp) z.re ≤
              ((G.packet i sign).source q).cost z := by
  obtain ⟨c, hc, cosineFar, hbase, hcosine⟩ := exists_inner_source_cosine_threshold_of_collar Q base
  obtain ⟨realFar, hcosineReady, hreal⟩ := exists_small_reference_real_error_threshold Q cosineFar
    hW (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨phaseFar, M, hM, hM64, hrealReady, hphase⟩ :=
    exists_band_retained_tube_phase_threshold realFar hW zero_lt_one
  obtain ⟨ratioFar, hphaseReady, hratio⟩ := exists_rate_ratio_half_gap_threshold Q phaseFar
  let far := enlargeCoupledFarThreshold ratioFar 1
  let e := min c 1 / 2
  have he : 0 < e := half_pos (lt_min hc zero_lt_one)
  have hec : e ≤ c := (half_le_self (lt_min hc zero_lt_one).le).trans (min_le_left _ _)
  have hehalf : e ≤ 1 / 2 := by dsimp only [e]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let d := G.sourcePrecision * e * Real.exp (-(1 / 4 : ℝ))
  have hd : 0 < d := mul_pos (mul_pos G.sourcePrecision_positive he) (Real.exp_pos _)
  refine ⟨d, hd, far, M, hM, hM64, fun i u h => hbase i u
    (hcosineReady i u (hrealReady i u (hphaseReady i u (raiseComparisonThreshold_ready_base h)))), ?_⟩
  intro i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z hz hready hmargin hslope hheight hsmall hactive
  let P := (A.test i).path
  let j := (G.packet i sign).sourceBand q
  let s := previousLevel p hp
  let T := P.referenceLog s z.re
  let g := P.referenceLog r z.re - T
  let L := P.rate s z.re
  let f := (((A.test i).geometry.determination sign j).logarithm r z).re
  have hband := (G.packet i sign).source_in_band q hactive
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hband.1
  have hrate (l : Fin m) : 0 < P.rate l z.re := (A.test i).geometry.rates_positive true l z.re
    (by rwa [(A.test i).geometry.common_start])
  have hrprevious : r ≤ s := by
    have hjp := (G.packet i sign).sourceBand_le q
    change r.val < ((G.packet i sign).sourceBand q).val at hrj
    change ((G.packet i sign).sourceBand q).val ≤ p.val at hjp
    change r.val ≤ p.val - 1
    omega
  have hratioReady := raiseComparisonThreshold_ready_base hready
  have hphaseCenter := hphaseReady i z.re hratioReady
  have hrealCenter := hrealReady i z.re hphaseCenter
  have hcosineCenter := hcosineReady i z.re hrealCenter
  have horder := referenceLog_antitone_of_enlarged_ready ratioFar zero_le_one hready
  have hg : 0 ≤ g := sub_nonneg.mpr (horder hrprevious)
  have hL1 : 1 ≤ L := by
    obtain ⟨a, ha, hexpr⟩ := A.speed_comparisons s
    have h := raiseComparisonThreshold_level hready ha
    rwa [hexpr] at h
  have hrealError := hreal i sign hp j r child z ((G.packet i sign).sourceBand_le q)
    hpchild hrprevious hr hpositive hchildbefore hband hrealCenter hmargin
    (hM64.trans hslope) hheight hsmall
  have hlogLower : T + 3 * g / 4 - 1 / 4 ≤ f := by
    have h := (abs_le.mp hrealError).1
    dsimp only [g, T, f, j, s, P] at *
    linarith only [h]
  have hexp : Real.exp (T - 1 / 4) ≤ Real.exp f :=
    Real.exp_le_exp.mpr (by linarith only [hlogLower, hg])
  have heOne : e ≤ 1 := hehalf.trans (by norm_num)
  have hsimple : e * Real.exp (T - 1 / 4) / L ≤ Real.exp f := by
    calc
      _ ≤ e * Real.exp (T - 1 / 4) := div_le_self (mul_nonneg he.le (Real.exp_pos _).le) hL1
      _ ≤ Real.exp (T - 1 / 4) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right heOne (Real.exp_pos (T - 1 / 4)).le
      _ ≤ _ := hexp
  have hbaseline : e * Real.exp (T - 1 / 4) / L ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    cases cosineNode with
    | none => exact hsimple
    | some l =>
      change _ ≤ Real.exp f * Real.cos _
      by_cases hjp : j < p
      · have hcos := hcosine i sign q l z hjp (hlater l rfl) hz hcosineCenter hactive
        have hrl : r < l := hrj.trans_le (hlater l rfl)
        have hrateOrder := (A.test i).geometry.real_rate_order sign j r l z.re hband.1 hrl
        have hrateRatio := hratio i r s z.re hu hratioReady hrprevious
        have hden : P.rate l z.re ≤ L * Real.exp (g / 2) := hrateOrder.le.trans hrateRatio
        have hcosPay : c / (L * Real.exp (g / 2)) ≤ Real.cos
            ((((A.test i).geometry.determination sign j).logarithm l z).im) :=
          (div_le_div_of_nonneg_left hc.le (hrate l) hden).trans hcos
        have hexpHalf : Real.exp (T - 1 / 4 + g / 2) ≤ Real.exp f :=
          Real.exp_le_exp.mpr (by linarith only [hlogLower, hg])
        calc
          _ ≤ c * Real.exp (T - 1 / 4) / L :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hec (Real.exp_pos _).le) (hrate s).le
          _ = Real.exp (T - 1 / 4 + g / 2) * (c / (L * Real.exp (g / 2))) := by
            rw [Real.exp_add]
            field_simp [(hrate s).ne', Real.exp_ne_zero (g / 2)]
          _ ≤ Real.exp f * (c / (L * Real.exp (g / 2))) :=
            mul_le_mul_of_nonneg_right hexpHalf (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left hcosPay (Real.exp_pos _).le
      · have hj : j = p := le_antisymm ((G.packet i sign).sourceBand_le q) (le_of_not_gt hjp)
        have hpl : p ≤ l := by
          calc
            p = j := hj.symm
            _ ≤ l := hlater l rfl
        have hphaseUnit := hphase i sign hp j l z ((G.packet i sign).sourceBand_le q) hpl
          hband hphaseCenter hslope hheight
        have hcos : (1 : ℝ) / 2 ≤ Real.cos
            ((((A.test i).geometry.determination sign j).logarithm l z).im) := by
          have h := abs_le.mp hphaseUnit
          nlinarith [Real.one_sub_sq_div_two_le_cos
            (x := (((A.test i).geometry.determination sign j).logarithm l z).im)]
        calc
          _ ≤ e * Real.exp (T - 1 / 4) := div_le_self (by positivity) hL1
          _ ≤ (1 / 2 : ℝ) * Real.exp f := mul_le_mul hehalf hexp (Real.exp_pos _).le (by norm_num)
          _ ≤ _ := by simpa only [mul_comm] using
            mul_le_mul_of_nonneg_left hcos (Real.exp_pos f).le
  have hcost := ((G.packet i sign).source q).cost_comparison z hband
    (far.packet_ready i z.re hready) hactive
  rw [hmechanism] at hcost
  have hbasenonneg : 0 ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z :=
    (div_pos (mul_pos he (Real.exp_pos _)) (hrate s)).le.trans hbaseline
  calc
    _ = G.sourcePrecision * (e * Real.exp (T - 1 / 4) / L) := by
      dsimp only [d, T, L, s, P]
      rw [show (A.test i).path.referenceLog (previousLevel p hp) z.re - 1 / 4 =
        (A.test i).path.referenceLog (previousLevel p hp) z.re + -(1 / 4 : ℝ) by ring, Real.exp_add]
      ring
    _ ≤ G.sourcePrecision *
        (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z :=
      mul_le_mul_of_nonneg_left hbaseline G.sourcePrecision_positive.le
    _ ≤ ((G.packet i sign).source q).costLower *
        (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z :=
      mul_le_mul_of_nonneg_right (G.source_cost i sign q) hbasenonneg
    _ ≤ _ := hcost

/-- The actual dependent preceding proxy changes only the common positive
coefficient in the small-reference cutoff rectangle bound. -/
theorem exists_small_reference_cutoffSource_preceding_proxy_bound
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ d : ℝ, 0 < d ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sign).sourceBand q)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism =
          .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → p ≤ child → ∀ z : ℂ,
          z ∈ coupledDomain (B.narrowing i).geometry sign p →
          PrecedingTubeAdmissible A p i hp →
          (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
          (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          (A.test i).path.referenceLog r z.re ≤
            Real.rpow ((A.test i).path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2) →
          ((G.packet i sign).source q).value z ≠ 0 →
          d * Real.exp (B.logarithm i (previousLevel p hp) z).re /
            (A.test i).path.rate (previousLevel p hp) z.re ≤
              ((G.packet i sign).source q).cost z := by
  obtain ⟨d₀, hd₀, costFar, Mc, hMc, hMc64, hbase, hcost⟩ :=
    exists_small_reference_cutoffSource_reference_bound Q base hW
  obtain ⟨far, Mg, hMg, hMg64, hcostReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible B Q costFar hW hε hεW
  let d := d₀ * Real.exp (-ε)
  let M := max Mc Mg
  refine ⟨d, mul_pos hd₀ (Real.exp_pos _), far, M,
    hMg.trans_le (le_max_right _ _), hMg64.trans (le_max_right _ _),
    fun i u h => hbase i u (hcostReady i u h), ?_⟩
  intro i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z hz hdep hstart hready hmargin hslope hheight hsmall hactive
  have hgeometryData := hgeometry i hp z hdep hstart hready hmargin
    ((le_max_right _ _).trans hslope) hheight
  have hsource := hcost i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z ((B.narrowing i).coupled_subset sign hz)
    (hcostReady i z.re hready) hmargin ((le_max_left _ _).trans hslope) hheight hsmall hactive
  have hre := (abs_le.mp hgeometryData.2.1).2
  have hexp : Real.exp (-ε) * Real.exp (B.logarithm i (previousLevel p hp) z).re ≤
      Real.exp ((A.test i).path.referenceLog (previousLevel p hp) z.re) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hre])
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) hgeometryData.1
  calc
    _ = d₀ * (Real.exp (-ε) * Real.exp (B.logarithm i (previousLevel p hp) z).re) /
        (A.test i).path.rate (previousLevel p hp) z.re := by dsimp only [d]; ring
    _ ≤ d₀ * Real.exp ((A.test i).path.referenceLog (previousLevel p hp) z.re) /
        (A.test i).path.rate (previousLevel p hp) z.re :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hd₀.le) hrate.le
    _ ≤ _ := hsource

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_half_exp_gap_ge_one_add_polylog_bound
#print axioms Hilbert16.Separation.exists_rate_ratio_half_gap_threshold
#print axioms Hilbert16.Separation.exists_small_reference_cutoffSource_reference_bound
#print axioms Hilbert16.Separation.exists_small_reference_cutoffSource_preceding_proxy_bound
