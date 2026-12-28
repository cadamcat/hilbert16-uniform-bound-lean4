import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.FirstChildRealTaylor
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.RawScaleTaylor
import Hilbert16.Separation.ReferenceChildRates
/-!
In the small-reference regime, logarithmic child-rate bounds and the
actual gap-rate estimates make the real Taylor error arbitrarily small
relative to one plus the reference gap. The first-order background
remainder is retained throughout. Source: §3, lines 988–997.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- Every fixed polynomial in one plus the logarithm is eventually
smaller than any positive multiple of its argument. -/
theorem exists_polylog_linear_threshold {D ε : ℝ} (hD : 0 < D)
    (hε : 0 < ε) (N : ℕ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → D * (1 + Real.log T) ^ N ≤ ε * T := by
  let δ := ε / (D * 2 ^ N)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨U, hU⟩ := eventually_atTop.mp ((Real.isLittleO_pow_log_id_atTop (n := N)).bound hδ)
  refine ⟨max 1 (max (Real.exp 1) U), le_max_left _ _, ?_⟩
  intro T hT
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hTe : Real.exp 1 ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTU : U ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hlog : 1 ≤ Real.log T := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hTe
  have hb := hU T hTU
  simp only [id_eq] at hb
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _),
    Real.norm_of_nonneg (zero_le_one.trans hT1)] at hb
  have hpow : (1 + Real.log T) ^ N ≤ 2 ^ N * Real.log T ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith only [hlog]) (by linarith only [hlog]) N
  have hδeq : D * 2 ^ N * δ = ε := by dsimp only [δ]; field_simp
  calc
    _ ≤ D * (2 ^ N * Real.log T ^ N) := mul_le_mul_of_nonneg_left hpow hD.le
    _ = (D * 2 ^ N) * Real.log T ^ N := by ring
    _ ≤ (D * 2 ^ N) * (δ * T) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ε * T := by rw [← mul_assoc, hδeq]

/-- Tube height, a relative child-rate bound and a gap-relative owning
rate bound control all three terms of the real Taylor estimate. -/
theorem real_taylor_error_le_of_tube_budgets {K W H η v L rate child g E : ℝ}
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hH : 0 ≤ H) (hη : 0 ≤ η) (hL : 0 < L)
    (hrate : 0 ≤ rate) (hchild : 0 ≤ child) (hg : 0 ≤ g)
    (hheight : |v| ≤ 2 * W / L) (hrateBound : rate ≤ L * (1 + g))
    (hchildBound : child ≤ η * L) (hunit : 1 ≤ η * L) (herror : E ≤ η) :
    6 * K * v ^ 2 * rate * child + 6 * E * |v| * rate + H * |v| ≤
      (24 * K * W ^ 2 + 12 * W + 2 * W * H) * η * (1 + g) := by
  have hg1 : 0 ≤ 1 + g := by linarith only [hg]
  have hvL := (le_div_iff₀ hL).mp hheight
  have hvr : |v| * rate ≤ 2 * W * (1 + g) := by
    calc
      _ ≤ |v| * (L * (1 + g)) := mul_le_mul_of_nonneg_left hrateBound (abs_nonneg _)
      _ = (|v| * L) * (1 + g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hvL hg1
  have hvc : |v| * child ≤ 2 * W * η := by
    calc
      _ ≤ |v| * (η * L) := mul_le_mul_of_nonneg_left hchildBound (abs_nonneg _)
      _ = (|v| * L) * η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hvL hη
  have hquad : v ^ 2 * rate * child ≤ 4 * W ^ 2 * η * (1 + g) := by
    calc
      _ = (|v| * rate) * (|v| * child) := by rw [← sq_abs v]; ring
      _ ≤ (2 * W * (1 + g)) * (2 * W * η) :=
        mul_le_mul hvr hvc (mul_nonneg (abs_nonneg _) hchild) (by positivity)
      _ = _ := by ring
  have hlinear : E * |v| * rate ≤ η * (2 * W * (1 + g)) := by
    rw [mul_assoc]
    exact mul_le_mul herror hvr (mul_nonneg (abs_nonneg _) hrate) hη
  have hv : |v| ≤ 2 * W * η := by
    calc
      _ ≤ |v| * (η * L) := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hunit (abs_nonneg v)
      _ = (|v| * L) * η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hvL hη
  have hbg : H * |v| ≤ (2 * W * H) * η * (1 + g) := by
    have hfirst := mul_le_mul_of_nonneg_left hv hH
    have hsecond := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + g by linarith only [hg])
      (show 0 ≤ (2 * W * H) * η by positivity)
    nlinarith only [hfirst, hsecond]
  have hquadPay := mul_le_mul_of_nonneg_left hquad (show 0 ≤ 6 * K by positivity)
  have hlinearPay := mul_le_mul_of_nonneg_left hlinear (by norm_num : (0 : ℝ) ≤ 6)
  nlinarith only [hquadPay, hlinearPay, hbg]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual real gap-rate upper bound uses one common coefficient and
power for every pair of indices in the controlled family. -/
theorem rate_gap_le_common_polylog (Q : CoupledQuantitativeControl G)
    {i : ι} {r s : Fin m} {u : ℝ} (hu : (A.test i).geometry.commonStart < u)
    (hrs : r < s) (hg : 1 ≤ (A.test i).path.referenceLog r u - (A.test i).path.referenceLog s u) :
    (A.test i).path.rate r u - (A.test i).path.rate s u ≤
      A.commonBound * ((A.test i).path.referenceLog r u - (A.test i).path.referenceLog s u) *
        (1 + Real.log ((A.test i).path.referenceLog r u - (A.test i).path.referenceLog s u)) ^
          Q.polylogPower := by
  let g := (A.test i).path.referenceLog r u - (A.test i).path.referenceLog s u
  have hroom : ((A.test i).geometry.room true r).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hraw := ((A.test i).geometry.real_gap_bounds true r r s u hroom hrs).2
  have hlog := Real.log_nonneg hg
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log g by linarith only [hlog])
    (Q.polylog_bound i)
  calc
    _ ≤ (A.test i).geometry.constant * g *
        (1 + Real.log g) ^ (A.test i).geometry.polylogPower := hraw
    _ ≤ A.commonBound * g * (1 + Real.log g) ^ (A.test i).geometry.polylogPower :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (A.geometry_bound i) (zero_le_one.trans hg))
        (pow_nonneg (by linarith only [hlog]) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow
      (mul_nonneg A.commonBound_positive.le (zero_le_one.trans hg))

/-- The small-reference split bounds the actual gap speed by the
reference gap times a polynomial in the later reference logarithm. -/
theorem rate_le_comparison_of_small_reference (Q : CoupledQuantitativeControl G)
    {i : ι} {r s : Fin m} {u : ℝ} (hu : (A.test i).geometry.commonStart < u)
    (hrs : r < s) (hg : 1 ≤ (A.test i).path.referenceLog r u - (A.test i).path.referenceLog s u)
    (hT : 1 ≤ (A.test i).path.referenceLog s u)
    (hsmall : (A.test i).path.referenceLog r u ≤
      Real.rpow ((A.test i).path.referenceLog s u) ((3 : ℝ) / 2)) :
    (A.test i).path.rate r u ≤ (A.test i).path.rate s u +
      (A.commonBound * 2 ^ Q.polylogPower) *
        ((A.test i).path.referenceLog r u - (A.test i).path.referenceLog s u) *
          (1 + Real.log ((A.test i).path.referenceLog s u)) ^ Q.polylogPower := by
  have hgap := rate_gap_le_common_polylog Q hu hrs hg
  have hsmallGap : (A.test i).path.referenceLog r u - (A.test i).path.referenceLog s u ≤
      Real.rpow ((A.test i).path.referenceLog s u) ((3 : ℝ) / 2) := by
    linarith only [hsmall, hT]
  have h := child_rate_le_log_comparison_of_three_halves hg hT
    (mul_nonneg A.commonBound_positive.le (zero_le_one.trans hg)) hgap hsmallGap
  nlinarith only [h]

/-- Every prescribed relative tolerance for an original dependent real
logarithm holds on one common forward threshold throughout the small-reference
part of the preceding tube. Original start and band admission stay explicit. -/
theorem exists_small_reference_real_error_threshold (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (j r child : Fin m) (z : ℂ),
        j ≤ p → p ≤ child → r ≤ previousLevel p hp → r ∉ Set.range F.freeNode →
        0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
        z ∈ ((A.test i).geometry.room sign j).domain →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        64 * W ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        (A.test i).path.referenceLog r z.re ≤
          Real.rpow ((A.test i).path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2) →
        |(((A.test i).geometry.determination sign j).logarithm r z).re -
            (A.test i).path.referenceLog r z.re| ≤
          ε * (1 + ((A.test i).path.referenceLog r z.re -
            (A.test i).path.referenceLog (previousLevel p hp) z.re)) := by
  let K : ℝ := (8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)
  let H : ℝ := (R.taylorOrder + 2 : ℝ) * A.commonBound
  let cost : ℝ := 24 * K * W ^ 2 + 12 * W + 2 * W * H
  have hB : 0 < A.commonBound := A.commonBound_positive
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hH : 0 ≤ H := mul_nonneg (by positivity) A.commonBound_positive.le
  have hcost : 0 ≤ cost := by dsimp only [cost]; positivity
  let η := ε / (1 + cost)
  have hη : 0 < η := div_pos hε (by positivity)
  have hηeq : η * (1 + cost) = ε := div_mul_cancel₀ _ (by positivity)
  have hηcost : cost * η ≤ ε := by nlinarith only [hηeq, hη.le]
  obtain ⟨taylor, hbase, htaylor⟩ := exists_band_dependent_first_child_real_error_threshold Q base
  obtain ⟨D, hD, rates, htaylorReady, hrates⟩ := exists_dependent_child_log_rate_threshold Q taylor
  let Dc := D * 2 ^ (Q.polylogPower + 1)
  have hDc : 0 < Dc := mul_pos hD (by positivity)
  obtain ⟨Tg, hTg, hgapScalar⟩ := exists_polylog_linear_threshold
    (D := A.commonBound ^ 2 * 2 ^ Q.polylogPower) (by positivity) zero_lt_one Q.polylogPower
  obtain ⟨Tc, hTc, hchildScalar⟩ := exists_polylog_linear_threshold
    (D := A.commonBound * Dc) (mul_pos A.commonBound_positive hDc) hη (Q.polylogPower + 1)
  obtain ⟨U, hU⟩ := eventually_atTop.mp ((rawScaleTaylorError A).tends_zero.eventually (gt_mem_nhds hη))
  let level := max 1 (max Tg (max Tc (1 / η)))
  let numerical := enlargeCoupledFarThreshold rates level
  obtain ⟨far, hnumericalReady, hfloor⟩ := exists_coupled_threshold_real_floor numerical U
  refine ⟨far, fun i u h => hbase i u
    (htaylorReady i u (raiseComparisonThreshold_ready_base (hnumericalReady i u h))), ?_⟩
  intro i sign hp j r child z hjp hpchild hrprevious hr hpositive hbefore hz hready hmargin hslope hheight hsmall
  let P := (A.test i).path
  let s := previousLevel p hp
  let T := P.referenceLog s z.re
  let g := P.referenceLog r z.re - T
  let L := P.rate s z.re
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hnum := hnumericalReady i z.re hready
  have hrateReady := raiseComparisonThreshold_ready_base hnum
  have hlogfloor (l : Fin m) : level ≤ P.referenceLog l z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons l
    have h := raiseComparisonThreshold_level hnum he
    rwa [hexpr] at h
  have hspeedfloor (l : Fin m) : level ≤ P.rate l z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons l
    have h := raiseComparisonThreshold_level hnum he
    rwa [hexpr] at h
  have hlogone (l : Fin m) : 1 ≤ P.referenceLog l z.re := (le_max_left _ _).trans (hlogfloor l)
  have hT1 : 1 ≤ T := hlogone s
  have hTgFloor : Tg ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans (hlogfloor s)
  have hTcFloor : Tc ≤ T :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (hlogfloor s)
  have hηspeed : 1 / η ≤ L :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (hspeedfloor s)
  have hrate (l : Fin m) : 0 < P.rate l z.re := (A.test i).geometry.rates_positive true l z.re
    (by rwa [(A.test i).geometry.common_start])
  have hclock : T ≤ A.commonBound * L := by
    have hlow := ((A.test i).geometry.real_rate_bounds true s s z.re
      (by rwa [(A.test i).geometry.common_start])).1
    have h := (div_le_iff₀ (A.test i).geometry.constant_positive).mp hlow
    exact h.trans (by simpa only [mul_comm] using
      mul_le_mul_of_nonneg_right (A.geometry_bound i) (hrate s).le)
  have hgapFloor (hrs : r < s) : 1 ≤ g := by
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons r s hrs
    have h := raiseComparisonThreshold_level hnum he
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    have hl : 1 ≤ level := le_max_left _ _
    dsimp only [g, T, P]
    linarith only [h, hl]
  have hg : 0 ≤ g := by
    rcases lt_or_eq_of_le hrprevious with hrs | hrs
    · exact zero_le_one.trans (hgapFloor hrs)
    · simp only [g, T, s, hrs, sub_self, le_refl]
  have hgapCoefficient : A.commonBound * 2 ^ Q.polylogPower * (1 + Real.log T) ^ Q.polylogPower ≤ L := by
    have hscalar := hgapScalar T hTgFloor
    rw [one_mul] at hscalar
    apply (mul_le_mul_iff_right₀ A.commonBound_positive).mp
    nlinarith only [hscalar, hclock]
  have howning : P.rate r z.re ≤ L * (1 + g) := by
    rcases lt_or_eq_of_le hrprevious with hrs | hrs
    · have h := rate_le_comparison_of_small_reference Q hu hrs (hgapFloor hrs) hT1 hsmall
      have hpay := mul_le_mul_of_nonneg_right hgapCoefficient hg
      dsimp only [g, T, L, s, P] at *
      nlinarith only [h, hpay]
    · simp only [g, T, L, s, hrs, sub_self, add_zero, mul_one, le_refl]
  have hchildPoly := child_rate_le_log_comparison_of_three_halves
    (hlogone r) hT1 hD.le (hrates i r child z.re hu hrateReady hr hpositive hbefore) hsmall
  have hchildBound : P.rate child z.re ≤ η * L := by
    apply (mul_le_mul_iff_right₀ A.commonBound_positive).mp
    calc
      _ ≤ A.commonBound * (Dc * (1 + Real.log T) ^ (Q.polylogPower + 1)) :=
        mul_le_mul_of_nonneg_left hchildPoly A.commonBound_positive.le
      _ = (A.commonBound * Dc) * (1 + Real.log T) ^ (Q.polylogPower + 1) := by ring
      _ ≤ η * T := hchildScalar T hTcFloor
      _ ≤ η * (A.commonBound * L) := mul_le_mul_of_nonneg_left hclock hη.le
      _ = _ := by ring
  have hunit : 1 ≤ η * L := by
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hηspeed
  have herror : (rawScaleTaylorError A).value z.re ≤ η :=
    (hU z.re (hfloor i z.re ((A.test i).geometry.path_start.trans_lt hu).le hready).le).le
  have hsmallHeight : |z.im| ≤ 1 / (32 * P.rate p z.re) := by
    have h := (le_div_iff₀ (hrate p)).mp hslope
    dsimp only [precedingSlope, precedingGapSpeed] at h
    apply hheight.trans
    apply (div_le_div_iff₀ (hrate s) (mul_pos (by norm_num) (hrate p))).mpr
    nlinarith only [h, hrate p]
  have hactual := htaylor i sign j r child z hjp hpchild hr hbefore hz
    (htaylorReady i z.re hrateReady) hmargin hsmallHeight
  have hscalar := real_taylor_error_le_of_tube_budgets hK hW.le hH hη.le (hrate s)
    (hrate r).le (hrate child).le hg
    hheight howning hchildBound hunit herror
  have hpay := mul_le_mul_of_nonneg_right hηcost (show 0 ≤ 1 + g by linarith only [hg])
  exact hactual.trans (hscalar.trans (by simpa only [cost, g, T, s, P] using hpay))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_polylog_linear_threshold
#print axioms Hilbert16.Separation.real_taylor_error_le_of_tube_budgets
#print axioms Hilbert16.Separation.rate_gap_le_common_polylog
#print axioms Hilbert16.Separation.rate_le_comparison_of_small_reference
#print axioms Hilbert16.Separation.exists_small_reference_real_error_threshold
