import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagChart
/-! # Sizes of the scales on the outer leading fringe -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A fixed multiple of a high enough exponential dominates any constant times a fixed power of
`1 + L`: `exp L / (C (1 + L)^p)` eventually exceeds any prescribed value. -/
private theorem fringe_exp_div_pow_ge (p : ℕ) (C' B : ℝ) (hC' : 0 < C') :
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
  exact (le_max_left B 0).trans (hstep.trans (hprod.trans hEq.le))

/-- At the leading node of a band, beyond a threshold depending only on the constants, the scale
at a fringe point has real part at least `M`, and its modulus is at most the square of `1 +` its
real part. -/
private theorem fringe_lead_scale {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {i : Fin m} {z : ℂ} {Bx M : ℝ} (hBx1 : 1 ≤ Bx)
    (hz : z ∈ (G.room sign i).fringe)
    (hε : G.error.value z.re ≤ 1 / 10)
    (hCb : G.constant ≤ Bx)
    (hL : Real.exp (1 / 10) ≤ Real.exp (P.referenceLog i z.re) /
      (Bx ^ 2 * (1 + P.referenceLog i z.re) ^ 10))
    (hM : M ≤ Real.exp (P.referenceLog i z.re) / (Bx * (1 + P.referenceLog i z.re) ^ 5)) :
    M ≤ ((G.determination sign i).scale i z).re ∧
      ‖(G.determination sign i).scale i z‖ ≤ (1 + ((G.determination sign i).scale i z).re) ^ 2 := by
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
  have hnorm : ‖(G.determination sign i).scale i z‖ ≤
      ((G.determination sign i).scale i z).re ^ 2 := by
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
  refine ⟨hM.trans hZi_lb, hnorm.trans ?_⟩
  nlinarith [hone]

/-- On the fringe of the outer leading band `i` of every test of a controlled family of the plan,
beyond one threshold of the family (logarithm, gap and error comparisons): the chart scales at the
test input are the scales of the band determination; the leading real part is at least `M`;
`‖Z_i‖ ≤ (1 + Re Z_i)^2`; scales of nodes from `i` on decrease by the factor `D` and are at
least `M` in modulus; later scales have positive real parts with total at most `Re Z_i / sw`.

Proof sketch: as `layer_leadFringe_scales` and the `hG`, `hZpos`, `hsumZ_le`, `hratio_l` steps of
`layer_leadFringe_clock` (`OneRateLayers/Pending/LeadFringeScales.lean:986`,
`Pending/LeadFringeClock.lean:349–922`), with the chart extension `additiveChartExtension G`.
Scales: `flagScales_input_eq_scale_local` (`PrefixValues.lean:2111`) with the background clause of
`hrooms i'` (`ChartTestRooms`, first conjunct). Positivity and the side bound: `retained_buffer`,
`side_buffer` (`Blueprint/FlagGeometry.lean:336–343`), `reference_positive`. Moduli:
`‖Z_l‖ = exp (Re log_l)`, `angular_real` (`|Re log_l − f_l| ≤ error`); the threshold contains
`(.logarithm l, log M + 1)` for every `l` (`T.logarithm_comparisons`), all gaps
`(gapExpression a c, log D + 1)` (`allGapComparisons_local`-style, `T.gap_comparisons`) and the
error comparison `(.logarithm last, exp U)` with `error ≤ 1/10` beyond `U`
(`T.geometry_error.tends_zero`, `smallest_log`). Leading real part: `inward_buffer` gives
`exp f_i / (C' (1 + f_i)^5) ≤ Re Z_i` with `C' := max 1 T.commonBound` (`geometry_bound`,
`sidePower_upper`), so `M ≤ Re Z_i` and `‖Z_i‖ ≤ exp (f_i + 1) ≤ (1 + Re Z_i)^2` once `f_i` is beyond a
threshold depending on `M`, `C'` (as `exists_exp_div_pow_ge` in `LeadFringeClock.lean`).
Source: `02-flags.tex:581–634`; `07-regular.tex:449–457`. -/
theorem additive_leadFringe_moduli (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (sign : Bool) (M D : ℝ) :
    ∃ H₀ : RateThreshold m, (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i' z, z ∈ ((T.test i').geometry.room sign (additiveOuterLeadNode hmodel G)).fringe →
        H₀.Ready (T.test i').path z.re →
        (∀ l, flagScales (additiveChartExtension G) ((T.test i').input z) l =
          ((T.test i').geometry.determination sign (additiveOuterLeadNode hmodel G)).scale l z) ∧
        M ≤ (flagScales (additiveChartExtension G) ((T.test i').input z)
          (additiveOuterLeadNode hmodel G)).re ∧
        ‖flagScales (additiveChartExtension G) ((T.test i').input z) (additiveOuterLeadNode hmodel G)‖ ≤
          (1 + (flagScales (additiveChartExtension G) ((T.test i').input z)
            (additiveOuterLeadNode hmodel G)).re) ^ 2 ∧
        (∀ a' c' : Fin m, additiveOuterLeadNode hmodel G ≤ a' → a' < c' →
          D * ‖flagScales (additiveChartExtension G) ((T.test i').input z) c'‖ ≤
            ‖flagScales (additiveChartExtension G) ((T.test i').input z) a'‖) ∧
        (∀ l : Fin m, additiveOuterLeadNode hmodel G ≤ l →
          M ≤ ‖flagScales (additiveChartExtension G) ((T.test i').input z) l‖) ∧
        (∀ l : Fin m, additiveOuterLeadNode hmodel G < l →
          0 < (flagScales (additiveChartExtension G) ((T.test i').input z) l).re) ∧
        (T.test i').geometry.sideWeight *
            (∑ l ∈ Finset.univ.filter (fun l : Fin m => additiveOuterLeadNode hmodel G < l),
              (flagScales (additiveChartExtension G) ((T.test i').input z) l).re) ≤
          (flagScales (additiveChartExtension G) ((T.test i').input z)
            (additiveOuterLeadNode hmodel G)).re := by
  set lead : Fin m := additiveOuterLeadNode hmodel G with hlead
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) lead.isLt
  obtain ⟨last, hlastv⟩ : ∃ last : Fin m, last.val = m - 1 := ⟨⟨m - 1, by omega⟩, rfl⟩
  obtain ⟨Bx, hBx1, hBxC⟩ : ∃ Bx : ℝ, 1 ≤ Bx ∧ T.commonBound ≤ Bx :=
    ⟨max 1 T.commonBound, le_max_left _ _, le_max_right _ _⟩
  have hBxpos : 0 < Bx := lt_of_lt_of_le one_pos hBx1
  obtain ⟨Ue, hUe⟩ : ∃ U : ℝ, ∀ u ≥ U, T.geometry_error.value u ≤ 1 / 10 := by
    obtain ⟨U, hU⟩ := Filter.mem_atTop_sets.mp
      (T.geometry_error.tends_zero (Iic_mem_nhds (by norm_num : (0:ℝ) < 1 / 10)))
    exact ⟨U, fun u hu => hU u hu⟩
  obtain ⟨Tl, hTl⟩ : ∃ Tl : ℝ, ∀ L : ℝ, Tl ≤ L →
      Real.exp (1 / 10) ≤ Real.exp L / (Bx ^ 2 * (1 + L) ^ 10) ∧
        M ≤ Real.exp L / (Bx * (1 + L) ^ 5) := by
    obtain ⟨T10, -, hT10⟩ :=
      fringe_exp_div_pow_ge 10 (Bx ^ 2) (Real.exp (1 / 10)) (pow_pos hBxpos 2)
    obtain ⟨T5, -, hT5⟩ := fringe_exp_div_pow_ge 5 Bx M hBxpos
    exact ⟨max T10 T5, fun L hL =>
      ⟨hT10 L ((le_max_left _ _).trans hL), hT5 L ((le_max_right _ _).trans hL)⟩⟩
  obtain ⟨cM, hcM⟩ : ∃ c : ℝ, c = Real.log (max M 1) + 1 := ⟨_, rfl⟩
  obtain ⟨gL, hgL⟩ : ∃ g : ℝ, g = Real.log D + 1 / 5 := ⟨_, rfl⟩
  obtain ⟨Hlist, hHlist⟩ : ∃ L : List (RateExpression m × ℝ),
      L = [(RateExpression.logarithm lead, Tl), (RateExpression.logarithm last, Real.exp Ue)] ++
        (List.finRange m).map
          (fun l : Fin m => ((RateExpression.logarithm l, cM) : RateExpression m × ℝ)) ++
        allGapComparisons m gL := ⟨_, rfl⟩
  have memLead : ((RateExpression.logarithm lead, Tl) : RateExpression m × ℝ) ∈ Hlist := by
    rw [hHlist]
    exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have memLast : ((RateExpression.logarithm last, Real.exp Ue) : RateExpression m × ℝ) ∈ Hlist := by
    rw [hHlist]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ List.mem_cons_self))
  have memLog : ∀ j : Fin m,
      ((RateExpression.logarithm j, cM) : RateExpression m × ℝ) ∈ Hlist := by
    intro j
    rw [hHlist]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem
        (f := fun l : Fin m => ((RateExpression.logarithm l, cM) : RateExpression m × ℝ))
        (List.mem_finRange j)))
  have memGap : ∀ a c : Fin m, a < c →
      ((gapExpression a c, gL) : RateExpression m × ℝ) ∈ Hlist := by
    intro a c hac
    rw [hHlist]
    exact List.mem_append_right _ (mem_allGapComparisons_local.mpr ⟨a, c, hac, rfl⟩)
  refine ⟨⟨Hlist⟩, ?_, ?_⟩
  · intro e he
    have he' : e ∈ Hlist := he
    rw [hHlist] at he'
    rcases List.mem_append.mp he' with he' | he'
    · rcases List.mem_append.mp he' with he' | he'
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he'
        rcases he' with rfl | rfl
        · obtain ⟨t', ht', hte⟩ := T.logarithm_comparisons lead
          exact ⟨t', ht', hte.symm⟩
        · obtain ⟨t', ht', hte⟩ := T.logarithm_comparisons last
          exact ⟨t', ht', hte.symm⟩
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp he'
        obtain ⟨t', ht', hte⟩ := T.logarithm_comparisons j
        exact ⟨t', ht', hte.symm⟩
    · obtain ⟨a', c', hac, rfl⟩ := mem_allGapComparisons_local.mp he'
      obtain ⟨t', ht', hte⟩ := T.gap_comparisons a' c' hac
      exact ⟨t', ht', hte.symm⟩
  · intro i' z hz hR
    obtain ⟨hbgC, -⟩ := hrooms i'
    have hzD : z ∈ ((T.test i').geometry.room sign lead).domain := hz.1
    have hstart : (T.test i').path.start < z.re := by
      have h1 : ((T.test i').geometry.room sign lead).start < z.re := hzD.1
      rw [(T.test i').geometry.common_start] at h1
      exact lt_of_le_of_lt (T.test i').geometry.path_start h1
    have hsmall : (T.test i').path.smallestNode = last := by
      apply Fin.ext
      have hh := (T.test i').path.smallest_last
      rw [hlastv]
      omega
    have hLastR : Real.exp Ue ≤ (T.test i').path.referenceLog last z.re := hR _ memLast
    have hUe_le : Ue ≤ z.re := by
      rw [← hsmall, (T.test i').path.smallest_log z.re hstart, Real.exp_le_exp] at hLastR
      exact hLastR
    have herr : (T.test i').geometry.error.value z.re ≤ 1 / 10 :=
      (T.geometry_error_bound i' z.re ((T.test i').cut_le_re_of_mem_room hzD)).trans (hUe z.re hUe_le)
    have hLeadR : Tl ≤ (T.test i').path.referenceLog lead z.re := hR _ memLead
    obtain ⟨hL10, hM5⟩ := hTl _ hLeadR
    obtain ⟨hMlead, hnormLead⟩ := fringe_lead_scale (T.test i').geometry hBx1 hz herr
      ((T.geometry_bound i').trans hBxC) hL10 hM5
    have hZnorm : ∀ l : Fin m,
        ‖((T.test i').geometry.determination sign lead).scale l z‖ =
          Real.exp (((T.test i').geometry.determination sign lead).logarithm l z).re :=
      fun l => by simp only [BandDetermination.scale, Complex.norm_exp]
    have hscale : ∀ l, flagScales (additiveChartExtension G) ((T.test i').input z) l =
        ((T.test i').geometry.determination sign lead).scale l z := fun l =>
      flagScales_input_eq_scale_local (additiveChartExtension G) (T.test i') hzD
        (hbgC sign lead z hzD) l
    refine ⟨hscale, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hscale lead]
      exact hMlead
    · rw [hscale lead]
      exact hnormLead
    · intro a' c' ha hac
      rw [hscale c', hscale a']
      by_cases hD : D ≤ 0
      · nlinarith [norm_nonneg (((T.test i').geometry.determination sign lead).scale c' z),
          norm_nonneg (((T.test i').geometry.determination sign lead).scale a' z)]
      · have hDpos : 0 < D := not_le.mp hD
        have hgapR : gL ≤ (T.test i').path.referenceLog a' z.re +
            -1 * (T.test i').path.referenceLog c' z.re := hR _ (memGap a' c' hac)
        have hA := abs_le.mp ((T.test i').geometry.angular_real sign lead a' z ha hzD)
        have hC := abs_le.mp
          ((T.test i').geometry.angular_real sign lead c' z (ha.trans hac.le) hzD)
        have hkey : Real.log D +
            (((T.test i').geometry.determination sign lead).logarithm c' z).re ≤
            (((T.test i').geometry.determination sign lead).logarithm a' z).re := by
          linarith [hA.1, hC.2, herr, hgapR, hgL]
        rw [hZnorm c', hZnorm a']
        calc D * Real.exp (((T.test i').geometry.determination sign lead).logarithm c' z).re
            = Real.exp (Real.log D +
                (((T.test i').geometry.determination sign lead).logarithm c' z).re) := by
              rw [Real.exp_add, Real.exp_log hDpos]
          _ ≤ Real.exp (((T.test i').geometry.determination sign lead).logarithm a' z).re :=
              Real.exp_le_exp.mpr hkey
    · intro l hl
      rw [hscale l, hZnorm l]
      have hcl : cM ≤ (T.test i').path.referenceLog l z.re := hR _ (memLog l)
      have hA := abs_le.mp ((T.test i').geometry.angular_real sign lead l z hl hzD)
      have hmax : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      calc M ≤ max M 1 := le_max_left _ _
        _ = Real.exp (Real.log (max M 1)) := (Real.exp_log hmax).symm
        _ ≤ Real.exp (((T.test i').geometry.determination sign lead).logarithm l z).re :=
            Real.exp_le_exp.mpr (by linarith [hA.1, hcl, hcM, herr])
    · intro l hl
      rw [hscale l]
      have hLpos : 0 < 1 + (T.test i').path.referenceLog l z.re := by
        have := (T.test i').geometry.reference_positive sign lead l z.re hzD.1
        linarith
      have hpos : 0 < (T.test i').path.scale l z.re /
          (1 + (T.test i').path.referenceLog l z.re) ^ (T.test i').geometry.bufferPower :=
        div_pos (Real.exp_pos _) (pow_pos hLpos _)
      exact lt_of_lt_of_le hpos ((T.test i').geometry.retained_buffer sign lead l z hl.le hzD)
    · simp only [hscale]
      have hside := (T.test i').geometry.side_buffer sign lead z hz
      have hL0 : 0 ≤ (T.test i').path.referenceLog lead z.re := by
        have := (T.test i').geometry.reference_positive sign lead lead z.re hzD.1
        linarith
      have hextra : 0 ≤ (T.test i').path.scale lead z.re /
          ((T.test i').geometry.constant * Real.rpow ((T.test i').path.referenceLog lead z.re)
            ((T.test i').geometry.sidePower + 1)) :=
        div_nonneg (Real.exp_pos _).le
          (mul_nonneg (T.test i').geometry.constant_positive.le (Real.rpow_nonneg hL0 _))
      linarith [hside, hextra]

end Hilbert16.AdditiveA
