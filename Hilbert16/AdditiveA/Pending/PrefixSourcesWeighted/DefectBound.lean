import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.BandSourceDominance
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffNodes
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.DefectIndependent
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.EarlyFreeDefect
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.FreeInputDeriv
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.OrdinaryInputDeriv
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.PathDefectChain
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.Retest.PrefixSupport
/-!
# The anti-Cauchy–Riemann defects of the bin-weighted prefix values

On a weighted band the prefix value is a sum over fixed-factor bins of the outer clock
(`16 Re outerLeadLog`), of the inner clock, or of both, of holomorphic truncations at a frozen anchor
and a frozen optimal order. The anti-Cauchy–Riemann defect, with any fixed requested derivative and
in any direction, is a sum over neighbouring bins of derivatives of the bin weights times differences
of neighbouring truncations; these differences are `e^{-c|Q|}` or `e^{-c|q|}` while the corresponding
clock is active (`X.fringe_anchor_difference`, the optimal-order Gevrey tails, `X.inner_formal`).
Since `|Q| ≍ e^{Re f_i}` and `|q| ≍ e^{Re f_l}`, the defect is bounded by the simple costs of the
cutoff nodes of the band.
Source: `06-additive.tex:1436–1460,1519–1550`; `04-calculus.tex:101–127`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}


/-- Readiness for the logarithm comparison of the last node places the point beyond a given time. -/
private theorem ready_re_ge {R : PacketRequest m n k b} {T : PacketTest F n b R} (hm : 0 < m)
    {H : RateThreshold m} (u₀ : ℝ)
    (hH : ((RateExpression.logarithm ⟨m - 1, by omega⟩, Real.exp u₀) : RateExpression m × ℝ) ∈
      H.comparisons)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    (hready : H.Ready T.path z.re) : u₀ ≤ z.re := by
  have h := hready _ hH
  have hlast : T.path.smallestNode = ⟨m - 1, by omega⟩ := by
    apply Fin.ext
    have := T.path.smallest_last
    simp only
    omega
  have hstart : T.path.start < z.re := by
    have h1 := hz.1
    rw [T.geometry.common_start] at h1
    exact lt_of_le_of_lt T.geometry.path_start h1
  have hlog := T.path.smallest_log z.re hstart
  rw [hlast] at hlog
  change Real.exp u₀ ≤ T.path.referenceLog ⟨m - 1, by omega⟩ z.re at h
  rw [hlog] at h
  exact Real.exp_le_exp.mp h

/-- The scale mass from a band on is at most `m` times a bound of each of its terms. -/
private theorem chartScaleMass_le_of_terms {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (x : ComplexSpace (n + k)) (j : Fin m) (A : ℝ)
    (h : ∀ l : Fin m, j ≤ l → |(flagScales E x l).re| + logPlusNorm (flagScales E x l) ≤ A)
    (hA : 0 ≤ A) : chartScaleMass E x j.val ≤ m * A := by
  classical
  unfold chartScaleMass
  calc (∑ l ∈ Finset.univ.filter (fun l : Fin m => j.val ≤ l.val),
        (|(flagScales E x l).re| + logPlusNorm (flagScales E x l)))
      ≤ ∑ _l ∈ Finset.univ.filter (fun l : Fin m => j.val ≤ l.val), A :=
        Finset.sum_le_sum fun l hl => h l (Fin.le_def.mpr (Finset.mem_filter.mp hl).2)
    _ = ((Finset.univ.filter (fun l : Fin m => j.val ≤ l.val)).card : ℝ) * A := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ m * A := by
        gcongr
        have := Finset.card_le_univ (Finset.univ.filter (fun l : Fin m => j.val ≤ l.val))
        simp only [Fintype.card_fin] at this
        exact_mod_cast this

/-- The anti-Cauchy–Riemann defects of the post-lead prefix labels on the weighted bands are
exponentially small in the simple costs `exp (Re f_r)` of the cutoff nodes `r` of the band, with
every requested derivative and in every direction, on the whole band room beyond a threshold.
Source: `06-additive.tex:1436–1460,1519–1550`; `04-calculus.tex:101–127`. -/
theorem additivePrefix_weightedDefect_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (hT : T.Covers
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (hE : ∀ i, ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α →
        additiveWeightedBand hmodel G j.val →
        ∀ w ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
        ∀ dir z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w dir z‖ ≤
            K * ∑ r ∈ cutoffNodes F j, Real.exp (-(c₀ *
              Real.exp (((T.test i).geometry.determination sign j).logarithm r z).re)) := by
  classical
  have hm : 0 < m := additiveMap_nodes_pos hmodel G
  have hside : ∀ i (u : Fin m) (hu : u ∉ Set.range F.freeNode),
      dominanceSideWeight (F.coefficient u)
        ⟨flagFirstIndex (F.coefficient u),
          flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hu).1⟩ ≤
        (T.test i).geometry.sideWeight := by
    intro i u hu
    let Pinit := buildInitialPlan_local
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G)) R'
    have hwplan : additivePrefixSideWeight hmodel X G word Pinit.working ≤
        (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight :=
      le_max_right _ _
    exact (additivePrefixSideWeight_bounds hmodel X G word Pinit.working
      (hwplan.trans (T.test i).side_weight_guard)).2.2.2.2.1 u hu
  obtain ⟨c₁, B, hc₁, hB, K₁, H₁, hH₁, hind⟩ :=
    additivePrefix_weightedDefect_independent hmodel X G word R' T seed E' hT hrooms hE
  obtain ⟨ψ₄, H₄, hH₄, hdom⟩ := chart_sourceDominance_band (additiveChartExtension G) T hrooms hside
  obtain ⟨A₀, B₀, hA₀, hB₀, Hf, hHf, hfree⟩ := chart_freeInput_deriv (additiveChartExtension G) T hrooms
  obtain ⟨ψo, Ho, hHo, hord⟩ := chart_ordinaryInput_deriv (additiveChartExtension G) T hrooms hside
  have hlim : Tendsto (fun u => (B + B₀) * m * ψ₄.value u + ψo.value u) atTop (nhds 0) := by
    simpa using (ψ₄.tends_zero.const_mul ((B + B₀) * m)).add ψo.tends_zero
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, ∀ u ≥ u₀, (B + B₀) * m * ψ₄.value u + ψo.value u ≤ c₁ / 2 :=
    Filter.eventually_atTop.mp (hlim.eventually (Iic_mem_nhds (half_pos hc₁)))
  let last : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨tL, htL, htL1⟩ := T.logarithm_comparisons last
  let eL : RateExpression m × ℝ := (RateExpression.logarithm last, Real.exp u₀)
  set K₂ : ℝ := max K₁ 1 * max A₀ 1 with hK₂
  have hK₂1 : 1 ≤ K₂ := one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _)
  have hNpos : (0 : ℝ) < ((n + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  refine ⟨c₁ / 2, half_pos hc₁, ((n + k + 1 : ℕ) : ℝ) * K₂,
    ⟨eL :: (((H₁.comparisons ++ H₄.comparisons) ++ Hf.comparisons) ++ Ho.comparisons)⟩, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.mem_append] at he
    rcases he with he | ((he | he) | he) | he
    · exact ⟨tL, htL, by rw [he, htL1]⟩
    · exact hH₁ e he
    · exact hH₄ e he
    · exact hHf e he
    · exact hHo e he
  intro K H hK hH
  have hL' : eL ∈ H.comparisons := hH eL List.mem_cons_self
  have h1 : ∀ e ∈ H₁.comparisons, e ∈ H.comparisons := fun e he =>
    hH e (by simp only [List.mem_cons, List.mem_append]; exact Or.inr (Or.inl (Or.inl (Or.inl he))))
  have h4 : ∀ e ∈ H₄.comparisons, e ∈ H.comparisons := fun e he =>
    hH e (by simp only [List.mem_cons, List.mem_append]; exact Or.inr (Or.inl (Or.inl (Or.inr he))))
  have hf : ∀ e ∈ Hf.comparisons, e ∈ H.comparisons := fun e he =>
    hH e (by simp only [List.mem_cons, List.mem_append]; exact Or.inr (Or.inl (Or.inr he)))
  have ho : ∀ e ∈ Ho.comparisons, e ∈ H.comparisons := fun e he =>
    hH e (by simp only [List.mem_cons, List.mem_append]; exact Or.inr (Or.inr he))
  set K' : ℝ := K / ((n + k + 1 : ℕ) : ℝ) with hK'def
  have hK'K : K' * ((n + k + 1 : ℕ) : ℝ) = K := by
    rw [hK'def]; field_simp
  have hK'big : K₂ ≤ K' := by
    rw [hK'def, le_div_iff₀ hNpos]
    nlinarith
  have hK₁K' : K₁ * max A₀ 1 ≤ K' := le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by positivity)) hK'big
  have hK'0 : 0 ≤ K' := le_trans (by linarith) hK'big
  set K'' : ℝ := K' / max A₀ 1 with hK''def
  have hA1 : 0 < max A₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK₁K'' : K₁ ≤ K'' := by rw [hK''def, le_div_iff₀ hA1]; exact hK₁K'
  have hK''0 : 0 ≤ K'' := div_nonneg hK'0 hA1.le
  have hK''K' : K'' * max A₀ 1 = K' := by rw [hK''def]; field_simp
  have hK₀K : 0 ≤ K := by nlinarith
  intro i sign j α hα hp hb w hw dir z hz admitted hready
  have hu : u₀ ≤ z.re := ready_re_ge hm u₀ hL' hz hready
  have hsmall := hu₀ z.re hu
  set S := flagScales (additiveChartExtension G) ((T.test i).input z) with hS
  have hU : ∀ r, Real.exp (((T.test i).geometry.determination sign j).logarithm r z).re = ‖S r‖ := by
    intro r
    rw [hS, flagScales_input_eq_scale (additiveChartExtension G) (T.test i) hz
      ((hrooms i).1 sign j z hz) r, BandDetermination.scale, Complex.norm_exp]
  simp only [hU]
  set mass := chartScaleMass (additiveChartExtension G) ((T.test i).input z) j.val with hmass
  -- absorption at one cutoff node
  have habs : ∀ r ∈ cutoffNodes F j, ∀ B₁ ψc : ℝ, 0 ≤ B₁ → B₁ ≤ B₀ → 0 ≤ ψc →
      ψc ≤ ψo.value z.re →
      Real.exp (B * mass) * Real.exp (-(c₁ * ‖S r‖)) *
          (Real.exp (B₁ * mass) * Real.exp (ψc * ‖S r‖)) ≤
        Real.exp (-(c₁ / 2 * ‖S r‖)) := by
    intro r hr B₁ ψc hB₁ hB₁' hψc0 hψc
    have hdomr := hdom H h4 i sign j r hr z hz hready
    have hm4 : mass ≤ m * (ψ₄.value z.re * ‖S r‖) :=
      chartScaleMass_le_of_terms (additiveChartExtension G) ((T.test i).input z) j _ hdomr
        (mul_nonneg (ψ₄.nonnegative _) (norm_nonneg _))
    have hmass0 : 0 ≤ mass := chartScaleMass_nonneg _ _ _
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hUr : 0 ≤ ‖S r‖ := norm_nonneg _
    have hBB : (B + B₁) * mass ≤ (B + B₀) * m * ψ₄.value z.re * ‖S r‖ := by
      have h1' : (B + B₁) * mass ≤ (B + B₀) * mass :=
        mul_le_mul_of_nonneg_right (by linarith) hmass0
      have h2' := mul_le_mul_of_nonneg_left hm4 (add_nonneg hB hB₀)
      nlinarith
    have h3' := mul_le_mul_of_nonneg_right hsmall hUr
    have h4' := mul_le_mul_of_nonneg_right hψc hUr
    nlinarith
  -- the independent bound at a coordinate, against each node
  have hindc : ∀ c : Fin (n + k), ∀ (A₁ B₁ ψc : ℝ), 0 ≤ A₁ → A₁ ≤ max A₀ 1 → 0 ≤ B₁ → B₁ ≤ B₀ →
      0 ≤ ψc → ψc ≤ ψo.value z.re →
      ∀ a : ℂ, (∀ r ∈ cutoffNodes F j,
        ‖a‖ ≤ A₁ * (Real.exp (B₁ * mass) * Real.exp (ψc * ‖S r‖))) →
      ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w (.independent c) z‖ * ‖a‖ ≤
        K' * ∑ r ∈ cutoffNodes F j, Real.exp (-(c₁ / 2 * ‖S r‖)) := by
    intro c A₁ B₁ ψc hA₁ hA₁' hB₁ hB₁' hψc0 hψc a ha
    have hD := hind K'' H hK₁K'' h1 i sign j α hα hp hb w hw c z hz admitted hready
    simp only [hU] at hD
    have hsum0' : 0 ≤ ∑ r ∈ cutoffNodes F j, Real.exp (-(c₁ / 2 * ‖S r‖)) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    calc ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w (.independent c) z‖ * ‖a‖
        ≤ (K'' * Real.exp (B * mass) * ∑ r ∈ cutoffNodes F j, Real.exp (-(c₁ * ‖S r‖))) * ‖a‖ :=
          mul_le_mul_of_nonneg_right hD (norm_nonneg _)
      _ = K'' * ∑ r ∈ cutoffNodes F j, Real.exp (B * mass) * Real.exp (-(c₁ * ‖S r‖)) * ‖a‖ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ => by ring
      _ ≤ K'' * ∑ r ∈ cutoffNodes F j, A₁ * Real.exp (-(c₁ / 2 * ‖S r‖)) := by
          apply mul_le_mul_of_nonneg_left _ hK''0
          refine Finset.sum_le_sum fun r hr => ?_
          calc Real.exp (B * mass) * Real.exp (-(c₁ * ‖S r‖)) * ‖a‖
              ≤ Real.exp (B * mass) * Real.exp (-(c₁ * ‖S r‖)) *
                  (A₁ * (Real.exp (B₁ * mass) * Real.exp (ψc * ‖S r‖))) :=
                mul_le_mul_of_nonneg_left (ha r hr) (by positivity)
            _ = A₁ * (Real.exp (B * mass) * Real.exp (-(c₁ * ‖S r‖)) *
                  (Real.exp (B₁ * mass) * Real.exp (ψc * ‖S r‖))) := by ring
            _ ≤ A₁ * Real.exp (-(c₁ / 2 * ‖S r‖)) :=
                mul_le_mul_of_nonneg_left (habs r hr B₁ ψc hB₁ hB₁' hψc0 hψc) hA₁
      _ = (K'' * A₁) * ∑ r ∈ cutoffNodes F j, Real.exp (-(c₁ / 2 * ‖S r‖)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ K' * ∑ r ∈ cutoffNodes F j, Real.exp (-(c₁ / 2 * ‖S r‖)) := by
          apply mul_le_mul_of_nonneg_right _ hsum0'
          rw [← hK''K']
          exact mul_le_mul_of_nonneg_left hA₁' hK''0
  have hsum0 : 0 ≤ ∑ r ∈ cutoffNodes F j, Real.exp (-(c₁ / 2 * ‖S r‖)) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  cases dir with
  | independent c =>
      have := hindc c 1 0 0 zero_le_one (le_max_right _ _) le_rfl hB₀ le_rfl (ψo.nonnegative _) 1
        (fun r _ => by simp)
      rw [norm_one, mul_one] at this
      calc _ ≤ K' * ∑ r ∈ cutoffNodes F j, Real.exp (-(c₁ / 2 * ‖S r‖)) := this
        _ ≤ K * ∑ r ∈ cutoffNodes F j, Real.exp (-(c₁ / 2 * ‖S r‖)) := by
            apply mul_le_mul_of_nonneg_right _ hsum0
            rw [← hK'K]
            have : (1 : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
            nlinarith
  | path =>
      rw [liftedDefect_path_eq_sum ((E' i).raw sign ⟨j.castSucc, α⟩)
        ((E' i).domain_open sign ⟨j.castSucc, α⟩) admitted
        (differentiableAt_test_input_local (T.test i) hz) w]
      have hterm : ∀ c : Fin (n + k),
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w (.independent c) z *
              starRingEnd ℂ (deriv (fun ζ => (T.test i).input ζ c) z)‖ ≤
            K' * ∑ r ∈ cutoffNodes F j, Real.exp (-(c₁ / 2 * ‖S r‖)) := by
        intro c
        rw [norm_mul, Complex.norm_conj]
        have hlog : ∀ a : ℂ, ‖a‖ ≤ Real.exp (logPlusNorm a) := fun a => by
          unfold logPlusNorm
          rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
          exact le_max_right _ _
        refine Fin.addCases (fun q => ?_) (fun q => ?_) c
        · -- ordinary coordinate
          have hfun : (fun ζ => (T.test i).input ζ (Fin.castAdd k q)) =
              fun ζ => (T.test i).ordinary.value ζ q := by
            funext ζ; simp [PacketTest.input, Fin.append_left]
          rw [hfun]
          refine hindc _ 1 0 (ψo.value z.re) zero_le_one (le_max_right _ _) le_rfl hB₀
            (ψo.nonnegative _) le_rfl _ ?_
          intro r hr
          rw [zero_mul, Real.exp_zero, one_mul, one_mul]
          exact (hlog _).trans (Real.exp_le_exp.mpr (hord H ho i sign j r hr z hz hready q))
        · by_cases hq : (F.freeNode q).val < j.val
          · rw [additivePrefix_earlyFreeDefect_zero_on_domain hmodel X G word (E' i) sign j α hp w q hq admitted,
              norm_zero, zero_mul]
            exact mul_nonneg hK'0 hsum0
          · have hfun : (fun ζ => (T.test i).input ζ (Fin.natAdd n q)) =
                fun ζ => Complex.exp ((T.test i).path.freeLog ζ q) := by
              funext ζ; simp [PacketTest.input, Fin.append_right]
            rw [hfun]
            refine hindc _ A₀ B₀ 0 hA₀ (le_max_left _ _) hB₀ le_rfl le_rfl (ψo.nonnegative _) _ ?_
            intro r hr
            rw [zero_mul, Real.exp_zero, mul_one]
            exact hfree H hf i sign j z hz hready q (Fin.le_def.mpr (Nat.le_of_not_lt hq))
      calc ‖∑ c : Fin (n + k), liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w (.independent c) z *
              starRingEnd ℂ (deriv (fun ζ => (T.test i).input ζ c) z)‖
          ≤ ∑ c : Fin (n + k), ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w (.independent c) z *
              starRingEnd ℂ (deriv (fun ζ => (T.test i).input ζ c) z)‖ := norm_sum_le _ _
        _ ≤ ∑ _c : Fin (n + k), K' * ∑ r ∈ cutoffNodes F j, Real.exp (-(c₁ / 2 * ‖S r‖)) :=
            Finset.sum_le_sum fun c _ => hterm c
        _ = ((n + k : ℕ) : ℝ) * (K' * ∑ r ∈ cutoffNodes F j, Real.exp (-(c₁ / 2 * ‖S r‖))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ K * ∑ r ∈ cutoffNodes F j, Real.exp (-(c₁ / 2 * ‖S r‖)) := by
            rw [← hK'K, mul_assoc]
            have hX : 0 ≤ K' * ∑ r ∈ cutoffNodes F j, Real.exp (-(c₁ / 2 * ‖S r‖)) :=
              mul_nonneg hK'0 hsum0
            have : ((n + k : ℕ) : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
            calc ((n + k : ℕ) : ℝ) * (K' * ∑ r ∈ cutoffNodes F j, Real.exp (-(c₁ / 2 * ‖S r‖)))
                ≤ ((n + k + 1 : ℕ) : ℝ) * (K' * ∑ r ∈ cutoffNodes F j,
                    Real.exp (-(c₁ / 2 * ‖S r‖))) := mul_le_mul_of_nonneg_right this hX
              _ = _ := by ring

end Hilbert16.AdditiveA
