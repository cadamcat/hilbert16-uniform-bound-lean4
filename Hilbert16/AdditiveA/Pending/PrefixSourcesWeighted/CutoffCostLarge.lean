import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffNodes
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.Retest.PrefixSupport
/-!
# The simple cost of a cutoff node is large

At a ready point of the room of band `j` and a cutoff node `r` of the band, the leading term of the
dependency identity of `r` keeps half its real part (`chart_primary_dominance`, the row of `r` leads at
`σ(r) ≥ j`), and the retained buffer bounds that real part below by `e^{L_σ}/(1 + L_σ)^b` with
`L_σ ≥ L_last = e^u`. So `log |Z_r| = Re f_r` is at least a doubly exponential function of `u`.
Source: `06-additive.tex:1458–1495`; `02-flags.tex:581–727`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- The logarithm of the simple cost of a cutoff node exceeds both `e^u ≥ 1` and the reference logarithm
of the first node of its row. This is the core of `chart_cutoffCost_large`, whose proof sketch applies.
Source: `06-additive.tex:1458–1495`; `02-flags.tex:581–727`. -/
theorem chart_cutoffLog_large {R : PacketRequest m n k b} {ι : Type} (E : FlagChartExtension C)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ i, ChartTestRooms E (T.test i))
    (hside : ∀ i (u : Fin m) (hu : u ∉ Set.range F.freeNode),
      dominanceSideWeight (F.coefficient u)
        ⟨flagFirstIndex (F.coefficient u),
          flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hu).1⟩ ≤
        (T.test i).geometry.sideWeight) :
    ∃ H₀ : RateThreshold m,
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ H : RateThreshold m, (∀ e ∈ H₀.comparisons, e ∈ H.comparisons) →
      ∀ i sign (j r : Fin m) (hr : r ∈ cutoffNodes F j) z,
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
        1 ≤ Real.exp z.re ∧
        Real.exp z.re ≤ Real.log ‖flagScales E ((T.test i).input z) r‖ ∧
        (T.test i).path.referenceLog ⟨flagFirstIndex (F.coefficient r),
            flagFirstIndex_lt_of_pos_local
              (dependent_coeff_pos_local (mem_cutoffNodes.mp hr).2.1).1⟩ z.re ≤
          Real.log ‖flagScales E ((T.test i).input z) r‖ := by
  classical
  set M : ℝ := T.commonBound with hM
  have hM0 : 0 < M := T.commonBound_positive
  set p : ℕ := max T.bufferBound T.polylogBound with hp
  set N : ℕ := R.taylorOrder with hN
  set V : ℝ := M * M with hV
  have hV0 : 0 ≤ V := by positivity
  set Cbg : ℝ := M * ∑ h ∈ Finset.range (N + 1), V ^ h + M * V ^ (N + 1) with hCbg
  -- the backgrounds are bounded on the rooms
  have hbg : ∀ i sign (j l : Fin m) z, z ∈ ((T.test i).geometry.room sign j).domain →
      ‖((T.test i).geometry.determination sign j).background z l‖ ≤ Cbg := by
    intro i sign j l z hz
    set BC := T.backgroundControl i sign j l with hBCdef
    have hzBC : z ∈ BC.domain :=
      T.background_domain i sign j l ⟨hz, (T.test i).cut_le_re_of_mem_room hz⟩
    have hval : BC.value z = ((T.test i).geometry.determination sign j).background z l :=
      T.background_value i sign j l hz
    have hzeq : ((z.re : ℂ) + Complex.I * (z.im : ℂ)) = z := by
      rw [mul_comm]; exact Complex.re_add_im z
    have hmem : ((z.re : ℂ) + Complex.I * (z.im : ℂ)) ∈ BC.domain := by rw [hzeq]; exact hzBC
    have hcmp : ‖BC.value ((z.re : ℂ) + Complex.I * (z.im : ℂ)) -
        realTaylor N BC.reference z.re z.im‖ ≤ BC.constant * |z.im| ^ (N + 1 - 0) :=
      BC.comparison 0 (Nat.zero_le _) z.re z.im hmem
    rw [hzeq, hval, Nat.sub_zero] at hcmp
    have hBC : BC.constant ≤ M := T.background_bound i sign j l
    have him : |z.im| ≤ V := by
      have hw := (T.test i).geometry.angular_width sign j z hz
      have hstart : ((T.test i).geometry.room sign j).start < z.re := hz.1
      have hrate := ((T.test i).geometry.real_rate_bounds sign j j z.re hstart).1
      have hL := (T.test i).geometry.reference_positive sign j j z.re hstart
      have hc0 := (T.test i).geometry.constant_positive
      have hcM : (T.test i).geometry.constant ≤ M := T.geometry_bound i
      have h1 : 1 / (T.test i).geometry.constant ≤ (T.test i).path.rate j z.re :=
        le_trans (div_le_div_of_nonneg_right hL.le hc0.le) hrate
      have hrate_pos : 0 < (T.test i).path.rate j z.re :=
        lt_of_lt_of_le (one_div_pos.mpr hc0) h1
      have h2 : (T.test i).geometry.constant / (T.test i).path.rate j z.re ≤
          (T.test i).geometry.constant * (T.test i).geometry.constant := by
        rw [div_le_iff₀ hrate_pos]
        have h3 := mul_le_mul_of_nonneg_left h1 (mul_pos hc0 hc0).le
        have h4 : (T.test i).geometry.constant * (T.test i).geometry.constant *
            (1 / (T.test i).geometry.constant) = (T.test i).geometry.constant := by
          field_simp
        linarith
      exact hw.trans (h2.trans (mul_le_mul hcM hcM hc0.le hM0.le))
    have hTay : ‖realTaylor N BC.reference z.re z.im‖ ≤
        M * ∑ h ∈ Finset.range (N + 1), V ^ h := by
      unfold realTaylor
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
      have hjet : ‖realJet h BC.reference z.re‖ ≤ BC.constant :=
        BC.real_jet_bound h (by have := Finset.mem_range.mp hh; omega) z.re ⟨z.im, hmem⟩
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
      have hfact : (1 : ℝ) ≤ (h.factorial : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero h)
      have hpow : |z.im| ^ h ≤ V ^ h := pow_le_pow_left₀ (abs_nonneg _) him h
      have hdiv : |z.im| ^ h / (h.factorial : ℝ) ≤ V ^ h :=
        (div_le_self (by positivity) hfact).trans hpow
      calc |z.im| ^ h / (h.factorial : ℝ) * ‖realJet h BC.reference z.re‖ ≤ V ^ h * M :=
            mul_le_mul hdiv (hjet.trans hBC) (norm_nonneg _) (by positivity)
        _ = M * V ^ h := mul_comm _ _
    have hrem : BC.constant * |z.im| ^ (N + 1) ≤ M * V ^ (N + 1) :=
      mul_le_mul hBC (pow_le_pow_left₀ (abs_nonneg _) him _) (by positivity) hM0.le
    have := norm_sub_norm_le (((T.test i).geometry.determination sign j).background z l)
      (realTaylor N BC.reference z.re z.im)
    rw [hCbg]
    linarith
  -- the data of one dependent node
  have hper : ∀ r : Fin m, ∀ hr : r ∉ Set.range F.freeNode,
      ∃ d : RateThreshold m × ℝ, (∀ e ∈ d.1.comparisons, ChartComparison e) ∧ 1 ≤ d.2 ∧
        (∀ x : ℝ, d.2 ≤ x → x + Cbg <
          F.coefficient r ⟨flagFirstIndex (F.coefficient r),
            flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hr).1⟩ / 2 *
            (Real.exp x / (1 + x) ^ p)) ∧
        ∀ i sign (j : Fin m) z, j ≤ ⟨flagFirstIndex (F.coefficient r),
            flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hr).1⟩ →
          z ∈ ((T.test i).geometry.room sign j).domain → d.1.Ready (T.test i).path z.re →
          F.coefficient r ⟨flagFirstIndex (F.coefficient r),
              flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hr).1⟩ / 2 *
            (((T.test i).geometry.determination sign j).scale ⟨flagFirstIndex (F.coefficient r),
              flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hr).1⟩ z).re ≤
          (∑ l, (F.coefficient r l : ℂ) *
            ((T.test i).geometry.determination sign j).scale l z).re := by
    intro r hr
    set σ : Fin m := ⟨flagFirstIndex (F.coefficient r),
      flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hr).1⟩ with hσ
    have hcσ : 0 < F.coefficient r σ := flagFirstIndex_pos_local (dependent_coeff_pos_local hr).1
    have hlow : ∀ l, l < σ → F.coefficient r l = 0 := fun l hl => by
      simpa using flagFirstIndex_zero_of_lt_local (ν := F.coefficient r) l.isLt (Fin.lt_def.mp hl)
    obtain ⟨H, hH, hdom⟩ := chart_primary_dominance (C := C) (n := n) (b := b)
      (F.coefficient r) σ hcσ hlow M p T.geometry_error
    obtain ⟨T₀, hT₀, hT₀b⟩ := exp_div_pow_linear_bound_local (half_pos hcσ) zero_le_one Cbg p
    refine ⟨(H, T₀), hH, hT₀, fun x hx => by simpa using hT₀b x hx, ?_⟩
    intro i sign j z hj hz hready
    exact hdom E (T.test i).errorFromStart (hrooms i) (hside i r hr) (T.geometry_bound i)
      ((T.buffer_bound i).trans (le_max_left _ _)) ((T.polylog_bound i).trans (le_max_right _ _))
      (T.errorFromStart_error_le i) sign j z hj hz hready
  choose d hd using hper
  let dr : Fin m → RateThreshold m × ℝ := fun r =>
    if h : r ∈ Set.range F.freeNode then (⟨[]⟩, 1) else d r h
  have hdr_one : ∀ r, 1 ≤ (dr r).2 := by
    intro r
    simp only [dr]
    split_ifs with h
    · exact le_rfl
    · exact (hd r h).2.1
  have hdr_chart : ∀ r, ∀ e ∈ (dr r).1.comparisons, ChartComparison e := by
    intro r
    simp only [dr]
    split_ifs with h
    · intro e he; simp at he
    · exact (hd r h).1
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    exact ⟨⟨[]⟩, fun e he => by simp at he, fun _ _ _ _ j => j.elim0⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  set Tmax : ℝ := ∑ r, (dr r).2 with hTmax
  have hTmax_ge : ∀ r, (dr r).2 ≤ Tmax := fun r =>
    Finset.single_le_sum (f := fun r => (dr r).2) (fun r _ => (zero_le_one.trans (hdr_one r)))
      (Finset.mem_univ r)
  have hTmax1 : 1 ≤ Tmax := (hdr_one last).trans (hTmax_ge last)
  let e₀ : RateExpression m × ℝ := (RateExpression.logarithm last, Tmax)
  have hchart_T : ∀ e : RateExpression m × ℝ, ChartComparison e →
      ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases he with ⟨a, ha⟩ | ⟨a, c, hac, ha⟩
    · obtain ⟨t, ht, ht1⟩ := T.logarithm_comparisons a
      exact ⟨t, ht, by rw [ha, ht1]⟩
    · obtain ⟨t, ht, ht1⟩ := T.gap_comparisons a c hac
      exact ⟨t, ht, by rw [ha, ht1]⟩
  refine ⟨⟨e₀ :: (allGapComparisons m 0 ++
    (List.finRange m).flatMap (fun r => (dr r).1.comparisons))⟩, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.mem_append] at he
    rcases he with he | he | he
    · exact hchart_T e (Or.inl ⟨last, by rw [he]⟩)
    · obtain ⟨a, c, hac, rfl⟩ := mem_allGapComparisons_local.mp he
      exact hchart_T _ (Or.inr ⟨a, c, hac, rfl⟩)
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp he
      exact hchart_T e (hdr_chart r e hr)
  intro H hH i sign j r hr z hz hready
  obtain ⟨hrj, hrfree, hrzero⟩ := mem_cutoffNodes.mp hr
  set σ : Fin m := ⟨flagFirstIndex (F.coefficient r),
    flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hrfree).1⟩ with hσ
  have hcσ : 0 < F.coefficient r σ :=
    flagFirstIndex_pos_local (dependent_coeff_pos_local hrfree).1
  have hjσ : j ≤ σ := by
    by_contra hlt
    exact hcσ.ne' (hrzero σ (not_le.mp hlt))
  have hdrr : dr r = d r hrfree := by simp only [dr, dif_neg hrfree]
  obtain ⟨-, hT₀1, hT₀, hdom⟩ := hd r hrfree
  have hready_r : (d r hrfree).1.Ready (T.test i).path z.re := by
    intro e he
    refine hready e (hH e (List.mem_cons_of_mem _ (List.mem_append_right _ ?_)))
    exact List.mem_flatMap.mpr ⟨r, List.mem_finRange r, by rw [hdrr]; exact he⟩
  have hdomr := hdom i sign j z hjσ hz hready_r
  set P := (T.test i).path with hP
  set u := z.re with hu
  have hstart : P.start < u := by
    have h1 := hz.1
    rw [(T.test i).geometry.common_start] at h1
    exact lt_of_le_of_lt (T.test i).geometry.path_start h1
  have hlast : P.smallestNode = last := by
    apply Fin.ext
    have := P.smallest_last
    simp only [last]
    omega
  have hLlast : P.referenceLog last u = Real.exp u := by
    rw [← hlast]; exact P.smallest_log u hstart
  have hTmax_le : Tmax ≤ Real.exp u := by
    have h := hready e₀ (hH e₀ List.mem_cons_self)
    change Tmax ≤ P.referenceLog last u at h
    rwa [hLlast] at h
  have hLσ : Real.exp u ≤ P.referenceLog σ u := by
    rcases lt_or_eq_of_le (show σ ≤ last from Fin.le_def.mpr (by simp only [last]; omega))
      with hlt | heq
    · have hg : ((gapExpression σ last, (0 : ℝ)) : RateExpression m × ℝ) ∈
          allGapComparisons m 0 := mem_allGapComparisons_local.mpr ⟨σ, last, hlt, rfl⟩
      have h := hready _ (hH _ (List.mem_cons_of_mem _ (List.mem_append_left _ hg)))
      simp only [gapExpression, RateExpression.eval] at h
      rw [hLlast] at h
      linarith
    · rw [heq, hLlast]
  have hLT : (d r hrfree).2 ≤ P.referenceLog σ u := by
    have := hTmax_ge r
    rw [hdrr] at this
    linarith
  have hL1 : 1 < P.referenceLog σ u :=
    (T.test i).geometry.reference_positive sign j σ u hz.1
  have hbuf := (T.test i).geometry.retained_buffer sign j σ z hjσ hz
  have hpow : (1 + P.referenceLog σ u) ^ (T.test i).geometry.bufferPower ≤
      (1 + P.referenceLog σ u) ^ p :=
    pow_le_pow_right₀ (by linarith) ((T.buffer_bound i).trans (le_max_left _ _))
  have hscaleσ : Real.exp (P.referenceLog σ u) / (1 + P.referenceLog σ u) ^ p ≤
      (((T.test i).geometry.determination sign j).scale σ z).re := by
    refine le_trans ?_ hbuf
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos (by linarith) _) hpow
  have hgrow := hT₀ _ hLT
  -- the real part of the logarithm of `r`
  set X := (((T.test i).geometry.determination sign j).logarithm r z).re with hX
  have hdep := ((T.test i).geometry.determination sign j).dependency_identity z
    ((T.test i).geometry.domain_inside sign j hz) r hrfree
  have hXeq : X = (∑ l, (F.coefficient r l : ℂ) *
      ((T.test i).geometry.determination sign j).scale l z).re +
      (((T.test i).geometry.determination sign j).background z r).re := by
    rw [hX, hdep, Complex.add_re]
    rfl
  have hbgr := hbg i sign j r z hz
  have hbgre : -Cbg ≤ (((T.test i).geometry.determination sign j).background z r).re := by
    have := Complex.abs_re_le_norm (((T.test i).geometry.determination sign j).background z r)
    have := neg_abs_le (((T.test i).geometry.determination sign j).background z r).re
    linarith
  have hXbig : Real.exp u ≤ X := by
    have h1 : F.coefficient r σ / 2 * (Real.exp (P.referenceLog σ u) /
        (1 + P.referenceLog σ u) ^ p) ≤ F.coefficient r σ / 2 *
        (((T.test i).geometry.determination sign j).scale σ z).re :=
      mul_le_mul_of_nonneg_left hscaleσ (by positivity)
    rw [hXeq]
    linarith
  have hnorm : ‖flagScales E ((T.test i).input z) r‖ = Real.exp X := by
    rw [flagScales_input_eq_scale E (T.test i) hz ((hrooms i).1 sign j z hz) r,
      BandDetermination.scale, Complex.norm_exp]
  have hXσ : P.referenceLog σ u ≤ X := by
    have h1 : F.coefficient r σ / 2 * (Real.exp (P.referenceLog σ u) /
        (1 + P.referenceLog σ u) ^ p) ≤ F.coefficient r σ / 2 *
        (((T.test i).geometry.determination sign j).scale σ z).re :=
      mul_le_mul_of_nonneg_left hscaleσ (by positivity)
    rw [hXeq]
    linarith
  rw [hnorm, Real.log_exp]
  exact ⟨hTmax1.trans hTmax_le, hXbig, hXσ⟩

/-- The simple cost of a cutoff node and its logarithm are dominated by one vanishing modulus.

Proof sketch. Let `σ := flagFirstIndex (F.coefficient r)`, `j ≤ σ` (`mem_cutoffNodes`). With `c :=
F.coefficient r`, `chart_primary_dominance c σ` (`ChartRoomGeometry.lean:235`; its side-weight premise is `hside r`,
`M := T.commonBound`, `p := max T.bufferBound T.polylogBound`, `ε := T.geometry_error`) gives
`c σ / 2 · Re S_σ ≤ Re (∑ c_l S_l)` on room `j`; the dependency identity
(`dependency_identity`, `flagScales_input_eq_scale`) gives `Re f_r = Re (∑ c_l S_l) + Re bg_r`, and the
chart background is bounded on the plan ball (`ChartTestRooms` first clause; the background controls
`T.background_bound`, or analyticity of `E.background` on the compact closure). `retained_buffer` gives
`Re S_σ ≥ e^{L_σ}/(1 + L_σ)^b` and gap thresholds give `L_σ ≥ L_last = e^u` (`smallest_log`); `x ↦ e^x/(1+x)^b` is
increasing for `x ≥ b`. So `Re f_r ≥ Φ(u) := c_min e^{e^u}/(2(1 + e^u)^p) − C` where `c_min` is the least leading
coefficient of the dependent rows. Take `ψ u := (1 + Φ(u)) e^{-Φ(u)}` for large `u` (`ψ := max …` made
nonnegative and tending to `0`): `1 ≤ ψ ‖S_r‖` and `logPlusNorm S_r = Re f_r ≤ ψ ‖S_r‖` since `x e^{-x}` decreases.
Source: `06-additive.tex:1458–1495`; `02-flags.tex:581–727`. -/
theorem chart_cutoffCost_large {R : PacketRequest m n k b} {ι : Type} (E : FlagChartExtension C)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ i, ChartTestRooms E (T.test i))
    (hside : ∀ i (u : Fin m) (hu : u ∉ Set.range F.freeNode),
      dominanceSideWeight (F.coefficient u)
        ⟨flagFirstIndex (F.coefficient u),
          flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hu).1⟩ ≤
        (T.test i).geometry.sideWeight) :
    ∃ ψ : VanishingModulus, ∃ H₀ : RateThreshold m,
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ H : RateThreshold m, (∀ e ∈ H₀.comparisons, e ∈ H.comparisons) →
      ∀ i sign (j r : Fin m), r ∈ cutoffNodes F j → ∀ z,
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
        1 ≤ ψ.value z.re * ‖flagScales E ((T.test i).input z) r‖ ∧
        logPlusNorm (flagScales E ((T.test i).input z) r) ≤
          ψ.value z.re * ‖flagScales E ((T.test i).input z) r‖ := by
  classical
  let ψ : VanishingModulus :=
    { value := fun u => Real.exp u * Real.exp (-Real.exp u)
      nonnegative := fun u => by positivity
      tends_zero := by
        have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp Real.tendsto_exp_atTop
        simpa [Function.comp_def, pow_one] using h }
  obtain ⟨H₀, hH₀, hlog⟩ := chart_cutoffLog_large E T hrooms hside
  refine ⟨ψ, H₀, hH₀, fun H hH i sign j r hr z hz hready => ?_⟩
  obtain ⟨he1, hXbig, -⟩ := hlog H hH i sign j r hr z hz hready
  set u := z.re with hu
  set Sn := ‖flagScales E ((T.test i).input z) r‖ with hSn
  set X := Real.log Sn with hX
  have hSpos : 0 < Sn := by
    by_contra hneg
    have h0 : Sn = 0 := le_antisymm (not_lt.mp hneg) (norm_nonneg _)
    have : X = 0 := by rw [hX, h0, Real.log_zero]
    linarith
  have hnorm : Sn = Real.exp X := (Real.exp_log hSpos).symm
  have hψ : ψ.value u = Real.exp u * Real.exp (-Real.exp u) := rfl
  rw [hψ, hnorm]
  have hkey : Real.exp u * (1 + (X - Real.exp u)) ≤
      Real.exp u * Real.exp (-Real.exp u) * Real.exp X := by
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have := Real.add_one_le_exp (X - Real.exp u)
    have heq : -Real.exp u + X = X - Real.exp u := by ring
    rw [heq]
    linarith
  constructor
  · have h0 : 0 ≤ X - Real.exp u := by linarith
    nlinarith
  · have hX0 : 0 < X := by linarith
    have hlp : logPlusNorm (flagScales E ((T.test i).input z) r) = X := by
      unfold logPlusNorm
      rw [← hSn, hnorm, max_eq_right (Real.one_le_exp hX0.le), Real.log_exp]
    rw [hlp]
    have h0 : 0 ≤ X - Real.exp u := by linarith
    nlinarith

end Hilbert16.AdditiveA
