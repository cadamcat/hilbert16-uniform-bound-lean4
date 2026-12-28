import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.BandSourceDominance
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffCostLarge
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffNodes
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.Retest.PrefixSupport
/-!
# Derivatives of the ordinary input coordinates along the path

The path direction of a source defect sees the derivative of the ordinary test along the path
(`liftedDefect_path_eq_sum`). The controlled families of the source have common bounds for the jets
and Taylor-error constants throughout each member's full forward domain (`04-calculus.tex:46–62`); on
the rooms past the family threshold the ordinary derivative has logarithmic size at most a multiple of
the room's own scale and entering cost, which is `o (U)` at a cutoff source.
Source: `04-calculus.tex:46–62`; `06-additive.tex:1519–1550`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- The ordinary-derivative clause of a controlled family on its rooms past its own threshold: the
logarithm of the ordinary derivative is at most a fixed multiple of the room's own scale and entering
cost. This is `OrdinaryRoomGrowth T.test T.threshold` (`Blueprint/PacketTests.lean:335`), unfolded.
Source: `04-calculus.tex:46–62`. -/
def ChartOrdinaryGrowth {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) : Prop :=
  ∃ K : ℝ, ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
    z ∈ ((T.test i).geometry.room sign j).domain → T.threshold.Ready (T.test i).path z.re →
    Real.log (max 1 ‖deriv (T.test i).ordinary.value z‖) ≤
      K * ((((T.test i).geometry.determination sign j).scale j z).re +
        (T.test i).path.enteringExceptional j)

/-- `chart_ordinaryInput_deriv` from the ordinary-derivative clause of the family.

Proof. `log⁺ |∂ q| ≤ log⁺ ‖∂ value‖ ≤ |K| (|Re Z_j| + E_j)`.
`chart_sourceDominance_band`, applied at `l = j` and `r ∈ cutoffNodes F j`, gives
`|Re Z_j| ≤ ψ U_r` on the whole band room. Its early-band case uses good-point anchoring and
phase-window bounds; it does not apply `angular_real` to node `r` on a later room.
For `E_j` (`j > r ≥ 0`): either `E_j ≤ C`, or `exceptional_large_speed` and `start_floor` give
`E_j ≤ log Λ_{j−1} + log C + startFloor`; `Λ_{j−1} ≤ Λ_r ≤ C L_r (1 + log L_r)^p` and
`L_r ≤ A e^{L_σ} + M` (`dependent_agreement`, the background reference bound) give
`log Λ_{j−1} ≤ C' + (1 + p) L_σ ≤ C' + (1 + p) log U_r` (`chart_cutoffLog_large`), and
`log U_r ≥ e^u` turns `C' + (1 + p) log U_r` into `o (U_r)`.
Source: `04-calculus.tex:46–62`; `06-additive.tex:1519–1550`. -/
theorem chart_ordinaryInput_deriv_of_growth {R : PacketRequest m n k b} {ι : Type}
    (E : FlagChartExtension C)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ i, ChartTestRooms E (T.test i))
    (hside : ∀ i (u : Fin m) (hu : u ∉ Set.range F.freeNode),
      dominanceSideWeight (F.coefficient u)
        ⟨flagFirstIndex (F.coefficient u),
          flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hu).1⟩ ≤
        (T.test i).geometry.sideWeight)
    (hgrowth : ChartOrdinaryGrowth T) :
    ∃ ψ : VanishingModulus, ∃ H₀ : RateThreshold m,
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ H : RateThreshold m, (∀ e ∈ H₀.comparisons, e ∈ H.comparisons) →
      ∀ i sign (j r : Fin m), r ∈ cutoffNodes F j → ∀ z,
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
        ∀ q : Fin n,
          logPlusNorm (deriv (fun ζ => (T.test i).ordinary.value ζ q) z) ≤
            ψ.value z.re * ‖flagScales E ((T.test i).input z) r‖ := by
  classical
  obtain ⟨K, hK⟩ := hgrowth
  obtain ⟨ψ₄, H₄, hH₄, hdom⟩ := chart_sourceDominance_band E T hrooms hside
  obtain ⟨Hc, hHc, hlog⟩ := chart_cutoffLog_large E T hrooms hside
  set M : ℝ := T.commonBound with hM
  have hM0 : 0 < M := T.commonBound_positive
  set p : ℕ := T.polylogBound with hp
  set Amax : ℝ := ∑ r : Fin m, ∑ l : Fin m, |F.coefficient r l| with hAmax
  have hAmax0 : 0 ≤ Amax := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set C₂ : ℝ := 1 + p with hC₂
  set C₄ : ℝ := M + 2 * |Real.log M| + |T.startFloor| + (1 + p) * |Real.log (Amax + M)| with hC₄
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hC₄0 : 0 ≤ C₄ := by positivity
  set A₁ : ℝ := |K| * (C₄ + C₂) with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  let ψ : VanishingModulus :=
    { value := fun u => |K| * ψ₄.value u + A₁ * (Real.exp u * Real.exp (-Real.exp u))
      nonnegative := fun u => by
        have := ψ₄.nonnegative u
        positivity
      tends_zero := by
        have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp Real.tendsto_exp_atTop
        have h2 : Tendsto (fun u => Real.exp u * Real.exp (-Real.exp u)) atTop (nhds 0) := by
          simpa [Function.comp_def, pow_one] using h1
        simpa using (ψ₄.tends_zero.const_mul |K|).add (h2.const_mul A₁) }
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    exact ⟨ψ, ⟨[]⟩, fun e he => by simp at he, fun _ _ _ _ j => j.elim0⟩
  refine ⟨ψ, ⟨T.threshold.comparisons ++ H₄.comparisons ++ Hc.comparisons ++
    allGapComparisons m 0⟩, ?_, ?_⟩
  · intro e he
    simp only [List.mem_append] at he
    rcases he with ((he | he) | he) | he
    · exact ⟨e, he, rfl⟩
    · exact hH₄ e he
    · exact hHc e he
    · obtain ⟨a, c, hac, rfl⟩ := mem_allGapComparisons_local.mp he
      obtain ⟨t, ht, ht1⟩ := T.gap_comparisons a c hac
      exact ⟨t, ht, by rw [ht1]; rfl⟩
  intro H hH i sign j r hr z hz hready q
  have hreadyT : T.threshold.Ready (T.test i).path z.re := fun e he =>
    hready e (hH e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))))
  have hH₄' : ∀ e ∈ H₄.comparisons, e ∈ H.comparisons := fun e he =>
    hH e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))
  have hHc' : ∀ e ∈ Hc.comparisons, e ∈ H.comparisons := fun e he =>
    hH e (List.mem_append_left _ (List.mem_append_right _ he))
  obtain ⟨hrj, hrfree, hrzero⟩ := mem_cutoffNodes.mp hr
  set σ : Fin m := ⟨flagFirstIndex (F.coefficient r),
    flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hrfree).1⟩ with hσ
  obtain ⟨he1, hXbig, hXσ⟩ := hlog H hHc' i sign j r hr z hz hready
  have hdomj := hdom H hH₄' i sign j r hr z hz hready j le_rfl
  set P := (T.test i).path with hP
  set geom := (T.test i).geometry with hgeom
  set u := z.re with hu
  set U := ‖flagScales E ((T.test i).input z) r‖ with hU
  set X := Real.log U with hX
  have hUpos : 0 < U := by
    by_contra hneg
    have h0 : U = 0 := le_antisymm (not_lt.mp hneg) (norm_nonneg _)
    have : X = 0 := by rw [hX, h0, Real.log_zero]
    linarith
  have hgap0 : ∀ a c : Fin m, a ≤ c → P.referenceLog c u ≤ P.referenceLog a u := by
    intro a c hac
    rcases lt_or_eq_of_le hac with hlt | rfl
    · have hmem : ((gapExpression a c, (0 : ℝ)) : RateExpression m × ℝ) ∈
          allGapComparisons m 0 := mem_allGapComparisons_local.mpr ⟨a, c, hlt, rfl⟩
      have h := hready _ (hH _ (List.mem_append_right _ hmem))
      simp only [gapExpression, RateExpression.eval] at h
      linarith
    · exact le_rfl
  have hcs : geom.commonStart < u := by
    have h1 := hz.1
    rwa [geom.common_start] at h1
  have hstart : P.start < u := lt_of_le_of_lt geom.path_start hcs
  have hc0 := geom.constant_positive
  have hcM : geom.constant ≤ M := T.geometry_bound i
  have hj0 : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hrj)
  -- the reference logarithm of `r`
  have hbgref : |P.referenceBackground u r| ≤ M := by
    set BC := T.backgroundControl i sign j r with hBC
    have hzBC : z ∈ BC.domain := T.background_domain i sign j r ⟨hz, (T.test i).cut_le_re_of_mem_room hz⟩
    have hzeq : ((z.re : ℂ) + Complex.I * (z.im : ℂ)) = z := by
      rw [mul_comm]; exact Complex.re_add_im z
    have hjet := BC.real_jet_bound 0 (Nat.zero_le _) z.re ⟨z.im, by rw [hzeq]; exact hzBC⟩
    have hjet0 : realJet 0 BC.reference z.re = BC.reference z.re := rfl
    rw [hjet0, T.background_reference i sign j r z.re, Complex.norm_real, Real.norm_eq_abs] at hjet
    exact hjet.trans (T.background_bound i sign j r)
  have hLr : P.referenceLog r u ≤ Amax * Real.exp (P.referenceLog σ u) + M := by
    rw [P.dependent_agreement r u hstart hrfree]
    have hsum : ∑ l, F.coefficient r l * Real.exp (P.referenceLog l u) ≤
        (∑ l, |F.coefficient r l|) * Real.exp (P.referenceLog σ u) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases hl : l < σ
      · have h0 : F.coefficient r l = 0 := by
          simpa using flagFirstIndex_zero_of_lt_local (ν := F.coefficient r) l.isLt
            (Fin.lt_def.mp hl)
        rw [h0]; simp
      · have hle := hgap0 σ l (not_lt.mp hl)
        calc F.coefficient r l * Real.exp (P.referenceLog l u)
            ≤ |F.coefficient r l| * Real.exp (P.referenceLog l u) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
          _ ≤ |F.coefficient r l| * Real.exp (P.referenceLog σ u) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (abs_nonneg _)
    have hrow : (∑ l, |F.coefficient r l|) ≤ Amax :=
      Finset.single_le_sum (f := fun r : Fin m => ∑ l : Fin m, |F.coefficient r l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r)
    have h2 := mul_le_mul_of_nonneg_right hrow (Real.exp_pos (P.referenceLog σ u)).le
    have h3 := le_abs_self (P.referenceBackground u r)
    linarith
  have hLr1 : 1 < P.referenceLog r u := geom.reference_positive sign j r u hz.1
  have hLσ1 : 1 < P.referenceLog σ u := geom.reference_positive sign j σ u hz.1
  have hlogLr : Real.log (P.referenceLog r u) ≤ Real.log (Amax + M) + X := by
    have h1 : Amax * Real.exp (P.referenceLog σ u) + M ≤
        (Amax + M) * Real.exp (P.referenceLog σ u) := by
      have he1' : 1 ≤ Real.exp (P.referenceLog σ u) := Real.one_le_exp (by linarith)
      have h := mul_le_mul_of_nonneg_left he1' hM0.le
      have he : (Amax + M) * Real.exp (P.referenceLog σ u) =
          Amax * Real.exp (P.referenceLog σ u) + M * Real.exp (P.referenceLog σ u) := by ring
      rw [he]; linarith
    have h2 : Real.log (P.referenceLog r u) ≤
        Real.log ((Amax + M) * Real.exp (P.referenceLog σ u)) :=
      Real.log_le_log (by linarith) (hLr.trans h1)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h2
    linarith
  -- the rate of `r`
  have hrate_r0 := geom.rates_positive sign r u (by rw [geom.common_start]; exact hcs)
  have hlogΛr : Real.log (P.rate r u) ≤ Real.log M + (1 + p) * Real.log (P.referenceLog r u) := by
    have hb := (geom.real_rate_bounds sign j r u hz.1).2
    have hlogL0 : 0 < Real.log (P.referenceLog r u) := Real.log_pos hLr1
    have h1 : 0 < 1 + Real.log (P.referenceLog r u) := by linarith
    have h2 := Real.log_le_log hrate_r0 hb
    rw [Real.log_mul (by positivity) (pow_pos h1 _).ne', Real.log_mul hc0.ne' (by linarith),
      Real.log_pow] at h2
    have h3 : Real.log (1 + Real.log (P.referenceLog r u)) ≤ Real.log (P.referenceLog r u) := by
      have := Real.log_le_sub_one_of_pos h1
      linarith
    have h3' : 0 ≤ Real.log (1 + Real.log (P.referenceLog r u)) := Real.log_nonneg (by linarith)
    have h4 : (geom.polylogPower : ℝ) ≤ p := by exact_mod_cast T.polylog_bound i
    have h5 : (geom.polylogPower : ℝ) * Real.log (1 + Real.log (P.referenceLog r u)) ≤
        p * Real.log (P.referenceLog r u) :=
      mul_le_mul h4 h3 h3' (Nat.cast_nonneg _)
    have h6 : Real.log geom.constant ≤ Real.log M := Real.log_le_log hc0 hcM
    have he : (1 + (p : ℝ)) * Real.log (P.referenceLog r u) =
        Real.log (P.referenceLog r u) + p * Real.log (P.referenceLog r u) := by ring
    rw [he]; linarith
  -- the entering exceptional constant
  set jm : Fin m := ⟨j.val - 1, by omega⟩ with hjm
  have hrjm : r ≤ jm := Fin.le_def.mpr (by simp only [hjm]; have := Fin.lt_def.mp hrj; omega)
  have hrate_jm0 := geom.rates_positive sign jm u (by rw [geom.common_start]; exact hcs)
  have hΛjm : P.rate jm u ≤ P.rate r u := by
    rcases lt_or_eq_of_le hrjm with hlt | heq
    · exact (geom.real_rate_order sign j r jm u hz.1 hlt).le
    · rw [heq]
  have hE0 : 0 ≤ P.enteringExceptional j := enteringExceptional_nonneg_local j
  have hEbound : P.enteringExceptional j ≤ C₄ + C₂ * X := by
    have hXpos : 0 ≤ X := by linarith
    by_cases hEc : P.enteringExceptional j ≤ geom.constant
    · have hEM : P.enteringExceptional j ≤ M := hEc.trans hcM
      have hMC : M ≤ C₄ := by
        have h1 : 0 ≤ (1 + (p : ℝ)) * |Real.log (Amax + M)| := by positivity
        have h2 := abs_nonneg (Real.log M)
        have h3 := abs_nonneg T.startFloor
        rw [hC₄]; linarith
      have : 0 ≤ C₂ * X := mul_nonneg hC₂0 hXpos
      linarith
    · have hls := geom.exceptional_large_speed sign j hj0 u hz.1 (not_le.mp hEc)
      have hsf := T.start_floor i sign j hj0
      have hpos : 0 < Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) /
          geom.constant := by positivity
      have h1 := Real.log_le_log hpos hls
      rw [Real.log_div (by positivity) hc0.ne', Real.log_mul (Real.exp_pos _).ne'
        (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h1
      have h2 : P.anchor - u < T.startFloor := by have := hz.1; linarith
      have h3 : Real.log (P.rate jm u) ≤ Real.log (P.rate r u) :=
        Real.log_le_log hrate_jm0 hΛjm
      have h6 : Real.log geom.constant ≤ Real.log M := Real.log_le_log hc0 hcM
      have h1' : P.enteringExceptional j + (u - P.anchor) - Real.log geom.constant ≤
          Real.log (P.rate jm u) := h1
      have h7 : (1 + (p : ℝ)) * Real.log (P.referenceLog r u) ≤
          (1 + (p : ℝ)) * Real.log (Amax + M) + (1 + (p : ℝ)) * X := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left hlogLr (by positivity)
      have h8 : (1 + (p : ℝ)) * Real.log (Amax + M) ≤ (1 + (p : ℝ)) * |Real.log (Amax + M)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      have h9 := le_abs_self (Real.log M)
      have h10 := le_abs_self T.startFloor
      have hC₄e : C₄ = M + 2 * |Real.log M| + |T.startFloor| +
          (1 + (p : ℝ)) * |Real.log (Amax + M)| := hC₄
      have hC₂X : C₂ * X = (1 + (p : ℝ)) * X := by rw [hC₂]
      linarith
  -- the ordinary derivative
  have hzord := ((T.test i).room_ordinary_range hz).1
  have hdiff : DifferentiableAt ℂ (T.test i).ordinary.value z :=
    ((T.test i).ordinary.holomorphic z hzord).differentiableAt
  have hcomp : deriv (fun ζ => (T.test i).ordinary.value ζ q) z =
      deriv (T.test i).ordinary.value z q := by
    rw [deriv_pi (fun l => (differentiableAt_pi.mp hdiff) l)]
  have hlp : logPlusNorm (deriv (fun ζ => (T.test i).ordinary.value ζ q) z) ≤
      Real.log (max 1 ‖deriv (T.test i).ordinary.value z‖) := by
    unfold logPlusNorm
    rw [hcomp]
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
      (max_le_max le_rfl (norm_le_pi_norm _ q))
  have hgrow := hK i sign j z hz hreadyT
  set ReZ := (((T.test i).geometry.determination sign j).scale j z).re with hReZ
  have hZj : ReZ = (flagScales E ((T.test i).input z) j).re := by
    rw [hReZ, flagScales_input_eq_scale E (T.test i) hz ((hrooms i).1 sign j z hz) j]
  have hReZle : |ReZ| ≤ ψ₄.value u * U := by
    rw [hZj]
    have : 0 ≤ logPlusNorm (flagScales E ((T.test i).input z) j) :=
      Real.log_nonneg (le_max_left _ _)
    linarith
  have hKbound : K * (ReZ + P.enteringExceptional j) ≤
      |K| * (|ReZ| + P.enteringExceptional j) := by
    calc K * (ReZ + P.enteringExceptional j) ≤ |K * (ReZ + P.enteringExceptional j)| :=
          le_abs_self _
      _ = |K| * |ReZ + P.enteringExceptional j| := abs_mul _ _
      _ ≤ |K| * (|ReZ| + P.enteringExceptional j) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg K)
          exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hE0])
  -- `C₄ + C₂ X ≤ (C₄ + C₂) e^u e^{−e^u} U`
  have hXU : X ≤ Real.exp u * Real.exp (-Real.exp u) * U := by
    have hnorm : U = Real.exp X := (Real.exp_log hUpos).symm
    have ht0 : 0 ≤ X - Real.exp u := by linarith
    have h1 : X - Real.exp u ≤ Real.exp u * (X - Real.exp u) := le_mul_of_one_le_left ht0 he1
    have h2 : 1 + (X - Real.exp u) ≤ Real.exp (X - Real.exp u) := by
      linarith [Real.add_one_le_exp (X - Real.exp u)]
    have h3 : Real.exp u * Real.exp (-Real.exp u) * U =
        Real.exp u * Real.exp (X - Real.exp u) := by
      rw [hnorm, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [h3]
    calc X = Real.exp u + (X - Real.exp u) := by ring
      _ ≤ Real.exp u + Real.exp u * (X - Real.exp u) := by linarith
      _ = Real.exp u * (1 + (X - Real.exp u)) := by ring
      _ ≤ Real.exp u * Real.exp (X - Real.exp u) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos u).le
  have hEX : C₄ + C₂ * X ≤ (C₄ + C₂) * (Real.exp u * Real.exp (-Real.exp u) * U) := by
    have hX1 : 1 ≤ X := he1.trans hXbig
    have h1 : C₄ + C₂ * X ≤ (C₄ + C₂) * X := by
      have h := mul_le_mul_of_nonneg_left hX1 hC₄0
      have he : (C₄ + C₂) * X = C₄ * X + C₂ * X := by ring
      rw [he]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hXU (by positivity))
  have hψ : ψ.value u = |K| * ψ₄.value u + A₁ * (Real.exp u * Real.exp (-Real.exp u)) := rfl
  rw [hψ]
  have hfin : |K| * (|ReZ| + P.enteringExceptional j) ≤
      (|K| * ψ₄.value u + A₁ * (Real.exp u * Real.exp (-Real.exp u))) * U := by
    have h1 := mul_le_mul_of_nonneg_left hReZle (abs_nonneg K)
    have h2 := mul_le_mul_of_nonneg_left (hEbound.trans hEX) (abs_nonneg K)
    calc |K| * (|ReZ| + P.enteringExceptional j) =
          |K| * |ReZ| + |K| * P.enteringExceptional j := by ring
      _ ≤ |K| * (ψ₄.value u * U) +
          |K| * ((C₄ + C₂) * (Real.exp u * Real.exp (-Real.exp u) * U)) := add_le_add h1 h2
      _ = (|K| * ψ₄.value u + A₁ * (Real.exp u * Real.exp (-Real.exp u))) * U := by
          rw [hA₁]; ring
  exact hlp.trans (hgrow.trans (hKbound.trans hfin))

/-- The path derivatives of the ordinary input coordinates are dominated by the simple cost of a cutoff
node.

Apply `chart_ordinaryInput_deriv_of_growth` to `T.ordinary_room_growth`. The scale term is
controlled by `chart_sourceDominance_band` at the current node, with the same `hrooms` and `hside`;
that theorem supplies a modulus of the real coordinate on every cutoff band, including
`r < j < flagFirstIndex (F.coefficient r)`. Its proof uses the correlated phases and the
good-point anchor. The entering cost is controlled by `exceptional_large_speed` and `start_floor`
as in `chart_ordinaryInput_deriv_of_growth`.
Source: `04-calculus.tex:46–62`; `06-additive.tex:1519–1550`. -/
theorem chart_ordinaryInput_deriv {R : PacketRequest m n k b} {ι : Type} (E : FlagChartExtension C)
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
        ∀ q : Fin n,
          logPlusNorm (deriv (fun ζ => (T.test i).ordinary.value ζ q) z) ≤
            ψ.value z.re * ‖flagScales E ((T.test i).input z) r‖ :=
  chart_ordinaryInput_deriv_of_growth E T hrooms hside (by
    obtain ⟨K, hK⟩ := T.ordinary_room_growth
    exact ⟨K, fun i sign j z hz => hK i sign j z hz ((T.test i).cut_le_re_of_mem_room hz)⟩)

end Hilbert16.AdditiveA
