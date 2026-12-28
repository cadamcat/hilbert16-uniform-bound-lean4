import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.ChargeSeriesNorm
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorUnitBound
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Tails of the optimal inner order with the actual inner slot -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A correction `Θ` of norm at most `3/32` gives `‖(1 + Θ)⁻¹‖ ≤ 32/29`. -/
private lemma norm_inv_one_add_le_thirty_two {Θ : ℂ} (hΘ : ‖Θ‖ ≤ 3 / 32) :
    ‖(1 + Θ)⁻¹‖ ≤ 32 / 29 := by
  by_cases h0 : (1 + Θ : ℂ) = 0
  · rw [h0, inv_zero, norm_zero]
    norm_num
  · have h1 : (1 + Θ)⁻¹ * (1 + Θ) = 1 := inv_mul_cancel₀ h0
    have hw : (1 + Θ)⁻¹ = 1 - (1 + Θ)⁻¹ * Θ := by linear_combination h1
    have hle : ‖(1 + Θ)⁻¹‖ ≤ 1 + ‖(1 + Θ)⁻¹‖ * ‖Θ‖ := by
      calc ‖(1 + Θ)⁻¹‖ = ‖1 - (1 + Θ)⁻¹ * Θ‖ := by rw [← hw]
        _ ≤ ‖(1 : ℂ)‖ + ‖(1 + Θ)⁻¹ * Θ‖ := norm_sub_le _ _
        _ = 1 + ‖(1 + Θ)⁻¹‖ * ‖Θ‖ := by rw [norm_one, norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left hΘ (norm_nonneg ((1 + Θ)⁻¹))]

/-- `exp (1/4) ≤ 2`: the product `exp (1/4) · exp (-1/4)` is `1` and `exp (-1/4) ≥ 3/4`. -/
private lemma exp_quarter_le_two_bound : Real.exp (1 / 4) ≤ 2 := by
  have hprod : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hlow : 3 / 4 ≤ Real.exp (-(1 / 4)) := by
    have := Real.add_one_le_exp (-(1 / 4 : ℝ))
    linarith
  have hpos : 0 < Real.exp (1 / 4) := Real.exp_pos _
  nlinarith

/-- A Gevrey-type tail over `N ≤ j < J` with ratio `G (j+1) ‖z‖ ≤ 1/2` is at most twice its
first term. Source: `06-additive.tex:945–976`. -/
private lemma tail_first_term_bound {G K₀ : ℝ} (hG : 0 ≤ G) (hK : 0 ≤ K₀)
    (c : ℕ → ℂ) (hc : ∀ j, ‖c j‖ ≤ K₀ * (G ^ (j + 1) * (j.factorial : ℝ)))
    (z : ℂ) {N J : ℕ} (hNJ : N ≤ J) (hsmall : G * (J : ℝ) * ‖z‖ ≤ 1 / 2) :
    ‖∑ j ∈ Finset.Ico N J, c j * z ^ j‖ ≤ 2 * (K₀ * (G ^ (N + 1) * (N.factorial : ℝ)) * ‖z‖ ^ N) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ j, f j = K₀ * (G ^ (j + 1) * (j.factorial : ℝ)) * ‖z‖ ^ j :=
    ⟨fun j => K₀ * (G ^ (j + 1) * (j.factorial : ℝ)) * ‖z‖ ^ j, fun j => rfl⟩
  have hf_nonneg : ∀ j, 0 ≤ f j := fun j => by
    rw [hf]
    exact mul_nonneg (mul_nonneg hK (mul_nonneg (pow_nonneg hG _) (Nat.cast_nonneg _)))
      (pow_nonneg (norm_nonneg z) _)
  have hratio : ∀ j, j + 1 ≤ J → f (j + 1) ≤ 1 / 2 * f j := by
    intro j hj
    have hJ : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj
    have hstep : G * ((j : ℝ) + 1) * ‖z‖ ≤ 1 / 2 := by
      have h1 : G * ((j + 1 : ℕ) : ℝ) * ‖z‖ ≤ G * (J : ℝ) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hG) (norm_nonneg z)
      push_cast at h1
      linarith
    have heq : f (j + 1) = f j * (G * ((j : ℝ) + 1) * ‖z‖) := by
      rw [hf, hf, Nat.factorial_succ]
      push_cast
      ring
    rw [heq]
    have := mul_le_mul_of_nonneg_left hstep (hf_nonneg j)
    linarith
  have hgeom : ∀ k, N + k ≤ J → f (N + k) ≤ (1 / 2 : ℝ) ^ k * f N := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 : f (N + (k + 1)) ≤ 1 / 2 * f (N + k) := by
        have := hratio (N + k) (by omega)
        rwa [show N + (k + 1) = N + k + 1 by omega]
      have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc f (N + (k + 1)) ≤ 1 / 2 * f (N + k) := h1
        _ ≤ 1 / 2 * ((1 / 2 : ℝ) ^ k * f N) := h2
        _ = (1 / 2 : ℝ) ^ (k + 1) * f N := by ring
  have hterm : ∀ j ∈ Finset.Ico N J, ‖c j * z ^ j‖ ≤ f j := by
    intro j _
    rw [norm_mul, norm_pow, hf]
    exact mul_le_mul_of_nonneg_right (hc j) (pow_nonneg (norm_nonneg z) j)
  calc ‖∑ j ∈ Finset.Ico N J, c j * z ^ j‖
      ≤ ∑ j ∈ Finset.Ico N J, ‖c j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Ico N J, f j := Finset.sum_le_sum hterm
    _ = ∑ k ∈ Finset.range (J - N), f (N + k) := Finset.sum_Ico_eq_sum_range _ _ _
    _ ≤ ∑ k ∈ Finset.range (J - N), (1 / 2 : ℝ) ^ k * f N :=
        Finset.sum_le_sum fun k hk => hgeom k (by have := Finset.mem_range.mp hk; omega)
    _ = (∑ k ∈ Finset.range (J - N), (1 / 2 : ℝ) ^ k) * f N := by rw [Finset.sum_mul]
    _ ≤ 2 * f N := mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (hf_nonneg N)
    _ = 2 * (K₀ * (G ^ (N + 1) * (N.factorial : ℝ)) * ‖z‖ ^ N) := by rw [hf]

/-- The smallness of the inner order: `G · binOrderInner p · ‖z‖ ≤ 1/2` when `‖z‖ ≤ 4 / binAnchor p`.
Source: `06-additive.tex:1279–1384`. -/
private lemma binOrderInner_smallness_of_anchor (X : AdditiveChargeData K model)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n') (p : ℤ) (z : ℂ) (hz : ‖z‖ ≤ 4 / binAnchor p) :
    (X.formal_bound word sign n' π).choose * (binOrderInner X word sign n' p : ℝ) * ‖z‖ ≤
      1 / 2 := by
  classical
  have hspec := (X.formal_bound word sign n' π).choose_spec
  set G₀ := (X.formal_bound word sign n' π).choose
  have hG₀pos : 0 < G₀ := hspec.1
  have hA : 0 < binAnchor p := binAnchor_pos p
  have hprop_le : propInner X word sign n' ≤ 1 / (8 * max 1 G₀) := by
    unfold propInner
    dsimp only
    refine (min_le_right _ _).trans ?_
    have hmem :
        min (X.inner_formal word sign n' π).choose_spec.choose (1 / (8 * max 1 G₀)) ∈
          (X.prefactors word sign n').image fun π =>
            min (X.inner_formal word sign n' π).choose_spec.choose
              (1 / (8 * max 1 (X.formal_bound word sign n' π).choose)) :=
      Finset.mem_image_of_mem _ hπ
    exact ((Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)).trans (min_le_right _ _)
  have hprop_nonneg : 0 ≤ propInner X word sign n' := by
    unfold propInner
    dsimp only
    refine le_min (by norm_num) ?_
    rw [Finset.le_fold_min]
    refine ⟨by norm_num, ?_⟩
    intro t ht
    obtain ⟨π', _, rfl⟩ := Finset.mem_image.mp ht
    have hprop₀ : 0 ≤ (X.inner_formal word sign n' π').choose_spec.choose :=
      (X.inner_formal word sign n' π').choose_spec.choose_spec.2.1.le
    have hden : 0 ≤ 8 * max (1 : ℝ) (X.formal_bound word sign n' π').choose := by
      have hG' : 0 < (X.formal_bound word sign n' π').choose :=
        (X.formal_bound word sign n' π').choose_spec.1
      exact (mul_pos (by norm_num) (lt_of_lt_of_le one_pos (le_max_left _ _))).le
    exact le_min hprop₀ (div_nonneg (by norm_num) hden)
  have hJ_le : (binOrderInner X word sign n' p : ℝ) ≤
      (3 / 4) * propInner X word sign n' * binAnchor p := by
    unfold binOrderInner
    exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) hprop_nonneg) hA.le)
  have hAz : binAnchor p * ‖z‖ ≤ 4 := by
    calc binAnchor p * ‖z‖ ≤ binAnchor p * (4 / binAnchor p) :=
          mul_le_mul_of_nonneg_left hz hA.le
      _ = 4 := by field_simp [hA.ne']
  have hMpos : 0 < max 1 G₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hGP : G₀ * propInner X word sign n' ≤ 1 / 8 := by
    calc G₀ * propInner X word sign n' ≤ G₀ * (1 / (8 * max 1 G₀)) :=
          mul_le_mul_of_nonneg_left hprop_le hG₀pos.le
      _ ≤ 1 / 8 := by
          rw [mul_one_div, div_le_iff₀ (mul_pos (by norm_num) hMpos)]
          linarith [le_max_right 1 G₀]
  have hsmall : G₀ * (binOrderInner X word sign n' p : ℝ) * ‖z‖ ≤ 1 / 2 := by
    calc G₀ * (binOrderInner X word sign n' p : ℝ) * ‖z‖
        ≤ G₀ * ((3 / 4) * propInner X word sign n' * binAnchor p) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_le hG₀pos.le) (norm_nonneg z)
      _ = (3 / 4) * (G₀ * propInner X word sign n') * (binAnchor p * ‖z‖) := by ring
      _ ≤ (3 / 4) * (1 / 8) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hGP (by norm_num)) hAz
            (mul_nonneg hA.le (norm_nonneg z)) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  exact hsmall

/-- Splitting a double sum over `range J` into `range N` and the tail `Ico N J`. -/
private lemma sub_sum_range_split {T : ℕ → ℕ → ℂ} {N J : ℕ} (hNJ : N ≤ J) (L : ℂ) :
    L * (∑ r ∈ Finset.range N, ∑ q ∈ Finset.range J, T r q) -
        L * (∑ r ∈ Finset.range N, ∑ q ∈ Finset.range N, T r q) =
      L * ∑ r ∈ Finset.range N, ∑ q ∈ Finset.Ico N J, T r q := by
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_range_add_sum_Ico _ hNJ]
  ring

/-- The difference between the inner-binned formal kernel of bin `p` with outer order `N` and the formal kernel of
common order `N` (the tail `N ≤ jq < binOrderInner p` of the optimal inner order) is at most
`C e^{-N Re innerLeadLog y}` on the points of the middle room of norm at most `Y` whose inner inverse slot `h_q` is the
actual argument at an input `y` with `16 Re innerLeadLog y` within `4` of `p`, when `N ≤ binOrderInner p`.

Proof sketch: the difference is `largePrefactorUnit · Σ_{jQ<N} Σ_{N ≤ jq < J} chargeSeries (formal jQ jq) ζ · invQ^jQ ·
invq^jq` (`additivePrefix_innerFormalKernel`, `Pending/PrefixWeightedScale.lean:1200`; `additiveFormalInner`,
`PrefixBallDefs.lean:76`; `Finset.sum_range_add_sum_Ico` with `N ≤ J := binOrderInner p`). With
`y'_{hq} = exp (-(1/d) innerLeadLog y)` (`additiveGeom_argument_formulas`, `Pending/PrefixLeadJets/GeomArguments.lean:118`)
and `‖(1 + Θ_q)⁻¹‖ ≤ 32/29` on the middle room, `‖invq‖ ≤ (32/29) e^{-Re innerLeadLog y} ≤ 4 / binAnchor p`
(`binAnchor p = exp (p/16)`, `p ≤ 16 Re innerLeadLog y + 4`). By `X.formal_bound` (`ChargeData.lean:236`) and the
charge-series bound (`‖ζ‖ ≤ X.radius` on the middle room) the coefficients are `≤ Cs G^{jQ+jq+1} jQ! jq!`; the
membership of `π` gives `propInner ≤ 1/(8 max 1 G)` (`propInner`, `PrefixShifts.lean:2453`), so
`G J ‖invq‖ ≤ 1/2` and consecutive inner terms have ratio `G (jq+1) ‖invq‖ ≤ 1/2`: the inner tail is at most
`2 Cs G^{jQ+N+1} jQ! N! ‖invq‖^N` (as `norm_sum_Ico_gevrey_le`, `Pending/PrefixLeadJets/GevreyTail.lean:48`, with the
first term kept). The outer sum is finite with `‖invQ‖ ≤ (32/29) Y^d`, and `exists_largePrefactorUnit_bound`
(`PrefixColumnStructure/LargePrefactorUnitBound.lean:23`) bounds the unit; take
`C := M_U Σ_{jQ<N} 2 Cs G^{jQ+N+1} jQ! N! ((32/29) Y^d)^{jQ} (32/29)^N`. Source: `06-additive.tex:1389–1398`. -/
theorem additivePrefix_innerFormalTail_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r₀ : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r₀)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n') (uExp vExp : ℕ) (Y : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : ComplexSpace (n + k)) (p : ℤ)
      (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n),
      |16 * (innerLeadLog G r₀ y).re - p| ≤ 4 →
      y' ∈ additiveGeomMidRoom hmodel X G → ‖y'.1‖ ≤ Y →
      y'.1 (slotHq m) = (additiveGeomPresentation hmodel X G).argument (slotHq m) y →
      N ≤ binOrderInner X word sign n' p →
      ‖additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp N p (y'.1, (0, y'.2)) -
          additiveFormalInner hmodel X G r₀ word sign n' π uExp vExp N (y'.1, (0, y'.2))‖ ≤
        C * Real.exp (-((N : ℝ) * (innerLeadLog G r₀ y).re)) := by
  classical
  obtain ⟨M, hM, hU⟩ := exists_largePrefactorUnit_bound hmodel X G r₀ π uExp vExp
  obtain ⟨Cs, hCs, hseries⟩ := exists_chargeSeries_norm_bound 5
  have hG₀spec := (X.formal_bound word sign n' π).choose_spec
  set G₀ := (X.formal_bound word sign n' π).choose with hG₀def
  have hG₀pos : 0 < G₀ := hG₀spec.1
  have hG₀nn : 0 ≤ G₀ := hG₀pos.le
  have hG₀bound := hG₀spec.2
  have hK0 : ∀ r : ℕ, 0 ≤ Cs * G₀ ^ r * (r.factorial : ℝ) := fun r =>
    mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hG₀nn r)) (Nat.cast_nonneg _)
  have hH : 0 ≤ G₀ ^ (N + 1) * (N.factorial : ℝ) :=
    mul_nonneg (pow_nonneg hG₀nn _) (Nat.cast_nonneg _)
  have h3 : 0 ≤ (32 / 29 : ℝ) * |Y| ^ X.denominator := by positivity
  refine ⟨M * ∑ r ∈ Finset.range N,
      2 * (Cs * G₀ ^ r * (r.factorial : ℝ)) * (G₀ ^ (N + 1) * (N.factorial : ℝ)) *
        (32 / 29 : ℝ) ^ N * ((32 / 29 : ℝ) * |Y| ^ X.denominator) ^ r,
    mul_nonneg hM (Finset.sum_nonneg fun r _ => ?_), ?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hK0 r)) hH)
      (pow_nonneg (by norm_num) N)) (pow_nonneg h3 r)
  · intro y p y' hp hmid hY hargy hN
    -- the ordinary point lies in the ordinary target, so the bounded coordinates lie in the room
    have hroom : chartBoundedOrd G y'.2 ∈ X.room := by
      have hball : y'.2 ∈ additiveGeomOrdDomain X G :=
        Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hmid.1
      exact (additiveGeomOrdDomain_subset_target X G hball).1.2
    have hζ : ‖additiveSmallArgs hmodel X G (y'.1, y'.2)‖ ≤ X.radius := by
      have := X.radius_positive
      exact hmid.2.2.2.trans (by linarith)
    have hζi : ∀ i, ‖additiveSmallArgs hmodel X G (y'.1, y'.2) i‖ ≤ X.radius :=
      fun i => (norm_le_pi_norm _ i).trans hζ
    -- coefficient bound of the charge series at each outer and inner degree
    have hcoef : ∀ r j : ℕ,
        ‖chargeSeries (fun κ => X.formal word sign n' π r j κ (chartBoundedOrd G y'.2))
          (additiveSmallArgs hmodel X G (y'.1, y'.2))‖ ≤
          Cs * G₀ ^ r * (r.factorial : ℝ) * (G₀ ^ (j + 1) * (j.factorial : ℝ)) := by
      intro r j
      have hM0 : 0 ≤ G₀ ^ (r + j + 1) * (r.factorial : ℝ) * (j.factorial : ℝ) :=
        mul_nonneg (mul_nonneg (pow_nonneg hG₀nn _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have h := hseries X.radius _ (fun κ => X.formal word sign n' π r j κ (chartBoundedOrd G y'.2))
        (additiveSmallArgs hmodel X G (y'.1, y'.2)) X.radius_positive hM0
        (fun κ => hG₀bound r j κ _ hroom) hζi
      have heq : Cs * (G₀ ^ (r + j + 1) * (r.factorial : ℝ) * (j.factorial : ℝ)) =
          Cs * G₀ ^ r * (r.factorial : ℝ) * (G₀ ^ (j + 1) * (j.factorial : ℝ)) := by
        ring
      linarith [h, heq]
    -- the outer clock inverse
    have hQ : ‖invClockQ hmodel X G (y'.1, y'.2)‖ ≤ 32 / 29 * |Y| ^ X.denominator := by
      unfold invClockQ
      dsimp only
      rw [norm_mul, norm_pow]
      have hslot : ‖y'.1 (slotHQ m)‖ ≤ |Y| :=
        ((norm_le_pi_norm y'.1 _).trans hY).trans (le_abs_self Y)
      have hpow : ‖y'.1 (slotHQ m)‖ ^ X.denominator ≤ |Y| ^ X.denominator :=
        pow_le_pow_left₀ (norm_nonneg _) hslot _
      have hinv : ‖(1 + additiveThetaQ hmodel G (y'.1, y'.2))⁻¹‖ ≤ 32 / 29 :=
        norm_inv_one_add_le_thirty_two hmid.2.1
      have := mul_le_mul hpow hinv (norm_nonneg _) (by positivity)
      linarith
    -- the inner clock inverse, from the presentation argument at the inner slot
    have hz : ‖invClockInner X G (y'.1, y'.2)‖ ≤ 32 / 29 * Real.exp (-(innerLeadLog G r₀ y).re) := by
      have hHq := ((additiveGeom_argument_formulas hmodel X G y).2.2.2.2 r₀ hc).1
      have hd0 : (X.denominator : ℂ) ≠ 0 := by exact_mod_cast X.denominator_pos.ne'
      have hpow : (y'.1 (slotHq m)) ^ X.denominator = Complex.exp (-(innerLeadLog G r₀ y)) := by
        rw [hargy, hHq, ← Complex.exp_nat_mul]
        congr 1
        field_simp
      have hnorm : ‖y'.1 (slotHq m)‖ ^ X.denominator = Real.exp (-(innerLeadLog G r₀ y).re) := by
        rw [← norm_pow, hpow, Complex.norm_exp, Complex.neg_re]
      have hinv : ‖(1 + additiveThetaInner G (y'.1, y'.2))⁻¹‖ ≤ 32 / 29 :=
        norm_inv_one_add_le_thirty_two hmid.2.2.1
      unfold invClockInner
      dsimp only
      rw [norm_mul, norm_pow, hnorm]
      linarith [mul_le_mul_of_nonneg_left hinv (Real.exp_pos (-(innerLeadLog G r₀ y).re)).le]
    -- the inner clock inverse is at most `4 / binAnchor p`
    have hexp_anchor : Real.exp (-(innerLeadLog G r₀ y).re) * binAnchor p ≤ 2 := by
      have hp' := abs_le.mp hp
      unfold binAnchor
      rw [← Real.exp_add]
      calc Real.exp (-(innerLeadLog G r₀ y).re + (p : ℝ) / 16) ≤ Real.exp (1 / 4) :=
            Real.exp_le_exp.mpr (by linarith [hp'.1])
        _ ≤ 2 := exp_quarter_le_two_bound
    have hz4 : ‖invClockInner X G (y'.1, y'.2)‖ ≤ 4 / binAnchor p := by
      have hb := binAnchor_pos p
      rw [le_div_iff₀ hb]
      calc ‖invClockInner X G (y'.1, y'.2)‖ * binAnchor p
          ≤ 32 / 29 * Real.exp (-(innerLeadLog G r₀ y).re) * binAnchor p :=
            mul_le_mul_of_nonneg_right hz hb.le
        _ = 32 / 29 * (Real.exp (-(innerLeadLog G r₀ y).re) * binAnchor p) := by ring
        _ ≤ 32 / 29 * 2 := mul_le_mul_of_nonneg_left hexp_anchor (by norm_num)
        _ ≤ 4 := by norm_num
    have hsmall : G₀ * (binOrderInner X word sign n' p : ℝ) * ‖invClockInner X G (y'.1, y'.2)‖ ≤
        1 / 2 :=
      binOrderInner_smallness_of_anchor X word sign n' π hπ p _ hz4
    -- the power of the inner clock inverse, against the exponential envelope
    have hzN : ‖invClockInner X G (y'.1, y'.2)‖ ^ N ≤
        (32 / 29 : ℝ) ^ N * Real.exp (-((N : ℝ) * (innerLeadLog G r₀ y).re)) := by
      calc ‖invClockInner X G (y'.1, y'.2)‖ ^ N
          ≤ (32 / 29 * Real.exp (-(innerLeadLog G r₀ y).re)) ^ N :=
            pow_le_pow_left₀ (norm_nonneg _) hz N
        _ = (32 / 29 : ℝ) ^ N * Real.exp (-(innerLeadLog G r₀ y).re) ^ N := mul_pow _ _ _
        _ = (32 / 29 : ℝ) ^ N * Real.exp (-((N : ℝ) * (innerLeadLog G r₀ y).re)) := by
            rw [← Real.exp_nat_mul, mul_neg]
    -- the tail of the inner sum for each outer degree
    have hK : ∀ r : ℕ, ‖∑ q ∈ Finset.Ico N (binOrderInner X word sign n' p),
        chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y'.2))
          (additiveSmallArgs hmodel X G (y'.1, y'.2)) * invClockInner X G (y'.1, y'.2) ^ q‖ ≤
        2 * (Cs * G₀ ^ r * (r.factorial : ℝ) * (G₀ ^ (N + 1) * (N.factorial : ℝ)) *
          ‖invClockInner X G (y'.1, y'.2)‖ ^ N) := fun r =>
      tail_first_term_bound hG₀nn (hK0 r) _ (hcoef r) _ hN hsmall
    -- the tail for each outer degree, with the outer clock power
    have hD : ∀ r ∈ Finset.range N, ‖∑ q ∈ Finset.Ico N (binOrderInner X word sign n' p),
        chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y'.2))
          (additiveSmallArgs hmodel X G (y'.1, y'.2)) * invClockQ hmodel X G (y'.1, y'.2) ^ r *
          invClockInner X G (y'.1, y'.2) ^ q‖ ≤
        (32 / 29 * |Y| ^ X.denominator) ^ r *
          (2 * (Cs * G₀ ^ r * (r.factorial : ℝ) * (G₀ ^ (N + 1) * (N.factorial : ℝ)) *
            ‖invClockInner X G (y'.1, y'.2)‖ ^ N)) := by
      intro r _
      have hfac : ∑ q ∈ Finset.Ico N (binOrderInner X word sign n' p),
          chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y'.2))
            (additiveSmallArgs hmodel X G (y'.1, y'.2)) * invClockQ hmodel X G (y'.1, y'.2) ^ r *
            invClockInner X G (y'.1, y'.2) ^ q =
          invClockQ hmodel X G (y'.1, y'.2) ^ r *
            ∑ q ∈ Finset.Ico N (binOrderInner X word sign n' p),
              chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y'.2))
                (additiveSmallArgs hmodel X G (y'.1, y'.2)) *
                invClockInner X G (y'.1, y'.2) ^ q := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
      rw [hfac, norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hQ r) (hK r) (norm_nonneg _)
        (by positivity)
    -- the bound with the exponential envelope substituted
    have hD2 : ∀ r ∈ Finset.range N, ‖∑ q ∈ Finset.Ico N (binOrderInner X word sign n' p),
        chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y'.2))
          (additiveSmallArgs hmodel X G (y'.1, y'.2)) * invClockQ hmodel X G (y'.1, y'.2) ^ r *
          invClockInner X G (y'.1, y'.2) ^ q‖ ≤
        (32 / 29 * |Y| ^ X.denominator) ^ r *
          (2 * (Cs * G₀ ^ r * (r.factorial : ℝ) * (G₀ ^ (N + 1) * (N.factorial : ℝ)) *
            ((32 / 29 : ℝ) ^ N * Real.exp (-((N : ℝ) * (innerLeadLog G r₀ y).re))))) := by
      intro r hr
      exact (hD r hr).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hzN (mul_nonneg (hK0 r) hH)) (by norm_num))
        (pow_nonneg h3 r))
    -- assemble: the kernel minus the formal series is the tail over `Ico N J`
    unfold additivePrefix_innerFormalKernel additiveFormalInner
    dsimp only
    rw [sub_sum_range_split hN, norm_mul]
    have hLPU : ‖largePrefactorUnit hmodel X G r₀ π uExp vExp (y'.1, y'.2)‖ ≤ M :=
      hU (y'.1, y'.2) hmid
    refine (mul_le_mul hLPU (norm_sum_le _ _) (norm_nonneg _) hM).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hD2) hM).trans (le_of_eq ?_)
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring

end Hilbert16.AdditiveA
