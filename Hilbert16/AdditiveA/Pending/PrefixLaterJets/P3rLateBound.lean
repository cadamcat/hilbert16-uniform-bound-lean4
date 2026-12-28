import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.ChargeSeriesNorm
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorUnitBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OptimalGevreySum
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3rDefs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4KernelBound
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments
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
/-! # Bounds of the profile-truncated formal kernels with the actual inner slot -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The inverse of `1 + θ` has norm at most `32/29` when `‖θ‖ ≤ 3/32`. -/
private lemma infFormal_norm_inv_one_add_le {θ : ℂ} (hθ : ‖θ‖ ≤ 3 / 32) :
    ‖(1 + θ)⁻¹‖ ≤ 32 / 29 := by
  have htri : (1 : ℝ) ≤ ‖1 + θ‖ + ‖θ‖ := by
    simpa using norm_sub_le (1 + θ) θ
  have hpos : (29 / 32 : ℝ) ≤ ‖1 + θ‖ := by linarith
  rw [norm_inv]
  calc ‖1 + θ‖⁻¹ ≤ (29 / 32 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpos
    _ = 32 / 29 := by norm_num

/-- On the middle room, the inner inverse clock is at most `4 / binAnchor p` when the inner inverse slot is the
presentation argument at a point whose inner lead logarithm is within `4` of `p`. -/
private lemma infFormal_norm_invClockInner_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (y : ComplexSpace (n + k)) (p : ℤ)
    (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hp : |16 * (innerLeadLog G r₀ y).re - p| ≤ 4)
    (hmid : y' ∈ additiveGeomMidRoom hmodel X G)
    (hslot : y'.1 (slotHq m) = (additiveGeomPresentation hmodel X G).argument (slotHq m) y) :
    ‖invClockInner X G y'‖ ≤ 4 / binAnchor p := by
  have harg : (additiveGeomPresentation hmodel X G).argument (slotHq m) y =
      Complex.exp (-(1 / (X.denominator : ℂ)) * innerLeadLog G r₀ y) :=
    ((additiveGeom_argument_formulas hmodel X G y).2.2.2.2 r₀ hc).1
  have hd : (X.denominator : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt X.denominator_pos)
  have hpow : ‖y'.1 (slotHq m) ^ X.denominator‖ =
      Real.exp (-(innerLeadLog G r₀ y).re) := by
    rw [hslot, harg, ← Complex.exp_nat_mul]
    have heq : (X.denominator : ℂ) * (-(1 / (X.denominator : ℂ)) * innerLeadLog G r₀ y) =
        -innerLeadLog G r₀ y := by
      field_simp
    rw [heq, Complex.norm_exp, Complex.neg_re]
  have hinv : ‖(1 + additiveThetaInner G y')⁻¹‖ ≤ 32 / 29 :=
    infFormal_norm_inv_one_add_le hmid.2.2.1
  have hnorm : ‖invClockInner X G y'‖ ≤
      Real.exp (-(innerLeadLog G r₀ y).re) * (32 / 29) := by
    unfold invClockInner
    rw [norm_mul, hpow]
    exact mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg _)
  have hexp : Real.exp (1 / 4 : ℝ) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have hdiff : -(innerLeadLog G r₀ y).re + (p : ℝ) / 16 ≤ 1 / 4 := by
    have h := (abs_le.mp hp).1
    linarith
  have hanchor : Real.exp (-(innerLeadLog G r₀ y).re) * binAnchor p ≤ 2 := by
    unfold binAnchor
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr hdiff).trans hexp
  rw [le_div_iff₀ (binAnchor_pos p)]
  calc ‖invClockInner X G y'‖ * binAnchor p
      ≤ (Real.exp (-(innerLeadLog G r₀ y).re) * (32 / 29)) * binAnchor p :=
        mul_le_mul_of_nonneg_right hnorm (binAnchor_pos p).le
    _ = (32 / 29) * (Real.exp (-(innerLeadLog G r₀ y).re) * binAnchor p) := by ring
    _ ≤ (32 / 29) * 2 := mul_le_mul_of_nonneg_left hanchor (by norm_num)
    _ ≤ 4 := by norm_num

/-- On the middle room, the outer inverse clock is at most `(max Y 0)^d * (32/29)` when the outer slot has
norm at most `Y`. -/
private lemma infFormal_norm_invClockQ_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (Y : ℝ)
    (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hmid : y' ∈ additiveGeomMidRoom hmodel X G) (hY : ‖y'.1‖ ≤ Y) :
    ‖invClockQ hmodel X G y'‖ ≤ (max Y 0) ^ X.denominator * (32 / 29) := by
  have hslot : ‖y'.1 (slotHQ m)‖ ≤ max Y 0 :=
    (norm_le_pi_norm y'.1 (slotHQ m)).trans (hY.trans (le_max_left _ _))
  unfold invClockQ
  rw [norm_mul, norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hslot _)
    (infFormal_norm_inv_one_add_le hmid.2.1) (norm_nonneg _)
    (pow_nonneg (le_max_right _ _) _)

/-- The smallness of the inner order: `G · binOrderInner p · ‖z‖ ≤ 1/2` when `‖z‖ ≤ 4 / binAnchor p`, for a
prefactor `π` of the charge data. -/
private lemma infFormal_binOrderInner_smallness (X : AdditiveChargeData K model)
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

/-- Gevrey summation: if `‖T r‖ ≤ Cg G^{r+1} r!` for `r < J` and `G J ‖z‖ ≤ 1/2`, then
`‖∑_{r<J} T r z^r‖ ≤ 2 Cg G`. This is `norm_optimalGevreySum_le` for the normalized coefficients. -/
private lemma infFormal_gevrey_sum {J : ℕ} {G Cg : ℝ} (hG : 0 ≤ G) (hCg : 0 < Cg) (z : ℂ)
    (hsmall : G * (J : ℝ) * ‖z‖ ≤ 1 / 2) (T : ℕ → ℂ)
    (hT : ∀ r : ℕ, r < J → ‖T r‖ ≤ Cg * (G ^ (r + 1) * (r.factorial : ℝ))) :
    ‖∑ r ∈ Finset.range J, T r * z ^ r‖ ≤ 2 * (Cg * G) := by
  have hC : (Cg : ℂ) ≠ 0 := by exact_mod_cast hCg.ne'
  have hcoeff : ∀ r : ℕ, r < J → ‖T r / (Cg : ℂ)‖ ≤ G ^ (r + 1) * (r.factorial : ℝ) := by
    intro r hr
    rw [norm_div, Complex.norm_of_nonneg hCg.le, div_le_iff₀ hCg]
    exact (hT r hr).trans_eq (mul_comm _ _)
  have hsum : ∑ r ∈ Finset.range J, T r * z ^ r =
      (Cg : ℂ) * ∑ r ∈ Finset.range J, (T r / (Cg : ℂ)) * z ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    field_simp
  have hgev := norm_optimalGevreySum_le hG z hsmall (fun r => T r / (Cg : ℂ)) hcoeff
  rw [hsum, norm_mul, Complex.norm_of_nonneg hCg.le]
  calc Cg * ‖∑ r ∈ Finset.range J, (T r / (Cg : ℂ)) * z ^ r‖ ≤ Cg * (2 * G) :=
        mul_le_mul_of_nonneg_left hgev hCg.le
    _ = 2 * (Cg * G) := by ring

/-- One truncated outer term: the sum over the two profile degrees `κ0, κ1 < B` of the three-variable charge
series times the monomials in the first two arguments is bounded by `B² C3 G^{jQ+jq+1} jQ! jq!`, uniformly on
the ball of the charge radius. Each `(κ0, κ1)` term is bounded by the charge-series norm bound applied to the
coefficients rescaled by `(2R)^{κ0+κ1}`. -/
private lemma infFormal_truncated_term_bound (X : AdditiveChargeData K model)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (G : ℝ) (hG : 0 ≤ G)
    (hbd : ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ X.room,
      ‖X.formal word sign n' π jQ jq κ w‖ ≤
        G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (∑ i, κ i))
    (jQ jq B : ℕ) (w : ComplexSpace a) (hw : w ∈ X.room) (ζ : Fin 5 → ℂ)
    (hζ : ∀ i, ‖ζ i‖ ≤ X.radius) (C3 : ℝ) (hC3 : 0 ≤ C3)
    (hser : ∀ (R M : ℝ) (coeff : (Fin 3 → ℕ) → ℂ) (ζ' : Fin 3 → ℂ), 0 < R → 0 ≤ M →
      (∀ κ : Fin 3 → ℕ, ‖coeff κ‖ ≤ M / (2 * R) ^ (∑ i, κ i)) → (∀ i, ‖ζ' i‖ ≤ R) →
      ‖chargeSeries coeff ζ'‖ ≤ C3 * M) :
    ‖∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
        chargeSeries (fun κ' : Fin 3 → ℕ => X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] w)
          (chargeTail ζ) * ζ 0 ^ κ0 * ζ 1 ^ κ1‖ ≤
      ((B : ℝ) * B) * (C3 * (G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ))) := by
  have hRpos : 0 < X.radius := X.radius_positive
  have hMnn : 0 ≤ G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) :=
    mul_nonneg (mul_nonneg (pow_nonneg hG _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hT : ∀ i, ‖chargeTail ζ i‖ ≤ X.radius := by
    intro i
    fin_cases i <;> simp [chargeTail, hζ]
  have hterm : ∀ κ0 κ1 : ℕ,
      ‖chargeSeries (fun κ' : Fin 3 → ℕ => X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] w)
          (chargeTail ζ) * ζ 0 ^ κ0 * ζ 1 ^ κ1‖ ≤
        C3 * (G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ)) := by
    intro κ0 κ1
    have hX : 0 < (2 * X.radius) ^ (κ0 + κ1) := pow_pos (by linarith) _
    have hcoeff : ∀ κ' : Fin 3 → ℕ,
        ‖X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] w‖ ≤
          (G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1)) /
            (2 * X.radius) ^ (∑ i, κ' i) := by
      intro κ'
      have h1 := hbd jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] w hw
      have hs : (∑ i, (![κ0, κ1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) i) = (κ0 + κ1) + ∑ i, κ' i := by
        simp [Fin.sum_univ_five, Fin.sum_univ_three]
        ring
      rw [hs, pow_add (2 * X.radius) (κ0 + κ1) (∑ i, κ' i), ← div_div] at h1
      exact h1
    have hC := hser X.radius
      (G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1))
      (fun κ' : Fin 3 → ℕ => X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] w)
      (chargeTail ζ) hRpos (div_nonneg hMnn hX.le) hcoeff hT
    have hmono0 : ‖ζ 0‖ ^ κ0 ≤ X.radius ^ κ0 := pow_le_pow_left₀ (norm_nonneg _) (hζ 0) κ0
    have hmono1 : ‖ζ 1‖ ^ κ1 ≤ X.radius ^ κ1 := pow_le_pow_left₀ (norm_nonneg _) (hζ 1) κ1
    have hYX : X.radius ^ κ0 * X.radius ^ κ1 ≤ (2 * X.radius) ^ (κ0 + κ1) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ hRpos.le (by linarith) κ0)
        (pow_le_pow_left₀ hRpos.le (by linarith) κ1) (pow_nonneg hRpos.le _)
        (pow_nonneg (by linarith) _)
    have hprod : G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) *
        (X.radius ^ κ0 * X.radius ^ κ1) ≤
        G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hX]
      exact mul_le_mul_of_nonneg_left hYX hMnn
    have hCM : 0 ≤ C3 * (G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
        (2 * X.radius) ^ (κ0 + κ1)) :=
      mul_nonneg hC3 (div_nonneg hMnn hX.le)
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    calc ‖chargeSeries (fun κ' : Fin 3 → ℕ => X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] w)
          (chargeTail ζ)‖ * ‖ζ 0‖ ^ κ0 * ‖ζ 1‖ ^ κ1
        ≤ (C3 * (G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1))) *
            X.radius ^ κ0 * X.radius ^ κ1 :=
          mul_le_mul (mul_le_mul hC hmono0 (pow_nonneg (norm_nonneg _) _) hCM) hmono1
            (pow_nonneg (norm_nonneg _) _) (mul_nonneg hCM (pow_nonneg hRpos.le _))
      _ = C3 * (G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) *
            (X.radius ^ κ0 * X.radius ^ κ1)) := by ring
      _ ≤ C3 * (G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod hC3
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun κ0 _ => norm_sum_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun κ0 _ => Finset.sum_le_sum fun κ1 _ => hterm κ0 κ1).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The profile-truncated formal kernel of bin `p` is bounded on the points of the middle room whose inner
inverse slot `h_q` is the actual argument at an input `y` with `16 Re log (A₁ Z_l)(y)` within `4` of `p`, for every
value of the parameter slot.

Proof sketch: as `additivePrefix_innerFormalKernel_late_bound` (`P4KernelBound.lean`): the kernel does not read
the parameter slot; `‖invClockInner y'‖ ≤ 4 / binAnchor p`, `‖invClockQ y'‖ ≤ (32/29) (max Y 0)^d`, the unit by
`exists_largePrefactorUnit_bound`. For the inner sums, each term
`chargeSeries (κ' ↦ formal … ![κ0, κ1, κ'…]) ζ' ζ₀^κ0 ζ₁^κ1` with `κ0, κ1 < B` is a partial sum of the absolutely
convergent full series `Σ_κ |formal … κ| |ζ^κ|` (`X.formal_bound`, `‖ζ‖ ≤ 3/4 X.radius`, geometric majorant of ratio
`3/8`), so the bound of `exists_frozenInnerFormalSum_bound` (`PrefixColumnStructure/FrozenInnerFormalBound.lean:24`)
for the full series holds for the sum over `jq < binOrderInner … p` of the truncated terms as well (the same
majorant, `jq! (4 / binAnchor p)^jq G^jq ≤ (3/8)^jq` from `jq ≤ (3/4) propInner binAnchor p`).
Source: `06-additive.tex:1400–1450`. -/
theorem additiveInfiniteFormalKernel_late_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r₀ : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r₀)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n') (uExp vExp B : ℕ) (Y : ℝ) :
    ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ (y : ComplexSpace (n + k)) (p : ℤ)
      (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) (q : ℂ),
      |16 * (innerLeadLog G r₀ y).re - p| ≤ 4 →
      y' ∈ additiveGeomMidRoom hmodel X G → ‖y'.1‖ ≤ Y →
      y'.1 (slotHq m) = (additiveGeomPresentation hmodel X G).argument (slotHq m) y →
      ‖additiveInfiniteFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p (y'.1, (q, y'.2))‖ ≤ Mk := by
  obtain ⟨M, hM, hU⟩ := exists_largePrefactorUnit_bound hmodel X G r₀ π uExp vExp
  obtain ⟨C3, hC31, hser⟩ := exists_chargeSeries_norm_bound 3
  have hC3nn : 0 ≤ C3 := by linarith
  set G₀ := (X.formal_bound word sign n' π).choose with hG₀def
  have hG₀pos : 0 < G₀ := (X.formal_bound word sign n' π).choose_spec.1
  have hbd : ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ X.room,
      ‖X.formal word sign n' π jQ jq κ w‖ ≤
        G₀ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (∑ i, κ i) :=
    (X.formal_bound word sign n' π).choose_spec.2
  have hQ0 : 0 ≤ (max Y 0) ^ X.denominator * (32 / 29) :=
    mul_nonneg (pow_nonneg (le_max_right _ _) _) (by norm_num)
  have hKpos : ∀ jQ : ℕ, 0 < ((B : ℝ) * B + 1) * (C3 * (G₀ ^ jQ * (jQ.factorial : ℝ))) := fun jQ =>
    mul_pos (by positivity) (mul_pos (by linarith) (mul_pos (pow_pos hG₀pos _) (by positivity)))
  refine ⟨M * ∑ jQ ∈ Finset.range B, ((max Y 0) ^ X.denominator * (32 / 29)) ^ jQ *
      (2 * (((B : ℝ) * B + 1) * (C3 * (G₀ ^ jQ * (jQ.factorial : ℝ))) * G₀)), ?_, ?_⟩
  · refine mul_nonneg hM (Finset.sum_nonneg fun jQ _ => mul_nonneg (pow_nonneg hQ0 _) ?_)
    exact mul_nonneg (by norm_num) (mul_nonneg (hKpos jQ).le hG₀pos.le)
  · intro y p y' q hp hmid hY hslot
    have hQ : ‖invClockQ hmodel X G y'‖ ≤ (max Y 0) ^ X.denominator * (32 / 29) :=
      infFormal_norm_invClockQ_le hmodel X G Y y' hmid hY
    have hq : ‖invClockInner X G y'‖ ≤ 4 / binAnchor p :=
      infFormal_norm_invClockInner_le hmodel X G r₀ hc y p y' hp hmid hslot
    have hζ : ‖additiveSmallArgs hmodel X G y'‖ ≤ X.radius := by
      linarith [hmid.2.2.2, X.radius_positive]
    have hζi : ∀ i, ‖additiveSmallArgs hmodel X G y' i‖ ≤ X.radius :=
      fun i => (norm_le_pi_norm _ i).trans hζ
    have hordmem : y'.2 ∈ additiveGeomOrdDomain X G := by
      unfold additiveGeomOrdDomain
      exact Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hmid.1
    have htarget := additiveGeomOrdDomain_subset_target X G hordmem
    have hroom : chartBoundedOrd G y'.2 ∈ X.room := htarget.1.2
    have hsmall : G₀ * (binOrderInner X word sign n' p : ℝ) * ‖invClockInner X G y'‖ ≤ 1 / 2 :=
      infFormal_binOrderInner_smallness X word sign n' π hπ p _ hq
    have hS : ∀ jQ ∈ Finset.range B,
        ‖∑ jq ∈ Finset.range (binOrderInner X word sign n' p),
          (∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
            chargeSeries (fun κ' : Fin 3 → ℕ => X.formal word sign n' π jQ jq
                ![κ0, κ1, κ' 0, κ' 1, κ' 2] (chartBoundedOrd G y'.2))
              (chargeTail (additiveSmallArgs hmodel X G y')) *
              additiveSmallArgs hmodel X G y' 0 ^ κ0 * additiveSmallArgs hmodel X G y' 1 ^ κ1) *
            invClockInner X G y' ^ jq‖ ≤
        2 * (((B : ℝ) * B + 1) * (C3 * (G₀ ^ jQ * (jQ.factorial : ℝ))) * G₀) := by
      intro jQ _
      refine infFormal_gevrey_sum hG₀pos.le (hKpos jQ) (invClockInner X G y') hsmall _ ?_
      intro jq _
      have hpow : G₀ ^ (jQ + jq + 1) = G₀ ^ jQ * G₀ ^ (jq + 1) := by
        rw [← pow_add, add_assoc]
      have hb := infFormal_truncated_term_bound X word sign n' π G₀ hG₀pos.le hbd jQ jq B
        (chartBoundedOrd G y'.2) hroom (additiveSmallArgs hmodel X G y') hζi C3 hC3nn hser
      have hMnn : 0 ≤ G₀ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) :=
        mul_nonneg (mul_nonneg (pow_nonneg hG₀pos.le _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have hX : 0 ≤ C3 * (G₀ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ)) :=
        mul_nonneg hC3nn hMnn
      have hBB : (B : ℝ) * B ≤ (B : ℝ) * B + 1 := by linarith
      refine le_trans hb ?_
      calc ((B : ℝ) * B) * (C3 * (G₀ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ)))
          ≤ ((B : ℝ) * B + 1) * (C3 * (G₀ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_right hBB hX
        _ = ((B : ℝ) * B + 1) * (C3 * (G₀ ^ jQ * (jQ.factorial : ℝ))) *
              (G₀ ^ (jq + 1) * (jq.factorial : ℝ)) := by
            rw [hpow]
            ring
    have hsplit : (∑ jQ ∈ Finset.range B, ∑ jq ∈ Finset.range (binOrderInner X word sign n' p),
          ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
            chargeSeries (fun κ' : Fin 3 → ℕ => X.formal word sign n' π jQ jq
                ![κ0, κ1, κ' 0, κ' 1, κ' 2] (chartBoundedOrd G y'.2))
              (chargeTail (additiveSmallArgs hmodel X G y')) * additiveSmallArgs hmodel X G y' 0 ^ κ0 *
              additiveSmallArgs hmodel X G y' 1 ^ κ1 * invClockQ hmodel X G y' ^ jQ *
              invClockInner X G y' ^ jq) =
        ∑ jQ ∈ Finset.range B, invClockQ hmodel X G y' ^ jQ *
          ∑ jq ∈ Finset.range (binOrderInner X word sign n' p),
            (∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
              chargeSeries (fun κ' : Fin 3 → ℕ => X.formal word sign n' π jQ jq
                  ![κ0, κ1, κ' 0, κ' 1, κ' 2] (chartBoundedOrd G y'.2))
                (chargeTail (additiveSmallArgs hmodel X G y')) *
                additiveSmallArgs hmodel X G y' 0 ^ κ0 * additiveSmallArgs hmodel X G y' 1 ^ κ1) *
              invClockInner X G y' ^ jq := by
      refine Finset.sum_congr rfl fun jQ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun jq _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ0 _ => Finset.sum_congr rfl fun κ1 _ => ?_
      ring
    have hcore : ‖∑ jQ ∈ Finset.range B, ∑ jq ∈ Finset.range (binOrderInner X word sign n' p),
          ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
            chargeSeries (fun κ' : Fin 3 → ℕ => X.formal word sign n' π jQ jq
                ![κ0, κ1, κ' 0, κ' 1, κ' 2] (chartBoundedOrd G y'.2))
              (chargeTail (additiveSmallArgs hmodel X G y')) * additiveSmallArgs hmodel X G y' 0 ^ κ0 *
              additiveSmallArgs hmodel X G y' 1 ^ κ1 * invClockQ hmodel X G y' ^ jQ *
              invClockInner X G y' ^ jq‖ ≤
        ∑ jQ ∈ Finset.range B, ((max Y 0) ^ X.denominator * (32 / 29)) ^ jQ *
          (2 * (((B : ℝ) * B + 1) * (C3 * (G₀ ^ jQ * (jQ.factorial : ℝ))) * G₀)) := by
      rw [hsplit]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun jQ hjQ => ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hQ jQ) (hS jQ hjQ) (norm_nonneg _)
        (pow_nonneg hQ0 _)
    unfold additiveInfiniteFormalKernel
    dsimp only
    rw [norm_mul]
    exact mul_le_mul (hU y' hmid) hcore (norm_nonneg _) hM

end Hilbert16.AdditiveA
