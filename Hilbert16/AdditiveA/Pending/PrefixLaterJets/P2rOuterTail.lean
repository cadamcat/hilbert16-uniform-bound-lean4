import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenInnerFormalBound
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
/-! # Tails of the optimal outer order with the actual inverse slots -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A Gevrey tail with ratio at most one half: if `‖c j‖ ≤ G ^ (j + 1) * j!` on `J₁ ≤ j < J₂` and
`G * J₂ * ‖z‖ ≤ 1 / 2`, the tail `∑ c j * z ^ j` is at most twice its first term bound. -/
private lemma gevrey_tail_le_twice_first {G : ℝ} (hG : 0 ≤ G) (c : ℕ → ℂ) (z : ℂ) {J₁ J₂ : ℕ}
    (hc : ∀ j ∈ Finset.Ico J₁ J₂, ‖c j‖ ≤ G ^ (j + 1) * (j.factorial : ℝ))
    (hsmall : G * (J₂ : ℝ) * ‖z‖ ≤ 1 / 2) :
    ‖∑ j ∈ Finset.Ico J₁ J₂, c j * z ^ j‖ ≤
      2 * (G ^ (J₁ + 1) * (J₁.factorial : ℝ) * ‖z‖ ^ J₁) := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ j, t j = G ^ (j + 1) * (j.factorial : ℝ) * ‖z‖ ^ j :=
    ⟨fun j => G ^ (j + 1) * (j.factorial : ℝ) * ‖z‖ ^ j, fun j => rfl⟩
  have ht_nonneg : ∀ j, 0 ≤ t j := fun j => by
    rw [ht]
    exact mul_nonneg (mul_nonneg (pow_nonneg hG _) (Nat.cast_nonneg _)) (pow_nonneg (norm_nonneg z) _)
  have hstep : ∀ j, t (j + 1) = t j * (G * ((j + 1 : ℕ) : ℝ) * ‖z‖) := by
    intro j
    rw [ht, ht, Nat.factorial_succ]
    push_cast
    ring
  have hratio : ∀ j, j + 1 ≤ J₂ → t (j + 1) ≤ t j * (1 / 2) := by
    intro j hj
    rw [hstep j]
    refine mul_le_mul_of_nonneg_left ?_ (ht_nonneg j)
    have hcast : ((j + 1 : ℕ) : ℝ) ≤ (J₂ : ℝ) := by exact_mod_cast hj
    calc G * ((j + 1 : ℕ) : ℝ) * ‖z‖ ≤ G * (J₂ : ℝ) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hG) (norm_nonneg z)
      _ ≤ 1 / 2 := hsmall
  have hgeo : ∀ i, J₁ + i ≤ J₂ → t (J₁ + i) ≤ t J₁ * (1 / 2) ^ i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := hratio (J₁ + i) (by omega)
        rw [show J₁ + (i + 1) = J₁ + i + 1 by omega, pow_succ]
        calc t (J₁ + i + 1) ≤ t (J₁ + i) * (1 / 2) := h2
          _ ≤ (t J₁ * (1 / 2) ^ i) * (1 / 2) := mul_le_mul_of_nonneg_right h1 (by norm_num)
          _ = t J₁ * ((1 / 2) ^ i * (1 / 2)) := by ring
  have hterm : ∀ j ∈ Finset.Ico J₁ J₂, ‖c j * z ^ j‖ ≤ t J₁ * (1 / 2) ^ (j - J₁) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h1 : ‖c j * z ^ j‖ ≤ t j := by
      rw [ht, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hc j (Finset.mem_Ico.mpr hj)) (pow_nonneg (norm_nonneg z) j)
    have h2 := hgeo (j - J₁) (by omega)
    rw [show J₁ + (j - J₁) = j by omega] at h2
    exact h1.trans h2
  have hgsum : ∑ j ∈ Finset.Ico J₁ J₂, (1 / 2 : ℝ) ^ (j - J₁) ≤ 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    exact sum_geometric_two_le _
  calc ‖∑ j ∈ Finset.Ico J₁ J₂, c j * z ^ j‖
      ≤ ∑ j ∈ Finset.Ico J₁ J₂, ‖c j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Ico J₁ J₂, t J₁ * (1 / 2) ^ (j - J₁) := Finset.sum_le_sum hterm
    _ = t J₁ * ∑ j ∈ Finset.Ico J₁ J₂, (1 / 2 : ℝ) ^ (j - J₁) := by rw [Finset.mul_sum]
    _ ≤ t J₁ * 2 := mul_le_mul_of_nonneg_left hgsum (ht_nonneg J₁)
    _ = 2 * (G ^ (J₁ + 1) * (J₁.factorial : ℝ) * ‖z‖ ^ J₁) := by rw [ht]; ring

/-- The norm of an inverse clock factor `u ^ d * (1 + θ)⁻¹`, where `u` is the exponential of
`-(1/d) L` and `‖θ‖ ≤ 3/32`, is at most `(32/29) exp(-Re L)`. -/
private lemma inv_clock_norm_le (d : ℕ) (hd : 0 < d) (L u θ : ℂ)
    (hu : u = Complex.exp (-(1 / (d : ℂ)) * L)) (hθ : ‖θ‖ ≤ 3 / 32) :
    ‖u ^ d * (1 + θ)⁻¹‖ ≤ 32 / 29 * Real.exp (-L.re) := by
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hpow : u ^ d = Complex.exp (-L) := by
    rw [hu, ← Complex.exp_nat_mul]
    congr 1
    calc (d : ℂ) * (-(1 / (d : ℂ)) * L) = -((d : ℂ) * (1 / (d : ℂ))) * L := by ring
      _ = -L := by rw [mul_one_div_cancel hdc]; ring
  have hnorm_pow : ‖u ^ d‖ = Real.exp (-L.re) := by
    rw [hpow, Complex.norm_exp, Complex.neg_re]
  have hinv : ‖(1 + θ)⁻¹‖ ≤ 32 / 29 := by
    have h1 : 29 / 32 ≤ ‖1 + θ‖ := by
      have htri : ‖(1 + θ) - θ‖ ≤ ‖1 + θ‖ + ‖θ‖ := norm_sub_le _ _
      rw [add_sub_cancel_right, norm_one] at htri
      linarith
    rw [norm_inv]
    calc ‖1 + θ‖⁻¹ ≤ (29 / 32 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 32 / 29 := by norm_num
  rw [norm_mul, hnorm_pow]
  calc Real.exp (-L.re) * ‖(1 + θ)⁻¹‖ ≤ Real.exp (-L.re) * (32 / 29) :=
        mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
    _ = 32 / 29 * Real.exp (-L.re) := by ring

/-- For `|16 x - p| ≤ 4`, the bound `(32/29) exp(-x)` is at most `4 / binAnchor p`. -/
private lemma exp_neg_le_div_binAnchor (p : ℤ) (x : ℝ) (hx : |16 * x - (p : ℝ)| ≤ 4) :
    32 / 29 * Real.exp (-x) ≤ 4 / binAnchor p := by
  have hE : 0 < binAnchor p := binAnchor_pos p
  have hprod : Real.exp (-x) * binAnchor p = Real.exp (-x + (p : ℝ) / 16) := by
    unfold binAnchor
    rw [Real.exp_add]
  have hle : -x + (p : ℝ) / 16 ≤ 1 / 4 := by
    have := (abs_le.mp hx).1
    linarith
  have h4 : Real.exp (1 / 4) ≤ 1 / (1 - 1 / 4) :=
    Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have h3 : Real.exp (-x + (p : ℝ) / 16) ≤ 3 :=
    (Real.exp_le_exp.mpr hle).trans (h4.trans (by norm_num))
  rw [le_div_iff₀ hE]
  calc 32 / 29 * Real.exp (-x) * binAnchor p = 32 / 29 * (Real.exp (-x) * binAnchor p) := by ring
    _ = 32 / 29 * Real.exp (-x + (p : ℝ) / 16) := by rw [hprod]
    _ ≤ 32 / 29 * 3 := mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ ≤ 4 := by norm_num

/-- Membership of a prefactor gives `G * propOuter ≤ 1/8` for the Gevrey constant `G` of its formal
polynomials, using the fold over the prefactor image in `propOuter`. -/
private lemma formal_gevrey_mul_propOuter_le (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') :
    (X.formal_bound word sign n' π).choose * propOuter X G word sign n' ≤ 1 / 8 := by
  have hG0 : 0 < (X.formal_bound word sign n' π).choose :=
    (X.formal_bound word sign n' π).choose_spec.1
  have hprop_le : propOuter X G word sign n' ≤
      1 / (8 * max 1 (X.formal_bound word sign n' π).choose) := by
    unfold propOuter
    dsimp only
    refine (min_le_right _ _).trans ?_
    have hmem : 1 / (8 * max 1 (X.formal_bound word sign n' π).choose) ∈
        (X.prefactors word sign n').image
          (fun π => 1 / (8 * max 1 (X.formal_bound word sign n' π).choose)) :=
      Finset.mem_image_of_mem _ hπ
    exact (Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)
  have hMpos : 0 < max 1 (X.formal_bound word sign n' π).choose :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  calc (X.formal_bound word sign n' π).choose * propOuter X G word sign n'
      ≤ (X.formal_bound word sign n' π).choose *
          (1 / (8 * max 1 (X.formal_bound word sign n' π).choose)) :=
        mul_le_mul_of_nonneg_left hprop_le hG0.le
    _ ≤ 1 / 8 := by
        rw [mul_one_div, div_le_iff₀ (mul_pos (by norm_num) hMpos)]
        linarith [le_max_right 1 (X.formal_bound word sign n' π).choose]

/-- The difference between the doubly binned formal kernel of bins `p, p'` and the inner-binned formal kernel of
outer order `N` (the tail `N ≤ jQ < binOrderOuter p`) is at most `C e^{-N Re outerLeadLog y}` on the points of the
middle room of norm at most `Y` whose inverse slots `h_Q, h_q` are the actual arguments at an input `y` with both
windows of `4`, when `N ≤ binOrderOuter p`.

Proof sketch: the difference is `largePrefactorUnit · Σ_{N ≤ jQ < J_Q} Σ_{jq < J_q} chargeSeries (formal jQ jq) ζ ·
invQ^jQ · invq^jq` (`additivePrefix_doubleFormalKernel`, `Pending/PrefixWeightedScale.lean:1346`;
`additivePrefix_innerFormalKernel`, `:1200`; `Finset.sum_range_add_sum_Ico`). With `y'_{hQ} = exp (-(1/d) outerLeadLog y)` and `y'_{hq} = exp (-(1/d) innerLeadLog y)`
(`additiveGeom_argument_formulas`, `Pending/PrefixLeadJets/GeomArguments.lean:118`) and `‖(1 + Θ)⁻¹‖ ≤ 32/29` on the
middle room, `‖invQ‖ ≤ (32/29) e^{-Re outerLeadLog y} ≤ 4 / binAnchor p` and `‖invq‖ ≤ (32/29) e^{-Re innerLeadLog y}
≤ 4 / binAnchor p'` (windows of `4`); also `‖invQ‖, ‖invq‖ ≤ (32/29) Y^d`. By `X.formal_bound` (`ChargeData.lean:236`)
the coefficients are `≤ Cs G^{jQ+jq+1} jQ! jq!`; the caps `G propOuter ≤ 1/8` (as `PrefixWeightedScale.lean:2449–2476`)
and `G propInner ≤ 1/8` (as `FrozenInnerFormalBound.lean:44`) give `G J_Q ‖invQ‖ ≤ 1/2`, `G J_q ‖invq‖ ≤ 1/2`.
The optimal inner sum at fixed `jQ` is `≤ C G^{jQ+1} jQ!` (`exists_frozenInnerFormalSum_bound`,
`PrefixColumnStructure/FrozenInnerFormalBound.lean:24`); a tail from `N` of an optimal sum with ratio `≤ 1/2` is at most
twice its first term (as `norm_sum_Ico_gevrey_le`, `Pending/PrefixLeadJets/GevreyTail.lean:48`). So the
difference is at most `M_U · 2 C G^{N+1} N! ‖invQ‖^N ≤ M_U 2 C G^{N+1} N! (32/29)^N e^{-N Re outerLeadLog y}`
(`exists_largePrefactorUnit_bound`, `PrefixColumnStructure/LargePrefactorUnitBound.lean:23`). Source:
`06-additive.tex:1400–1420`. -/
theorem additivePrefix_doubleFormalOuterTail_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r₀ : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r₀)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n') (uExp vExp : ℕ) (Y : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : ComplexSpace (n + k)) (p p' : ℤ)
      (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n),
      |16 * (outerLeadLog hmodel G y).re - p| ≤ 4 → |16 * (innerLeadLog G r₀ y).re - p'| ≤ 4 →
      y' ∈ additiveGeomMidRoom hmodel X G → ‖y'.1‖ ≤ Y →
      y'.1 (slotHQ m) = (additiveGeomPresentation hmodel X G).argument (slotHQ m) y →
      y'.1 (slotHq m) = (additiveGeomPresentation hmodel X G).argument (slotHq m) y →
      N ≤ binOrderOuter X G word sign n' p →
      ‖additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p' (y'.1, (0, y'.2)) -
          additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp N p' (y'.1, (0, y'.2))‖ ≤
        C * Real.exp (-((N : ℝ) * (outerLeadLog hmodel G y).re)) := by
  classical
  obtain ⟨M, hM, hU⟩ := exists_largePrefactorUnit_bound hmodel X G r₀ π uExp vExp
  obtain ⟨Cf, hCf, hformal⟩ := exists_frozenInnerFormalSum_bound X word sign n' π hπ
  have hGf : 0 < (X.formal_bound word sign n' π).choose :=
    (X.formal_bound word sign n' π).choose_spec.1
  have hcap := formal_gevrey_mul_propOuter_le X G word sign n' π hπ
  set Gf := (X.formal_bound word sign n' π).choose with hGf_def
  have hCf0 : 0 < Cf := lt_of_lt_of_le one_pos hCf
  have hCfC : (Cf : ℂ) ≠ 0 := by exact_mod_cast hCf0.ne'
  have hK0 : 0 ≤ Gf ^ (N + 1) * (N.factorial : ℝ) :=
    mul_nonneg (pow_nonneg hGf.le _) (Nat.cast_nonneg _)
  refine ⟨M * (Cf * (2 * (Gf ^ (N + 1) * (N.factorial : ℝ) * (32 / 29) ^ N))), ?_, ?_⟩
  · exact mul_nonneg hM (mul_nonneg hCf0.le (mul_nonneg (by norm_num)
      (mul_nonneg hK0 (pow_nonneg (by norm_num) _))))
  intro y p p' y' hp hp' hmid _hY hHQ hHq hN
  have hord : y'.2 ∈ additiveGeomOrdDomain X G :=
    Metric.ball_subset_ball
      (show 3 / 2 * additiveOrdRadius X G ≤ 2 * additiveOrdRadius X G by
        linarith [additiveOrdRadius_pos X G]) hmid.1
  have hroom : chartBoundedOrd G y'.2 ∈ X.room :=
    (additiveGeomOrdDomain_subset_target X G hord).1.2
  have hθQ : ‖additiveThetaQ hmodel G (y'.1, y'.2)‖ ≤ 3 / 32 := hmid.2.1
  have hθq : ‖additiveThetaInner G (y'.1, y'.2)‖ ≤ 3 / 32 := hmid.2.2.1
  have hHQ' : y'.1 (slotHQ m) =
      Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G y) :=
    hHQ.trans (additiveGeom_argument_formulas hmodel X G y).1
  have hHq' : y'.1 (slotHq m) =
      Complex.exp (-(1 / (X.denominator : ℂ)) * innerLeadLog G r₀ y) :=
    hHq.trans ((additiveGeom_argument_formulas hmodel X G y).2.2.2.2 r₀ hc).1
  obtain ⟨zQ, hzQdef⟩ : ∃ z : ℂ, z = invClockQ hmodel X G (y'.1, y'.2) := ⟨_, rfl⟩
  obtain ⟨zq, hzqdef⟩ : ∃ z : ℂ, z = invClockInner X G (y'.1, y'.2) := ⟨_, rfl⟩
  obtain ⟨ζ, hζdef⟩ : ∃ z : Fin 5 → ℂ, z = additiveSmallArgs hmodel X G (y'.1, y'.2) :=
    ⟨_, rfl⟩
  obtain ⟨Lm, hLmdef⟩ : ∃ z : ℂ,
      z = largePrefactorUnit hmodel X G r₀ π uExp vExp (y'.1, y'.2) := ⟨_, rfl⟩
  have hQn : ‖zQ‖ ≤ 32 / 29 * Real.exp (-(outerLeadLog hmodel G y).re) := by
    rw [hzQdef]
    exact inv_clock_norm_le X.denominator X.denominator_pos (outerLeadLog hmodel G y)
      (y'.1 (slotHQ m)) (additiveThetaQ hmodel G (y'.1, y'.2)) hHQ' hθQ
  have hqn : ‖zq‖ ≤ 32 / 29 * Real.exp (-(innerLeadLog G r₀ y).re) := by
    rw [hzqdef]
    exact inv_clock_norm_le X.denominator X.denominator_pos (innerLeadLog G r₀ y)
      (y'.1 (slotHq m)) (additiveThetaInner G (y'.1, y'.2)) hHq' hθq
  have hzQ4 : ‖zQ‖ ≤ 4 / binAnchor p := hQn.trans (exp_neg_le_div_binAnchor p _ hp)
  have hzq4 : ‖zq‖ ≤ 4 / binAnchor p' := hqn.trans (exp_neg_le_div_binAnchor p' _ hp')
  have hζ : ‖ζ‖ ≤ X.radius := by
    rw [hζdef]
    exact hmid.2.2.2.trans (by linarith [X.radius_positive])
  have hLmb : ‖Lm‖ ≤ M := by
    rw [hLmdef]
    exact hU _ hmid
  have hA : 0 < binAnchor p := binAnchor_pos p
  have hJ : (binOrderOuter X G word sign n' p : ℝ) ≤
      (3 / 4) * propOuter X G word sign n' * binAnchor p := by
    unfold binOrderOuter
    exact Nat.floor_le
      (mul_nonneg (mul_nonneg (by norm_num) (propOuter_pos X G word sign n').le) hA.le)
  have hAz : binAnchor p * ‖zQ‖ ≤ 4 := by
    calc binAnchor p * ‖zQ‖ ≤ binAnchor p * (4 / binAnchor p) :=
          mul_le_mul_of_nonneg_left hzQ4 hA.le
      _ = 4 := by field_simp [hA.ne']
  have hsmall : Gf * (binOrderOuter X G word sign n' p : ℝ) * ‖zQ‖ ≤ 1 / 2 := by
    calc Gf * (binOrderOuter X G word sign n' p : ℝ) * ‖zQ‖
        ≤ Gf * ((3 / 4) * propOuter X G word sign n' * binAnchor p) * ‖zQ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hGf.le) (norm_nonneg _)
      _ = (3 / 4) * (Gf * propOuter X G word sign n') * (binAnchor p * ‖zQ‖) := by ring
      _ ≤ (3 / 4) * (1 / 8) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcap (by norm_num)) hAz
            (mul_nonneg hA.le (norm_nonneg _)) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℂ, ∀ r, S r =
      ∑ q ∈ Finset.range (binOrderInner X word sign n' p'),
        chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y'.2)) ζ * zq ^ q :=
    ⟨fun r => ∑ q ∈ Finset.range (binOrderInner X word sign n' p'),
      chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y'.2)) ζ * zq ^ q,
      fun r => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℂ, ∀ r, g r = zQ ^ r * S r :=
    ⟨fun r => zQ ^ r * S r, fun r => rfl⟩
  have hdouble : additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p'
      (y'.1, (0, y'.2)) = Lm * ∑ r ∈ Finset.range (binOrderOuter X G word sign n' p), g r := by
    dsimp only [additivePrefix_doubleFormalKernel]
    rw [← hLmdef, ← hzQdef, ← hzqdef, ← hζdef]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hg r, hS r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hinner : additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp N p'
      (y'.1, (0, y'.2)) = Lm * ∑ r ∈ Finset.range N, g r := by
    dsimp only [additivePrefix_innerFormalKernel]
    rw [← hLmdef, ← hzQdef, ← hzqdef, ← hζdef]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hg r, hS r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hsplit := Finset.sum_range_add_sum_Ico g hN
  have hdiff : additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p'
      (y'.1, (0, y'.2)) - additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp N p'
      (y'.1, (0, y'.2)) = Lm * ∑ r ∈ Finset.Ico N (binOrderOuter X G word sign n' p), g r := by
    rw [hdouble, hinner, ← hsplit]
    ring
  have htail_c : ∀ j ∈ Finset.Ico N (binOrderOuter X G word sign n' p),
      ‖S j / (Cf : ℂ)‖ ≤ Gf ^ (j + 1) * (j.factorial : ℝ) := by
    intro j _
    rw [norm_div, Complex.norm_of_nonneg hCf0.le, div_le_iff₀ hCf0, hS j]
    have hb := hformal j p' ζ (chartBoundedOrd G y'.2) zq hζ hroom hzq4
    rw [show Gf ^ (j + 1) * (j.factorial : ℝ) * Cf = Cf * Gf ^ (j + 1) * (j.factorial : ℝ) by ring]
    exact hb
  have htail : ‖∑ r ∈ Finset.Ico N (binOrderOuter X G word sign n' p), S r / (Cf : ℂ) * zQ ^ r‖ ≤
      2 * (Gf ^ (N + 1) * (N.factorial : ℝ) * ‖zQ‖ ^ N) :=
    gevrey_tail_le_twice_first hGf.le (fun r => S r / (Cf : ℂ)) zQ htail_c hsmall
  have hgsum_eq : ∑ r ∈ Finset.Ico N (binOrderOuter X G word sign n' p), g r =
      (Cf : ℂ) * ∑ r ∈ Finset.Ico N (binOrderOuter X G word sign n' p), S r / (Cf : ℂ) * zQ ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcancel : (Cf : ℂ) * (S r / (Cf : ℂ)) = S r := by field_simp
    rw [hg r]
    calc zQ ^ r * S r = zQ ^ r * ((Cf : ℂ) * (S r / (Cf : ℂ))) := by rw [hcancel]
      _ = (Cf : ℂ) * (S r / (Cf : ℂ) * zQ ^ r) := by ring
  have hgbound : ‖∑ r ∈ Finset.Ico N (binOrderOuter X G word sign n' p), g r‖ ≤
      Cf * (2 * (Gf ^ (N + 1) * (N.factorial : ℝ) * ‖zQ‖ ^ N)) := by
    rw [hgsum_eq, norm_mul, Complex.norm_of_nonneg hCf0.le]
    exact mul_le_mul_of_nonneg_left htail hCf0.le
  have hpowb : ‖zQ‖ ^ N ≤
      (32 / 29) ^ N * Real.exp (-((N : ℝ) * (outerLeadLog hmodel G y).re)) := by
    calc ‖zQ‖ ^ N ≤ (32 / 29 * Real.exp (-(outerLeadLog hmodel G y).re)) ^ N :=
          pow_le_pow_left₀ (norm_nonneg _) hQn N
      _ = (32 / 29) ^ N * Real.exp (-(outerLeadLog hmodel G y).re) ^ N := mul_pow _ _ _
      _ = (32 / 29) ^ N * Real.exp (-((N : ℝ) * (outerLeadLog hmodel G y).re)) := by
          rw [← Real.exp_nat_mul, mul_neg]
  rw [hdiff]
  calc ‖Lm * ∑ r ∈ Finset.Ico N (binOrderOuter X G word sign n' p), g r‖
      = ‖Lm‖ * ‖∑ r ∈ Finset.Ico N (binOrderOuter X G word sign n' p), g r‖ := norm_mul _ _
    _ ≤ M * (Cf * (2 * (Gf ^ (N + 1) * (N.factorial : ℝ) * ‖zQ‖ ^ N))) :=
        mul_le_mul hLmb hgbound (norm_nonneg _) hM
    _ ≤ M * (Cf * (2 * (Gf ^ (N + 1) * (N.factorial : ℝ) *
          ((32 / 29) ^ N * Real.exp (-((N : ℝ) * (outerLeadLog hmodel G y).re)))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpowb hK0) (by norm_num)) hCf0.le) hM
    _ = M * (Cf * (2 * (Gf ^ (N + 1) * (N.factorial : ℝ) * (32 / 29) ^ N))) *
          Real.exp (-((N : ℝ) * (outerLeadLog hmodel G y).re)) := by ring

end Hilbert16.AdditiveA
