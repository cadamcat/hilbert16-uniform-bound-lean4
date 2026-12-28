import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Atoms
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
/-! # An inner factor as an atom -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner SlowChargeInnerLink SlowChargeOuter SlowChargeOuterLink
  chargeArguments chargeFringeTerm chargePrefactor)
open scoped BigOperators

private lemma chargePrefactor_zero (d : ℕ) (q Q : ℂ) :
    chargePrefactor d (0, 0, 0, 0) q Q = 1 := by
  dsimp [chargePrefactor, AdditiveA.chargePower]
  simp

private lemma additiveInnerRoom_ne_zero {θ₀ α₀ : ℝ} {upper : Bool} {q : ℂ}
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) : q ≠ 0 := by
  intro hq0
  dsimp [additiveInnerRoom] at hq
  rw [hq0] at hq
  have h_re : (0 : ℂ).re = 0 := rfl
  have h_im : (0 : ℂ).im = 0 := rfl
  rw [h_re, h_im] at hq
  rcases upper with rfl | rfl
  · simp only [mul_zero, neg_zero] at hq
    exact lt_irrefl 0 hq.2
  · simp only [mul_zero, neg_zero] at hq
    exact lt_irrefl 0 hq.2

private def eval0CLM (a : ℕ) :
    (ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1) →L[ℂ] ℂ :=
  let p1 : ComplexSpace 1 →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)
  let s1 : (ComplexSpace a × ComplexSpace 1) →L[ℂ] ComplexSpace 1 :=
    ContinuousLinearMap.snd ℂ (ComplexSpace a) (ComplexSpace 1)
  let s2 : ((Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1) →L[ℂ] (ComplexSpace a × ComplexSpace 1) :=
    ContinuousLinearMap.snd ℂ (Fin 5 → ℂ) (ComplexSpace a × ComplexSpace 1)
  let s3 : (ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1) →L[ℂ] ((Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1) :=
    ContinuousLinearMap.snd ℂ ℂ ((Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1)
  p1.comp (s1.comp (s2.comp s3))

private def eval0FormalCLM (a : ℕ) :
    ((Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1) →L[ℂ] ℂ :=
  let p1 : ComplexSpace 1 →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)
  let s1 : (ComplexSpace a × ComplexSpace 1) →L[ℂ] ComplexSpace 1 :=
    ContinuousLinearMap.snd ℂ (ComplexSpace a) (ComplexSpace 1)
  let s2 : ((Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1) →L[ℂ] (ComplexSpace a × ComplexSpace 1) :=
    ContinuousLinearMap.snd ℂ (Fin 5 → ℂ) (ComplexSpace a × ComplexSpace 1)
  p1.comp (s1.comp s2)

private lemma analyticOnNhd_eval0 (a : ℕ) (s : Set (ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1)) :
    AnalyticOnNhd ℂ (fun p => p.2.2.2 (0 : Fin 1)) s := by
  have h : (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => p.2.2.2 (0 : Fin 1)) =
      eval0CLM a := by ext p; rfl
  rw [h]
  exact (eval0CLM a).analyticOnNhd s

private lemma analyticOnNhd_eval0Formal (a : ℕ) (s : Set ((Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1)) :
    AnalyticOnNhd ℂ (fun p => p.2.2 (0 : Fin 1)) s := by
  have h : (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => p.2.2 (0 : Fin 1)) =
      eval0FormalCLM a := by ext p; rfl
  rw [h]
  exact (eval0FormalCLM a).analyticOnNhd s

private lemma sum_range_outer (n : ℕ) (c : ℂ) (x : ℂ) :
    ∑ j ∈ Finset.range (n + 1), (if j = 0 then c else 0) * x ^ j = c := by
  rw [Finset.sum_range_succ']
  have htail : ∑ i ∈ Finset.range n, (if (i + 1) = 0 then c else 0) * x ^ (i + 1) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp
  rw [htail]
  simp

private lemma sum_range_outerFormal_zero (n : ℕ) (c : ℂ) (x : ℂ) :
    ∑ k ∈ Finset.range (n + 1), (if 0 = 0 ∧ k = 0 then c else 0) * x ^ k = c := by
  have : (fun k => (if 0 = 0 ∧ k = 0 then c else 0) * x ^ k) =
         (fun k => (if k = 0 then c else 0) * x ^ k) := by
    ext k
    simp
  rw [this]
  exact sum_range_outer n c x

private lemma sum_range_outerFormal_ne (n : ℕ) {j : ℕ} (hj : j ≠ 0) (c : ℂ) (x : ℂ) :
    ∑ k ∈ Finset.range (n + 1), (if j = 0 ∧ k = 0 then c else 0) * x ^ k = 0 := by
  have : (fun k => (if j = 0 ∧ k = 0 then c else 0) * x ^ k) = fun _ => 0 := by
    ext k
    simp [hj]
  rw [this]
  simp

/-- An actual inner quantity with an inner factor is the value of an atom (prefactor `0`, one slot, outer series the slot itself).
Proof sketch: `slots := 1`, `inner 0 := I`, `outer.center := 0`, `outer.radius := 2 (g + C₀ + 1)` (`g := I.gevrey`, `C₀` from
`I.innerInfinite_bound 0`), `outer.outer j q ζ w v := if j = 0 then v 0 else 0`, `outerFormal j k := if j = 0 ∧ k = 0 then v 0 else 0`,
`formalRadius := I.formalRadius`, `gevrey := radius + 1`; analytic (continuous linear in `v`), bounds (`‖v 0‖ ≤ ‖v‖ < center + radius`),
`outer_formal` exact for `J ≥ 1`; `formalRadius_le` by `le_refl`; `inner_mem` from `I.inner_bound`, `formal_mem` from `I.innerFormal_bound 0`
(`g ^ 1 * 0! = g`), `infinite_mem` from `I.innerInfinite_bound 0`. `outerActual R q Q w v := v 0`, link exact (`J ≥ 1` since
`p ‖Q‖ ≤ 2 J`, `‖Q‖ > 0`), `innerActual 0 := f`. `chargePrefactor d (0,0,0,0) q Q = 1` (`cpow_zero`, `pow_zero`).
Source: `06-additive.tex:1162–1196`. -/
theorem SlowChargeAtom.exists_ofInner {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (hr : 0 < r) (I : SlowChargeInner d r θ₀ α₀ room upper) {f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (hf : SlowChargeInnerLink s₀ I f) :
    ∃ A : SlowChargeAtom d r θ₀ s₀ α₀ room upper, ∀ R q Q w, A.value R q Q w = f R q Q w := by
  obtain ⟨C₀, hC₀⟩ := I.innerInfinite_bound 0
  let radius : ℝ := 2 * (I.gevrey + |C₀| + 1)
  have hg : 1 ≤ I.gevrey := I.one_le_gevrey
  have hrad_pos : 0 < radius := by
    have : 0 ≤ |C₀| := abs_nonneg C₀
    linarith
  have hg_le_rad : I.gevrey ≤ radius / 2 := by
    have : 0 ≤ |C₀| := abs_nonneg C₀
    linarith
  have hC0_le_rad : C₀ ≤ radius / 2 := by
    have : C₀ ≤ |C₀| := le_abs_self C₀
    linarith
  let gevrey_outer : ℝ := radius + 1
  have hgev_ge_one : 1 ≤ gevrey_outer := by linarith
  have hrad_le_gev : radius ≤ gevrey_outer := by linarith
  let outerSlots : SlowChargeOuterSlots 1 r θ₀ α₀ room upper := {
    center := 0
    radius := radius
    radius_pos := hrad_pos
    outer := fun j _ _ _ v => if j = 0 then v 0 else 0
    outerFormal := fun j k _ _ v => if j = 0 ∧ k = 0 then v 0 else 0
    formalRadius := I.formalRadius
    formalRadius_gt := I.formalRadius_gt
    gevrey := gevrey_outer
    one_le_gevrey := hgev_ge_one
    outer_analytic := by
      intro j
      by_cases hj : j = 0
      · subst hj
        have hfun : (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
            (if (0 : ℕ) = 0 then p.2.2.2 (0 : Fin 1) else 0)) = (fun p => p.2.2.2 0) := by
          ext p; rfl
        rw [hfun]
        exact analyticOnNhd_eval0 a _
      · have hfun : (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
            (if j = 0 then p.2.2.2 (0 : Fin 1) else 0)) = fun _ => 0 := by
          ext p; simp [hj]
        rw [hfun]
        exact analyticOnNhd_const
    outer_bound := by
      intro j q ζ w u hq hζ hw hu
      by_cases hj : j = 0
      · subst hj
        simp only [ite_true]
        have hu_norm : ‖u‖ < radius := mem_ball_zero_iff.mp hu
        have hu0_le : ‖u 0‖ ≤ ‖u‖ := norm_le_pi_norm u 0
        have hu0_lt : ‖u 0‖ < radius := hu0_le.trans_lt hu_norm
        have hu0_le_gev : ‖u 0‖ ≤ gevrey_outer := hu0_lt.le.trans hrad_le_gev
        calc ‖u 0‖ ≤ gevrey_outer := hu0_le_gev
          _ = gevrey_outer ^ (0 + 1) * (Nat.factorial 0 : ℝ) := by simp
      · have : (if j = 0 then u 0 else 0) = 0 := by simp [hj]
        rw [this, norm_zero]
        have hpos : 0 ≤ gevrey_outer ^ (j + 1) := by positivity
        have hfact : 0 ≤ (Nat.factorial j : ℝ) := by positivity
        exact mul_nonneg hpos hfact
    outerFormal_analytic := by
      intro j k
      by_cases hj : j = 0 ∧ k = 0
      · rcases hj with ⟨rfl, rfl⟩
        have hfun : (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
            (if (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 then p.2.2 (0 : Fin 1) else 0)) = (fun p => p.2.2 0) := by
          ext p; rfl
        rw [hfun]
        exact analyticOnNhd_eval0Formal a _
      · have hfun : (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
            (if j = 0 ∧ k = 0 then p.2.2 (0 : Fin 1) else 0)) = fun _ => 0 := by
          ext p; simp [hj]
        rw [hfun]
        exact analyticOnNhd_const
    outerFormal_bound := by
      intro j k ζ w u hζ hw hu
      by_cases hj : j = 0 ∧ k = 0
      · rcases hj with ⟨rfl, rfl⟩
        simp only [and_self, ite_true]
        have hu_norm : ‖u‖ < radius := mem_ball_zero_iff.mp hu
        have hu0_le : ‖u 0‖ ≤ ‖u‖ := norm_le_pi_norm u 0
        have hu0_lt : ‖u 0‖ < radius := hu0_le.trans_lt hu_norm
        have hu0_le_gev : ‖u 0‖ ≤ gevrey_outer := hu0_lt.le.trans hrad_le_gev
        calc ‖u 0‖ ≤ gevrey_outer := hu0_le_gev
          _ = gevrey_outer ^ (0 + 0 + 1) * (Nat.factorial 0 : ℝ) * (Nat.factorial 0 : ℝ) := by simp
      · have : (if j = 0 ∧ k = 0 then u 0 else 0) = 0 := by simp [hj]
        rw [this, norm_zero]
        have hpos : 0 ≤ gevrey_outer ^ (j + k + 1) := by positivity
        have hfact1 : 0 ≤ (Nat.factorial j : ℝ) := by positivity
        have hfact2 : 0 ≤ (Nat.factorial k : ℝ) := by positivity
        exact mul_nonneg (mul_nonneg hpos hfact1) hfact2
    outer_formal := by
      refine ⟨1, by norm_num, fun proportion hprop_pos _ => ?_⟩
      refine ⟨1, 1, by norm_num, by norm_num, fun j q ζ w u hq hζ hw hu J hJ1 hJ2 => ?_⟩
      have hq_ne : q ≠ 0 := additiveInnerRoom_ne_zero hq
      have hq_norm_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
      have hJ_pos : 0 < J := by
        by_contra hzero
        have hJ0 : J = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hzero)
        subst hJ0
        have hpos : 0 < proportion * ‖q‖ := mul_pos hprop_pos hq_norm_pos
        simp only [Nat.cast_zero, mul_zero] at hJ1
        linarith
      obtain ⟨n, rfl⟩ : ∃ n, J = n + 1 := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hJ_pos)
      by_cases hj : j = 0
      · subst hj
        rw [sum_range_outerFormal_zero n (u 0) q⁻¹]
        simp only [ite_true, sub_self, norm_zero]
        positivity
      · rw [sum_range_outerFormal_ne n hj (u 0) q⁻¹]
        simp only [hj, ite_false, sub_zero, norm_zero]
        positivity
  }
  let term : SlowChargeTerm d r θ₀ α₀ room upper := {
    prefactor := (0, 0, 0, 0)
    slots := 1
    outer := outerSlots
    inner := fun _ => I
    formalRadius_le := fun _ => le_rfl
    inner_mem := by
      intro i R q z w hq hqR hz hw hzq
      change ‖I.inner R q z w - 0‖ ≤ radius / 2
      rw [sub_zero]
      calc ‖I.inner R q z w‖ ≤ I.gevrey := I.inner_bound R q z w hq hqR hz hw hzq
        _ ≤ radius / 2 := hg_le_rad
    formal_mem := by
      intro i z w hz hw
      change ‖I.innerFormal 0 z w - 0‖ ≤ radius / 2
      rw [sub_zero]
      calc ‖I.innerFormal 0 z w‖ ≤ I.gevrey ^ (0 + 1) * (Nat.factorial 0 : ℝ) :=
            I.innerFormal_bound 0 z w hz hw
        _ = I.gevrey := by simp
        _ ≤ radius / 2 := hg_le_rad
    infinite_mem := by
      intro i q w hq hw
      change ‖I.innerInfinite 0 q w - 0‖ ≤ radius / 2
      rw [sub_zero]
      calc ‖I.innerInfinite 0 q w‖ ≤ C₀ := hC₀ q w hq hw
        _ ≤ radius / 2 := hC0_le_rad
  }
  let A : SlowChargeAtom d r θ₀ s₀ α₀ room upper := {
    term := term
    outerActual := fun _ _ _ _ v => v 0
    innerActual := fun _ => f
    outer_link := by
      refine ⟨1, by norm_num, fun proportion hprop_pos _ => ?_⟩
      refine ⟨1, 1, 1, by norm_num, by norm_num,
        fun q Q hq hQ w hw R hQR hRQ hqR v hv J hJ1 hJ2 => ?_⟩
      have hQ_pos : 0 < ‖Q‖ := by linarith
      have hJ_pos : 0 < J := by
        by_contra hzero
        have hJ0 : J = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hzero)
        subst hJ0
        have hpos : 0 < proportion * ‖Q‖ := mul_pos hprop_pos hQ_pos
        simp only [Nat.cast_zero, mul_zero] at hJ1
        linarith
      obtain ⟨n, rfl⟩ : ∃ n, J = n + 1 := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hJ_pos)
      rw [sum_range_outer n (v 0) Q⁻¹]
      simp only [sub_self, norm_zero]
      positivity
    inner_link := fun _ => hf
  }
  refine ⟨A, fun R q Q w => ?_⟩
  show chargePrefactor d (0, 0, 0, 0) q Q * f R q Q w = f R q Q w
  rw [chargePrefactor_zero, one_mul]

end Hilbert16.AdditiveB

