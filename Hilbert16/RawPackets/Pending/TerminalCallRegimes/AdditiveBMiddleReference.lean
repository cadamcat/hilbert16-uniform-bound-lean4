import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.MetricSpace.Sequences
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AdditiveActionCoordinate
import Hilbert16.TerminalModels.BoundedActionBounds
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionTime
/-!
# A middle reference for residual additive passages

The source room bounds the full weighted profiles and the original solution
strictly inside the fixed analytic boxes. The reference state and subsequence
are fixed before the accuracy and the finite action cut are chosen.
Source: 06-additive.tex:146–168; 10-terminal.tex:517–555,973–1029;
11-counting.tex:724–767.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Strict source room for the full profiles and the actual original flow.
The two radii are chosen for this independent family before any sequence.
Source: 10-terminal.tex:973–1029. -/
def AdditiveBSourceRoom {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) : Prop :=
  (∃ ρ : ℝ, 0 < ρ ∧ ρ < S.profileRadius ∧
    ∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1,
      let (q, Q, δ, χ, e, d, _, _) := C.layout x
      let v := q + t * (C.outerEndpoint x - q)
      ‖slowProfiles S.slow q Q v χ‖ ≤ ρ ∧
        ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ ≤ ρ ∧
        ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖ ≤ ρ) ∧
  (∃ r : ℝ, 0 < r ∧ r < S.stateRadius ∧
    ∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1,
      |K.solution x t - S.stateCenter| ≤ r)

/-- Length of the original action interval. -/
def additiveBActionLength {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (x : Space a) : ℝ :=
  (C.layout x).2.1 - (C.layout x).1

/-- Physical point at action distance u from the original left endpoint. -/
def additiveBActionPoint {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (x : Space a) (u : ℝ) : ℝ :=
  let q := (C.layout x).1
  let δ := (C.layout x).2.2.1
  q * Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1

/-- The original solution evaluated at its action coordinate. -/
def additiveBActionState {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (x : Space a) (u : ℝ) : ℝ :=
  K.solution x ((additiveBActionPoint C x u - (C.layout x).1) /
    (C.outerEndpoint x - (C.layout x).1))

open Metric

private theorem middle_norm_complexify {n : ℕ} (x : Space n) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
      norm_le_pi_norm (complexify x) j

private theorem middle_complexify_append {m n : ℕ} (A : Space m) (B : Space n) :
    complexify (Fin.append A B) = Fin.append (complexify A) (complexify B) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [complexify]

private theorem middle_fast_value_le (S : AdditiveBSpec) (X : Space S.slow.count) (E : Space S.left.count)
    (H : Space S.right.count) (z : ℝ) (η : Space S.ordinaryDimension)
    (hX : ‖X‖ < S.profileRadius) (hE : ‖E‖ < S.profileRadius / 2)
    (hH : ‖H‖ < S.profileRadius / 2) (hz : |z - S.stateCenter| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    |S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
        (fun _ : Fin 1 => z)) η)| ≤
      (2 * S.field.bound / S.profileRadius) * (‖E‖ ⊔ ‖H‖) := by
  have hρ : 0 < S.profileRadius := S.profileRadius_positive
  set s : ℝ := ‖E‖ ⊔ ‖H‖ with hs
  have hsnn : 0 ≤ s := le_trans (norm_nonneg _) (le_max_left _ _)
  have hs2 : s < S.profileRadius / 2 := max_lt hE hH
  have hzC : ‖((z : ℝ) : ℂ) - ((S.stateCenter : ℝ) : ℂ)‖ < S.stateRadius := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  have hηC : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius := by
    have heq : complexify η - complexify S.parameterCenter =
        complexify (η - S.parameterCenter) := by
      funext j
      simp [complexify, Complex.ofReal_sub]
    rw [heq, middle_norm_complexify]
    exact hη
  have hXc : ‖complexify X‖ < S.profileRadius := by rw [middle_norm_complexify]; exact hX
  set ARGS : ℂ → ComplexSpace (S.slow.count + S.left.count + S.right.count + 1 +
      S.ordinaryDimension) :=
    fun lam => Fin.append (Fin.append (Fin.append (Fin.append (complexify X) (lam • complexify E))
      (lam • complexify H)) (fun _ : Fin 1 => ((z : ℝ) : ℂ))) (complexify η) with hARGS
  set ψ : ℂ → ℂ := fun lam => S.field.value (ARGS lam) with hψ
  have hψ0 : ψ 0 = 0 := by
    have hzero := S.zero_fast (complexify X) ((z : ℝ) : ℂ) (complexify η) hXc hzC hηC
    simpa [hψ, hARGS, zero_smul] using hzero
  have hARGS1 : ARGS 1 = complexify (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
      (fun _ : Fin 1 => z)) η) := by
    simp only [hARGS, one_smul, middle_complexify_append]
    rfl
  have hval1 : S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
      (fun _ : Fin 1 => z)) η) = (ψ 1).re := by
    simp only [hψ]
    rw [hARGS1]
    rfl
  rw [hval1]
  have hre : |(ψ 1).re| ≤ ‖ψ 1‖ := Complex.abs_re_le_norm _
  by_cases hs0 : s = 0
  · have hE0 : E = 0 :=
      norm_eq_zero.mp (le_antisymm (hs0 ▸ le_max_left _ _) (norm_nonneg _))
    have hH0 : H = 0 :=
      norm_eq_zero.mp (le_antisymm (hs0 ▸ le_max_right _ _) (norm_nonneg _))
    have hc0 : ∀ n, complexify (0 : Space n) = 0 := fun n => by
      funext
      simp [complexify]
    have h1 : ψ 1 = ψ 0 := by
      simp only [hψ, hARGS, hE0, hH0, hc0, smul_zero]
    rw [h1, hψ0, hs0]
    simp
  · have hspos : 0 < s := lt_of_le_of_ne hsnn (Ne.symm hs0)
    set R : ℝ := S.profileRadius / (2 * s) with hR
    have h2s : (0 : ℝ) < 2 * s := by linarith
    have hR1 : 1 < R := by
      rw [hR, lt_div_iff₀ h2s]
      linarith
    have hRs : R * s = S.profileRadius / 2 := by
      rw [hR]
      field_simp
    have hroom : ∀ lam ∈ ball (0 : ℂ) R, ARGS lam ∈ S.field.domain := by
      intro lam hlam
      rw [mem_ball, dist_zero_right] at hlam
      have hls : ‖lam‖ * s < S.profileRadius / 2 := by
        have := mul_lt_mul_of_pos_right hlam hspos
        rwa [hRs] at this
      refine S.larger_room _ _ _ _ _ hXc ?_ ?_ hzC hηC
      · rw [norm_smul, middle_norm_complexify]
        have := mul_le_mul_of_nonneg_left (le_max_left ‖E‖ ‖H‖) (norm_nonneg lam)
        linarith
      · rw [norm_smul, middle_norm_complexify]
        have := mul_le_mul_of_nonneg_left (le_max_right ‖E‖ ‖H‖) (norm_nonneg lam)
        linarith
    have hARGSan : ∀ lam : ℂ, AnalyticAt ℂ ARGS lam := by
      intro lam
      refine AnalyticAt.pi fun i => ?_
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
          · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
            · simp only [hARGS, Fin.append_left]
              exact analyticAt_const
            · simp only [hARGS, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul]
              exact analyticAt_id.mul analyticAt_const
          · simp only [hARGS, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul]
            exact analyticAt_id.mul analyticAt_const
        · simp only [hARGS, Fin.append_left, Fin.append_right]
          exact analyticAt_const
      · simp only [hARGS, Fin.append_right]
        exact analyticAt_const
    have hdiff : DifferentiableOn ℂ ψ (ball (0 : ℂ) R) := fun lam hlam =>
      ((S.field.analytic _ (hroom lam hlam)).comp
        (hARGSan lam)).differentiableAt.differentiableWithinAt
    have hmaps : MapsTo ψ (ball (0 : ℂ) R) (closedBall (ψ 0) S.field.bound) := by
      intro lam hlam
      rw [mem_closedBall, hψ0, dist_zero_right]
      exact S.field.bounded _ (hroom lam hlam)
    have h1mem : (1 : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right, norm_one]
      exact hR1
    have hSch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1mem
    rw [hψ0, dist_zero_right, dist_zero_right, norm_one, mul_one] at hSch
    have hReq : S.field.bound / R = (2 * S.field.bound / S.profileRadius) * s := by
      rw [hR]
      field_simp
    exact hre.trans (hReq ▸ hSch)

/-- The actual positive inverse realizes its original action value.
Source: 10-terminal.tex:530–540. -/
theorem additiveB_action_point_spec (q δ u : ℝ) (hq : 0 < q)
    (hδ : |δ| < 1 / 4) (hu : 0 ≤ u) :
    q ≤ q * Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1 ∧
      action q δ (q * Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1) = q + u := by
  let y := Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1
  have hum : 0 ≤ u / q := div_nonneg hu hq.le
  have hy := Hilbert16.TerminalModels.boundedActionTime_ge_one δ (u / q) 1 hδ hum (by norm_num)
  have hs := (Hilbert16.TerminalModels.boundedActionTime_spec δ (u / q) 1 hδ
    (by nlinarith only [hum])).2.1
  refine ⟨by nlinarith only [hy, hq], ?_⟩
  change q * y + δ * q * Real.log (q * y / q) = q + u
  rw [mul_div_cancel_left₀ _ hq.ne']
  have hmul := congrArg (fun t : ℝ => q * t) hs
  dsimp only [y] at *
  field_simp at hmul ⊢
  nlinarith only [hmul]

private theorem middle_point_mem (q Q δ p u : ℝ) (hq : 0 < q)
    (hδ : |δ| < 1 / 4) (hp : q < p) (hQ : action q δ p = Q)
    (hu : u ∈ Icc (0 : ℝ) (Q - q)) :
    q * Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1 ∈ Icc q p := by
  have hspec := additiveB_action_point_spec q δ u hq hδ hu.1
  have hgamma : |δ * q| ≤ q / 2 := by
    rw [abs_mul, abs_of_pos hq]
    nlinarith only [hδ, hq]
  have hmono : StrictMonoOn (action q δ) (Ici q) := by
    change StrictMonoOn (Hilbert16.TerminalModels.additiveAction q (δ * q)) (Ici q)
    exact Hilbert16.TerminalModels.strictMonoOn_additiveAction q (δ * q) hq hgamma
  refine ⟨hspec.1, ?_⟩
  by_contra h
  have hh := hmono hp.le hspec.1 (lt_of_not_ge h)
  rw [hQ, hspec.2] at hh
  linarith only [hh, hu.2]

private theorem middle_point_deriv (q δ u : ℝ) (hq : 0 < q)
    (hδ : |δ| < 1 / 4) (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ => q * Hilbert16.TerminalModels.boundedActionTime (δ, t / q) 1)
      (Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1 /
        (Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1 + δ)) u := by
  have heq (t : ℝ) : Hilbert16.TerminalModels.boundedActionTime (δ, t / q) 1 =
      Hilbert16.TerminalModels.boundedActionTime (δ, 1 / q) t := by
    unfold Hilbert16.TerminalModels.boundedActionTime Hilbert16.TerminalModels.boundedActionArgument
    congr 2
    ring
  simp_rw [heq]
  have hd := (Hilbert16.TerminalModels.hasDerivAt_boundedActionTime δ (1 / q) u hδ
    (by nlinarith only [mul_nonneg (one_div_pos.mpr hq).le hu])).const_mul q
  convert hd using 1 <;> field_simp <;> ring

private theorem middle_power_bound {k : ℕ} (p : Fin k → ℚ) (l h : ℝ) (hl : 0 < l) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc l h, ∀ j, |t ^ (p j : ℝ)| ≤ B := by
  have hc : ContinuousOn (fun t : ℝ => ‖fun j : Fin k => t ^ (p j : ℝ)‖) (Icc l h) := by
    apply ContinuousOn.norm
    apply continuousOn_pi.mpr
    intro j t ht
    exact (Real.continuousAt_rpow_const t (p j : ℝ) (Or.inl (hl.trans_le ht.1).ne')).continuousWithinAt
  obtain ⟨b, hb⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max 1 b, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro t ht j
  exact (norm_le_pi_norm (fun j : Fin k => t ^ (p j : ℝ)) j).trans
    ((hb ⟨t, ht, rfl⟩).trans (le_max_right _ _))

private theorem middle_admission {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) {x : Space a} (hx : x ∈ K.domain) :
    let (q, Q, δ, _, e, d, _, η) := C.layout x
    0 < q ∧ 4 * q < Q ∧ |δ| < 1 / 4 ∧ ‖e‖ ≤ C.amplitude ∧
      ‖d‖ ≤ C.amplitude ∧ ‖η - S.parameterCenter‖ < S.parameterRadius := by
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  have hm := (C.admitted x).mp hx
  change C.threshold < (C.layout x).1 ∧ 4 * (C.layout x).1 < (C.layout x).2.1 ∧
    |(C.layout x).2.2.1| < C.amplitude ∧ ‖(C.layout x).2.2.2.1‖ < C.amplitude ∧
    ‖(C.layout x).2.2.2.2.1‖ < C.amplitude ∧ ‖(C.layout x).2.2.2.2.2.1‖ < C.amplitude ∧
    |(C.layout x).2.2.2.2.2.2.1 - S.stateCenter| < C.inputRadius ∧
    ‖(C.layout x).2.2.2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack at hm
  simp only [hl] at hm ⊢
  exact ⟨lt_trans zero_lt_one (C.threshold_large.trans hm.1), hm.2.1,
    hm.2.2.1.trans (lt_of_lt_of_le C.amplitude_small (min_le_right _ _)),
    hm.2.2.2.2.1.le, hm.2.2.2.2.2.1.le, hm.2.2.2.2.2.2.2.trans C.parameterSlack_small⟩

private theorem middle_time_mem {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) {x : Space a} (hx : x ∈ K.domain)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (additiveBActionLength C x)) :
    (additiveBActionPoint C x u - (C.layout x).1) /
      (C.outerEndpoint x - (C.layout x).1) ∈ Icc (0 : ℝ) 1 := by
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  have hm := middle_admission C hx
  have he := C.endpoint x hx
  simp only [hl] at hm he
  simp only [additiveBActionLength, hl] at hu
  have hv := middle_point_mem q Q δ (C.outerEndpoint x) u hm.1 hm.2.2.1 he.1 he.2 hu
  simp only [additiveBActionPoint, hl]
  change (q * Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1 - q) /
    (C.outerEndpoint x - q) ∈ Icc (0 : ℝ) 1
  have hden := sub_pos.mpr he.1
  exact ⟨div_nonneg (sub_nonneg.mpr hv.1) hden.le,
    (div_le_one hden).mpr (sub_le_sub_right hv.2 q)⟩

/-- The original solution obeys the exact equation in its action coordinate.
Source: 10-terminal.tex:521–528. -/
theorem additiveB_action_state_derivative {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) {x : Space a} (hx : x ∈ K.domain)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (additiveBActionLength C x)) :
    let (q, Q, δ, χ, e, d, _, η) := C.layout x
    let v := additiveBActionPoint C x u
    let y := Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1
    HasDerivAt (additiveBActionState C x)
      (y / (y + δ) * S.field.realValue
        (Fin.append (Fin.append (Fin.append (Fin.append (slowProfiles S.slow q Q v χ)
          (additiveLeftProfiles S.left S.leftPower q δ v e))
          (additiveRightProfiles S.right S.rightPower q Q δ v d))
          (fun _ : Fin 1 => additiveBActionState C x u)) η)) u := by
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  have hm := middle_admission C hx
  have he := C.endpoint x hx
  simp only [hl] at hm he ⊢
  let t := (additiveBActionPoint C x u - q) / (C.outerEndpoint x - q)
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    simpa only [hl] using middle_time_mem C hx hu
  have hfield := C.field_identity x t (K.solution x t) (K.solution_room x hx t ht) hx
  simp only [hl] at hfield
  have hphysical : q + t * (C.outerEndpoint x - q) = additiveBActionPoint C x u := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ (sub_pos.mpr he.1).ne']
    ring
  rw [hphysical] at hfield
  have hd := ((middle_point_deriv q δ u hm.1 hm.2.2.1 hu.1).sub_const q).div_const
    (C.outerEndpoint x - q)
  have hd' : HasDerivAt (fun v => (additiveBActionPoint C x v - q) / (C.outerEndpoint x - q))
      ((Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1 /
        (Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1 + δ)) /
        (C.outerEndpoint x - q)) u := by
    simpa only [additiveBActionPoint, hl] using hd
  have hcomp := (K.solution_derivative x hx t ht).comp u hd'
  rw [hfield] at hcomp
  convert hcomp using 1
  · funext v
    simp only [additiveBActionState, additiveBActionPoint, hl, Function.comp_apply]
  · dsimp only [additiveBActionState]
    simp only [hl]
    dsimp only [t]
    field_simp [(sub_pos.mpr he.1).ne']
    <;> ring

private theorem middle_ratios (q Q δ u R : ℝ) (hq : 0 < q) (hQ : 4 * q < Q)
    (hδ : |δ| < 1 / 4) (hR : (Q - q) / q ≤ R) (hu : u ∈ Icc (0 : ℝ) (Q - q)) :
    let y := Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1
    y ∈ Icc (1 / (2 + |R|)) (2 + 2 * |R|) ∧
      q * y / Q ∈ Icc (1 / (2 + |R|)) (2 + 2 * |R|) := by
  let y := Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1
  have hden : 0 < 2 + |R| := by positivity
  have hl : 0 < 1 / (2 + |R|) := one_div_pos.mpr hden
  have hl1 : 1 / (2 + |R|) ≤ 1 := (div_le_one hden).mpr (by nlinarith only [abs_nonneg R])
  have hRq := (div_le_iff₀ hq).mp hR
  have hur : u / q ≤ R := (div_le_iff₀ hq).mpr (hu.2.trans hRq)
  have hy1 : 1 ≤ y := Hilbert16.TerminalModels.boundedActionTime_ge_one δ (u / q) 1 hδ
    (div_nonneg hu.1 hq.le) (by norm_num)
  have hyb := (Hilbert16.TerminalModels.boundedActionTime_bounds δ (u / q) 1 hδ
    (div_nonneg hu.1 hq.le) (by norm_num)).2
  have hyH : y ≤ 2 + 2 * |R| := by
    dsimp only [y]
    nlinarith only [hyb, hur, le_abs_self R, abs_nonneg R]
  have hQpos : 0 < Q := by linarith only [hq, hQ]
  have hQb : Q ≤ (2 + |R|) * q := by nlinarith only [hRq, le_abs_self R, hq]
  have hlow : 1 / (2 + |R|) ≤ q * y / Q := by
    apply (le_div_iff₀ hQpos).mpr
    have hb := mul_le_mul_of_nonneg_left hQb hl.le
    have hc : 1 / (2 + |R|) * ((2 + |R|) * q) = q := by field_simp
    rw [hc] at hb
    nlinarith only [hb, hy1, hq]
  have hhigh : q * y / Q ≤ y := by
    apply (div_le_iff₀ hQpos).mpr
    nlinarith only [hy1, hQ, hq]
  exact ⟨⟨hl1.trans hy1, hyH⟩, ⟨hlow, hhigh.trans hyH⟩⟩

private theorem middle_weighted_norm {k : ℕ} (w : Fin k → ℕ) (hw : ∀ j, 0 < w j)
    (e f : Space k) (A B t : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (he : ‖e‖ ≤ A) (hf : ∀ j, |f j| ≤ B) :
    ‖fun j => e j * f j * Real.exp (-(w j : ℝ) * t)‖ ≤ A * B * Real.exp (-t) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp]
  have hej : |e j| ≤ A := (norm_le_pi_norm e j).trans he
  have hweight : (1 : ℝ) ≤ w j := by exact_mod_cast hw j
  have hexp : Real.exp (-(w j : ℝ) * t) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by nlinarith only [hweight, ht])
  exact mul_le_mul (mul_le_mul hej (hf j) (abs_nonneg _) hA) hexp
    (Real.exp_pos _).le (mul_nonneg hA hB)

private theorem middle_profile_bounds {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (R : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ K.domain,
      additiveBActionLength C x / (C.layout x).1 ≤ R →
      ∀ u ∈ Icc (0 : ℝ) (additiveBActionLength C x),
        let (q, Q, δ, _, e, d, _, _) := C.layout x
        let v := additiveBActionPoint C x u
        ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ ≤ A * Real.exp (-u) ∧
        ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖ ≤
          A * Real.exp (-(additiveBActionLength C x - u)) := by
  obtain ⟨B, hB, hleft⟩ := middle_power_bound S.leftPower (1 / (2 + |R|)) (2 + 2 * |R|)
    (by positivity)
  obtain ⟨D, hD, hright⟩ := middle_power_bound S.rightPower (1 / (2 + |R|)) (2 + 2 * |R|)
    (by positivity)
  refine ⟨C.amplitude * max B D, mul_pos C.amplitude_positive (lt_of_lt_of_le hB (le_max_left _ _)), ?_⟩
  intro x hx hR u hu
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  have hm := middle_admission C hx
  simp only [hl] at hm ⊢
  simp only [additiveBActionLength, hl] at hR hu ⊢
  have hr := middle_ratios q Q δ u R hm.1 hm.2.1 hm.2.2.1 hR hu
  have hs := (additiveB_action_point_spec q δ u hm.1 hm.2.2.1 hu.1).2
  let v := q * Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1
  change action q δ v = q + u at hs
  have hvq : v / q = Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1 :=
    mul_div_cancel_left₀ _ hm.1.ne'
  have hv : additiveBActionPoint C x u = v := by simp only [additiveBActionPoint, hl, v]
  rw [hv]
  constructor
  · have hb := middle_weighted_norm S.left.weight S.left.positive e
      (fun j => (v / q) ^ (S.leftPower j : ℝ)) C.amplitude (max B D) u
      C.amplitude_positive.le (hB.le.trans (le_max_left _ _)) hu.1 hm.2.2.2.1
      (fun j => by rw [hvq]; exact (hleft _ hr.1 j).trans (le_max_left _ _))
    unfold additiveLeftProfiles
    rw [hs]
    simp only [add_sub_cancel_left, hvq, Real.rpow_eq_pow]
    simpa only [hvq] using hb
  · have hb := middle_weighted_norm S.right.weight S.right.positive d
      (fun j => (v / Q) ^ (S.rightPower j : ℝ)) C.amplitude (max B D) (Q - q - u)
      C.amplitude_positive.le (hB.le.trans (le_max_left _ _)) (sub_nonneg.mpr hu.2) hm.2.2.2.2.1
      (fun j => (hright _ hr.2 j).trans (le_max_right _ _))
    have heq : Q - (q + u) = Q - q - u := by ring
    unfold additiveRightProfiles
    rw [hs, heq]
    exact hb

private theorem middle_state_forcing {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (hsource : AdditiveBSourceRoom C)
    {x : Space a} (hx : x ∈ K.domain) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (additiveBActionLength C x)) :
    let (q, Q, δ, _, e, d, _, _) := C.layout x
    let v := additiveBActionPoint C x u
    ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ < S.profileRadius / 2 →
    ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖ < S.profileRadius / 2 →
    |deriv (additiveBActionState C x) u| ≤ (2 * (2 * S.field.bound / S.profileRadius)) *
      (‖additiveLeftProfiles S.left S.leftPower q δ v e‖ +
        ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖) := by
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  simp only [hl]
  intro hE hH
  have hm := middle_admission C hx
  have he := C.endpoint x hx
  have hd := additiveB_action_state_derivative C hx hu
  simp only [hl] at hm he hd
  rw [hd.deriv]
  let t := (additiveBActionPoint C x u - q) / (C.outerEndpoint x - q)
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    simpa only [hl] using middle_time_mem C hx hu
  have hphysical : q + t * (C.outerEndpoint x - q) = additiveBActionPoint C x u := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ (sub_pos.mpr he.1).ne']
    ring
  obtain ⟨ρ, hρ, hρS, hp⟩ := hsource.1
  have hp' := hp x hx t ht
  simp only [hl] at hp'
  rw [hphysical] at hp'
  have hz : |additiveBActionState C x u - S.stateCenter| < S.stateRadius := by
    simpa only [additiveBActionState, hl] using C.trajectory_room x hx t ht
  have hb := middle_fast_value_le S
    (slowProfiles S.slow q Q (additiveBActionPoint C x u) χ)
    (additiveLeftProfiles S.left S.leftPower q δ (additiveBActionPoint C x u) e)
    (additiveRightProfiles S.right S.rightPower q Q δ (additiveBActionPoint C x u) d)
    (additiveBActionState C x u) η (hp'.1.trans_lt hρS) hE hH hz hm.2.2.2.2.2
  let y := Hilbert16.TerminalModels.boundedActionTime (δ, u / q) 1
  have hy : 1 ≤ y := Hilbert16.TerminalModels.boundedActionTime_ge_one δ (u / q) 1 hm.2.2.1
    (div_nonneg hu.1 hm.1.le) (by norm_num)
  have hden : 0 < y + δ := by linarith only [hy, (abs_lt.mp hm.2.2.1).1]
  have hc0 : 0 ≤ y / (y + δ) := div_nonneg (by linarith only [hy]) hden.le
  have hc2 : y / (y + δ) ≤ 2 := (div_le_iff₀ hden).mpr (by
    linarith only [hy, (abs_lt.mp hm.2.2.1).1])
  rw [abs_mul, abs_of_nonneg hc0]
  have hconst : 0 ≤ 2 * S.field.bound / S.profileRadius :=
    div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le) S.profileRadius_positive.le
  have hmax : max ‖additiveLeftProfiles S.left S.leftPower q δ (additiveBActionPoint C x u) e‖
      ‖additiveRightProfiles S.right S.rightPower q Q δ (additiveBActionPoint C x u) d‖ ≤
      ‖additiveLeftProfiles S.left S.leftPower q δ (additiveBActionPoint C x u) e‖ +
      ‖additiveRightProfiles S.right S.rightPower q Q δ (additiveBActionPoint C x u) d‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  calc
    _ ≤ 2 * ((2 * S.field.bound / S.profileRadius) *
        (‖additiveLeftProfiles S.left S.leftPower q δ (additiveBActionPoint C x u) e‖ ⊔
          ‖additiveRightProfiles S.right S.rightPower q Q δ (additiveBActionPoint C x u) d‖)) :=
      mul_le_mul hc2 hb (abs_nonneg _) (by norm_num)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hmax hconst]

private theorem middle_small (A ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ A * Real.exp (-T) < ε := by
  have ht : Tendsto (fun t : ℝ => A * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul A
  exact ((eventually_gt_atTop (0 : ℝ)).and (ht.eventually (gt_mem_nhds hε))).exists

private theorem middle_oscillation (f f' : ℝ → ℝ) (L T A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ u ∈ Icc T (L - T), HasDerivAt f (f' u) u)
    (hb : ∀ u ∈ Icc T (L - T),
      |f' u| ≤ A * (Real.exp (-u) + Real.exp (-(L - u)))) :
    ∀ u ∈ Icc T (L - T), ∀ v ∈ Icc T (L - T),
      |f u - f v| ≤ 4 * A * Real.exp (-T) := by
  let g : ℝ → ℝ := fun u => A * (Real.exp (u - L) - Real.exp (-u))
  let g' : ℝ → ℝ := fun u => A * (Real.exp (-u) + Real.exp (-(L - u)))
  have hg (u : ℝ) : HasDerivAt g (g' u) u := by
    have hd := ((((hasDerivAt_id u).sub_const L).exp).sub ((hasDerivAt_id u).neg.exp)).const_mul A
    convert hd using 1
    · rfl
    · dsimp only [g', id_eq, Pi.neg_apply]
      rw [show -(L - u) = u - L by ring]
      ring
  have hminus : MonotoneOn (fun u => g u - f u) (Icc T (L - T)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro u hu
      exact ((hg u).sub (hf u hu)).continuousAt.continuousWithinAt
    · intro u hu
      exact ((hg u).sub (hf u (interior_subset hu))).differentiableAt.differentiableWithinAt
    · intro u hu
      change 0 ≤ deriv (g - f) u
      rw [((hg u).sub (hf u (interior_subset hu))).deriv]
      exact sub_nonneg.mpr ((le_abs_self _).trans (hb u (interior_subset hu)))
  have hplus : MonotoneOn (fun u => g u + f u) (Icc T (L - T)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro u hu
      exact ((hg u).add (hf u hu)).continuousAt.continuousWithinAt
    · intro u hu
      exact ((hg u).add (hf u (interior_subset hu))).differentiableAt.differentiableWithinAt
    · intro u hu
      change 0 ≤ deriv (g + f) u
      rw [((hg u).add (hf u (interior_subset hu))).deriv]
      have hh := (neg_abs_le (f' u)).trans' (neg_le_neg (hb u (interior_subset hu)))
      change 0 ≤ g' u + f' u
      linarith only [hh]
  have hgBound (u : ℝ) (hu : u ∈ Icc T (L - T)) : |g u| ≤ 2 * A * Real.exp (-T) := by
    have h1 : Real.exp (u - L) ≤ Real.exp (-T) := Real.exp_le_exp.mpr (by linarith only [hu.2])
    have h2 : Real.exp (-u) ≤ Real.exp (-T) := Real.exp_le_exp.mpr (by linarith only [hu.1])
    calc
      |g u| = A * |Real.exp (u - L) - Real.exp (-u)| := by
        dsimp only [g]
        rw [abs_mul, abs_of_nonneg hA]
      _ ≤ A * (Real.exp (u - L) + Real.exp (-u)) :=
        mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs, Real.abs_exp] using (norm_sub_le (Real.exp (u - L)) (Real.exp (-u)))) hA
      _ ≤ 2 * A * Real.exp (-T) := by nlinarith only [h1, h2, hA]
  have hordered (u : ℝ) (hu : u ∈ Icc T (L - T)) (v : ℝ)
      (hv : v ∈ Icc T (L - T)) (huv : u ≤ v) : |f u - f v| ≤ 4 * A * Real.exp (-T) := by
    have hm := hminus hu hv huv
    have hp := hplus hu hv huv
    have hab : |f u - f v| ≤ g v - g u := abs_le.mpr ⟨by linarith only [hm], by linarith only [hp]⟩
    calc
      |f u - f v| ≤ g v - g u := hab
      _ ≤ |g v - g u| := le_abs_self _
      _ ≤ |g v| + |g u| := by simpa only [Real.norm_eq_abs] using norm_sub_le (g v) (g u)
      _ ≤ 4 * A * Real.exp (-T) := by linarith only [hgBound u hu, hgBound v hv]
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · exact hordered u hu v hv huv
  · rw [abs_sub_comm]
    exact hordered v hv u hu hvu

private theorem middle_concentration {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (hsource : AdditiveBSourceRoom C) (R : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∃ D : ℝ, 0 < D ∧ ∀ x ∈ K.domain,
      additiveBActionLength C x / (C.layout x).1 ≤ R →
      ∀ T : ℝ, 0 < T → 2 * T < additiveBActionLength C x →
        A * Real.exp (-T) < S.profileRadius / 2 →
        ∀ u ∈ Icc T (additiveBActionLength C x - T),
          |additiveBActionState C x u -
            additiveBActionState C x (additiveBActionLength C x / 2)| ≤ D * Real.exp (-T) ∧
          let (q, Q, δ, _, e, d, _, _) := C.layout x
          let v := additiveBActionPoint C x u
          ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ ≤ A * Real.exp (-T) ∧
            ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖ ≤ A * Real.exp (-T) := by
  obtain ⟨A, hA, hp⟩ := middle_profile_bounds C R
  let B := 2 * (2 * S.field.bound / S.profileRadius)
  have hB : 0 < B := mul_pos (by norm_num)
    (div_pos (mul_pos (by norm_num) S.field.bound_positive) S.profileRadius_positive)
  refine ⟨A, hA, 4 * (B * A), by positivity, ?_⟩
  intro x hx hR T hT hL hsmall
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  let L := additiveBActionLength C x
  let E := fun u => additiveLeftProfiles S.left S.leftPower q δ (additiveBActionPoint C x u) e
  let H := fun u => additiveRightProfiles S.right S.rightPower q Q δ (additiveBActionPoint C x u) d
  have hmem (u : ℝ) (hu : u ∈ Icc T (L - T)) : u ∈ Icc (0 : ℝ) L :=
    ⟨hT.le.trans hu.1, hu.2.trans (sub_le_self _ hT.le)⟩
  have hp0 (u : ℝ) (hu : u ∈ Icc T (L - T)) :
      ‖E u‖ ≤ A * Real.exp (-u) ∧ ‖H u‖ ≤ A * Real.exp (-(L - u)) := by
    have hh := hp x hx hR u (hmem u hu)
    simpa only [hl] using hh
  have hpT (u : ℝ) (hu : u ∈ Icc T (L - T)) :
      ‖E u‖ ≤ A * Real.exp (-T) ∧ ‖H u‖ ≤ A * Real.exp (-T) := by
    have hh := hp0 u hu
    constructor
    · exact hh.1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg hu.1)) hA.le)
    · exact hh.2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hu.2])) hA.le)
  have hbound (u : ℝ) (hu : u ∈ Icc T (L - T)) :
      |deriv (additiveBActionState C x) u| ≤
        (B * A) * (Real.exp (-u) + Real.exp (-(L - u))) := by
    have hh := middle_state_forcing C hsource hx (hmem u hu)
    simp only [hl] at hh
    have hb : |deriv (additiveBActionState C x) u| ≤ B * (‖E u‖ + ‖H u‖) :=
      hh ((hpT u hu).1.trans_lt hsmall) ((hpT u hu).2.trans_lt hsmall)
    calc
      _ ≤ B * (‖E u‖ + ‖H u‖) := hb
      _ ≤ B * (A * Real.exp (-u) + A * Real.exp (-(L - u))) :=
        mul_le_mul_of_nonneg_left (add_le_add (hp0 u hu).1 (hp0 u hu).2) hB.le
      _ = _ := by ring
  have hd (u : ℝ) (hu : u ∈ Icc T (L - T)) :
      HasDerivAt (additiveBActionState C x) (deriv (additiveBActionState C x) u) u :=
    (additiveB_action_state_derivative C hx (hmem u hu)).differentiableAt.hasDerivAt
  have ho := middle_oscillation (additiveBActionState C x) (deriv (additiveBActionState C x))
    L T (B * A) (mul_pos hB hA).le hd hbound
  have hmid : L / 2 ∈ Icc T (L - T) := ⟨by linarith only [hL], by linarith only [hL]⟩
  intro u hu
  refine ⟨ho u hu (L / 2) hmid, ?_⟩
  simpa only [hl] using hpT u hu

/-- A single reference state controls the entire growing middle interval.
The logarithmic correction has either sign, and every fixed signed profile
power is retained. The action cut may depend on the requested accuracy.
Source: 06-additive.tex:146–168; 10-terminal.tex:517–555,973–1029;
11-counting.tex:724–767. -/
theorem additiveB_middle_reference {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (hsource : AdditiveBSourceRoom C)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (R : ℝ) (hR : ∀ᶠ n in atTop,
      additiveBActionLength C (x n) / (C.layout (x n)).1 ≤ R) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ w : ℝ,
      |w - S.stateCenter| < S.stateRadius ∧
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
        ∀ᶠ n in atTop, 2 * T < additiveBActionLength C (x (σ n)) ∧
          ∀ u ∈ Icc T (additiveBActionLength C (x (σ n)) - T),
            let (q, Q, δ, _, e, d, _, _) := C.layout (x (σ n))
            let v := additiveBActionPoint C (x (σ n)) u
            |additiveBActionState C (x (σ n)) u - w| < ε ∧
              ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ < ε ∧
              ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖ < ε := by
  have hLpos (n : ℕ) : 0 < additiveBActionLength C (x n) := by
    have hm := middle_admission C (hx n)
    rcases hl : C.layout (x n) with ⟨q, Q, δ, χ, e, d, z, η⟩
    simp only [hl] at hm
    simp only [additiveBActionLength, hl]
    nlinarith only [hm.1, hm.2.1]
  have hL : Tendsto (fun n => additiveBActionLength C (x n)) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [hq.eventually_gt_atTop (b / 3)] with n hn
    have hm := middle_admission C (hx n)
    rcases hl : C.layout (x n) with ⟨q, Q, δ, χ, e, d, z, η⟩
    simp only [hl] at hm hn
    simp only [additiveBActionLength, hl]
    nlinarith only [hn, hm.2.1]
  obtain ⟨r, hr, hrS, hstate⟩ := hsource.2
  let m : ℕ → ℝ := fun n => additiveBActionState C (x n) (additiveBActionLength C (x n) / 2)
  have hmidroom (n : ℕ) : m n ∈ Icc (S.stateCenter - r) (S.stateCenter + r) := by
    have ht := middle_time_mem C (hx n)
      (show additiveBActionLength C (x n) / 2 ∈ Icc (0 : ℝ) (additiveBActionLength C (x n)) from
        ⟨by linarith only [hLpos n], by linarith only [hLpos n]⟩)
    have hs := hstate (x n) (hx n) _ ht
    change |m n - S.stateCenter| ≤ r at hs
    exact ⟨by linarith only [(abs_le.mp hs).1], by linarith only [(abs_le.mp hs).2]⟩
  obtain ⟨w, hw, σ, hσ, hconv⟩ := isCompact_Icc.tendsto_subseq hmidroom
  refine ⟨σ, hσ, w, ?_, ?_⟩
  · exact (abs_le.mpr ⟨by linarith only [hw.1], by linarith only [hw.2]⟩).trans_lt hrS
  obtain ⟨A, hA, D, hD, hmiddle⟩ := middle_concentration C hsource R
  intro ε hε
  obtain ⟨T₁, hT₁, hsmallA⟩ := middle_small A (min ε (S.profileRadius / 2))
    (lt_min hε (half_pos S.profileRadius_positive))
  obtain ⟨T₂, hT₂, hsmallD⟩ := middle_small D (ε / 2) (half_pos hε)
  let T := max T₁ T₂
  have hT : 0 < T := hT₁.trans_le (le_max_left _ _)
  have hAt : A * Real.exp (-T) < min ε (S.profileRadius / 2) :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _))) hA.le).trans_lt hsmallA
  have hDt : D * Real.exp (-T) < ε / 2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))) hD.le).trans_lt hsmallD
  have hnear : ∀ᶠ n in atTop, |m (σ n) - w| < ε / 2 := by
    simpa only [Function.comp_apply, Real.dist_eq] using
      Metric.tendsto_nhds.mp hconv (ε / 2) (half_pos hε)
  refine ⟨T, hT, ?_⟩
  filter_upwards [hσ.tendsto_atTop.eventually hR,
    (hL.comp hσ.tendsto_atTop).eventually_gt_atTop (2 * T), hnear] with n hnR hnL hnw
  refine ⟨hnL, ?_⟩
  intro u hu
  have hb := hmiddle (x (σ n)) (hx (σ n)) hnR T hT hnL
    (hAt.trans_le (min_le_right _ _)) u hu
  rcases hl : C.layout (x (σ n)) with ⟨q, Q, δ, χ, e, d, z, η⟩
  simp only [hl] at hb ⊢
  refine ⟨?_, hb.2.1.trans_lt (hAt.trans_le (min_le_left _ _)),
    hb.2.2.trans_lt (hAt.trans_le (min_le_left _ _))⟩
  have he : |additiveBActionState C (x (σ n)) u - w| ≤
      |additiveBActionState C (x (σ n)) u - m (σ n)| + |m (σ n) - w| :=
    abs_sub_le _ _ _
  have ho : |additiveBActionState C (x (σ n)) u - m (σ n)| < ε / 2 := hb.1.trans_lt hDt
  linarith only [he, ho, hnw]

end Hilbert16.RawPackets
