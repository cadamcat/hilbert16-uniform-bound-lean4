import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.PassageRealDomain
import Hilbert16.AdditiveB.Pending.PassageRealIdentity
import Hilbert16.AdditiveB.Pending.PassageTrajectory
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Existence of the complex residual passage -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveAClockRoom)

private lemma passage_threshold_for_log (s : ℝ) (hs : 0 ≤ s) :
    ∃ B : ℝ, 3 ≤ B ∧ ∀ t : ℝ, 4 * B < t → s * Real.log t < 3 * t / 4 := by
  let B : ℝ := max 3 ((8 * s / 3) ^ 2)
  refine ⟨B, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro t ht
  have hB : (8 * s / 3) ^ 2 ≤ B := le_max_right _ _
  have hsq : (8 * s / 3) ^ 2 < t := by
    have hnonneg : 0 ≤ (8 * s / 3) ^ 2 := sq_nonneg _
    nlinarith
  have htpos : 0 < t := by
    have hBpos : 0 ≤ B := le_trans (by norm_num) (le_max_left _ _)
    linarith
  have hsqrt : 8 * s / 3 < Real.sqrt t := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg (8 * s / 3)) hsq
    have harg : 0 ≤ 8 * s / 3 := by positivity
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg harg] using h
  have hsqrtpos : 0 < Real.sqrt t := Real.sqrt_pos.2 htpos
  have hsquares : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htpos.le
  have hmul := mul_lt_mul_of_pos_right hsqrt hsqrtpos
  have hlog : Real.log t ≤ 2 * Real.sqrt t := by
    have hlog' := Real.log_le_sub_one_of_pos hsqrtpos
    rw [Real.log_sqrt htpos.le] at hlog'
    nlinarith
  have hlarge : 2 * s * Real.sqrt t < 3 * t / 4 := by
    nlinarith
  calc
    s * Real.log t ≤ s * (2 * Real.sqrt t) := mul_le_mul_of_nonneg_left hlog hs
    _ < 3 * t / 4 := by nlinarith [hlarge]

private lemma passage_real_clock_room {S : AdditiveBSpec} {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) {θ s ε : ℝ} (hθ : 1 ≤ θ)
    (hθC : θ ≤ C.threshold)
    (hlog : ∀ t : ℝ, 4 * θ < t → s * Real.log t < 3 * t / 4)
    (hε : 0 < ε) (x : Space a) (hx : x ∈ K.domain) :
    ((additiveBRealPoint C x).1, (additiveBRealPoint C x).2.1) ∈
      additiveAClockRoom θ s ε true := by
  let q : ℝ := (C.layout x).1
  let Q : ℝ := (C.layout x).2.1
  have hadm := (C.admitted x).mp hx
  dsimp [q, Q] at hadm
  rcases hadm with ⟨hq, hqQ, hδ, hχ, he, hd, hz, hη⟩
  change C.threshold < q at hq
  change 4 * q < Q at hqQ
  have hqpos : 0 < q := by linarith [C.threshold_large]
  have hQpos : 0 < Q := by linarith
  have hθq : θ < q := lt_of_le_of_lt hθC hq
  have hθQ : 4 * θ < Q := by linarith
  have hqnorm : ‖(q : ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqpos]
  have hQnorm : ‖(Q : ℂ)‖ = Q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQpos]
  have hreal : ((Q : ℂ) - (q : ℂ)).re = Q - q := by simp
  change θ < ((q : ℂ)).re ∧ 4 * ‖(q : ℂ)‖ < ‖(Q : ℂ)‖ ∧
    s * Real.log ‖(Q : ℂ)‖ < ((Q : ℂ) - (q : ℂ)).re ∧
    -(ε * ((q : ℂ)).re) < ((q : ℂ)).im ∧ -(ε * ((Q : ℂ)).re) < ((Q : ℂ)).im
  rw [Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im,
    hqnorm, hQnorm, hreal]
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · have hlogQ := hlog Q hθQ
    have hsep : 3 * Q / 4 < Q - q := by linarith
    linarith
  · have := mul_pos hε hqpos
    linarith
  · have := mul_pos hε hQpos
    linarith

/-- The actual residual passage continues holomorphically: for inputs below any fraction of the
common rooms up to a fixed one (depending only on the room data), with the amplitude also below
that fraction of the lateral aperture, and thresholds beyond one fixed by the model, there is a
complex passage. Source: `06-additive.tex:62–107,129–163`. -/
theorem exists_additiveB_complexPassage : ∃ c : AdditiveBRoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
      {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) (c' : ℝ),
      0 < c' → c' ≤ c (additiveBRoomData S) →
      ∃ θ : ℝ, max 1 T.geometry.threshold < θ ∧ Nonempty (AdditiveBComplexPassage P c' θ) := by
  classical
  obtain ⟨c₀, hc₀, htrajectory⟩ := exists_passage_trajectory
  obtain ⟨c₁, hc₁, hidentity⟩ := passage_real_identity
  let c : AdditiveBRoomData → ℝ := fun D => min (c₀ D) (c₁ D) / 64
  refine ⟨c, ?_, ?_⟩
  · intro D
    dsimp [c]
    exact div_pos (lt_min (hc₀ D).1 (hc₁ D).1) (by norm_num)
  · intro S T A P c' hc' hc'c
    let D : AdditiveBRoomData := additiveBRoomData S
    let ρa : ℝ := min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt
    let M : ℝ := passageMargin D
    let s : ℝ := 2 * M + 1
    let ε : ℝ := T.geometry.tilt / 64
    let r : ℝ := 2 * c' * ρa
    let σ : ℝ := 2 * c' * P.ordinaryRadius
    let ρ : ℝ := 2 * c' * P.ordinaryRadius
    let θbase : ℝ := max 3 (max 1 T.geometry.threshold + 1)
    have hD : D = additiveBRoomData S := rfl
    have hc₀pos : 0 < c₀ D := (hc₀ D).1
    have hc₀small : c₀ D ≤ 1 / 1024 := (hc₀ D).2
    have hc₁pos : 0 < c₁ D := (hc₁ D).1
    have hc₁small : c₁ D ≤ 1 / 1024 := (hc₁ D).2
    have hmin₀ : min (c₀ D) (c₁ D) ≤ c₀ D := min_le_left _ _
    have hmin₁ : min (c₀ D) (c₁ D) ≤ c₁ D := min_le_right _ _
    have hcD₀ : c D ≤ c₀ D := by dsimp [c]; nlinarith
    have hcD₁ : c D ≤ c₁ D := by dsimp [c]; nlinarith
    have hcD₀scaled : 64 * c D ≤ c₀ D := by dsimp [c]; nlinarith [hmin₀]
    have hcDsmall : c D ≤ 1 / 65536 := by
      dsimp [c]
      nlinarith [hmin₁, hc₁small]
    have hc'₀ : c' ≤ c₀ D := le_trans hc'c hcD₀
    have hc'₁ : c' ≤ c₁ D := le_trans hc'c hcD₁
    have hc'small : c' ≤ 1 / 65536 := le_trans hc'c hcDsmall
    have hρapos : 0 < ρa := by
      dsimp [ρa]
      exact lt_min (lt_min P.profileRadius_positive A.formal.fastRadius_positive)
        T.geometry.tilt_positive
    have hρaone : ρa ≤ 1 := by
      dsimp [ρa]
      exact le_trans (min_le_right _ _) (le_trans T.geometry.tilt_small.le (by norm_num))
    have hTprofile : T.profileRadius < S.profileRadius :=
      lt_of_lt_of_le T.profileRadius_small (min_le_left _ _)
    have hPprofile : P.profileRadius < S.profileRadius := by
      have hPA : P.profileRadius < A.formal.profileRadius := by
        nlinarith [P.profile_inside, P.profileRadius_positive]
      have hAT : A.formal.profileRadius < T.profileRadius := by
        nlinarith [A.formal.profileRoom, A.formal.profileRadius_positive]
      exact hPA.trans (hAT.trans hTprofile)
    have hρaprofile : ρa ≤ min 1 S.profileRadius := by
      apply le_min
      · exact hρaone
      · calc
          ρa ≤ min P.profileRadius A.formal.fastRadius := min_le_left _ _
          _ ≤ P.profileRadius := min_le_left _ _
          _ ≤ S.profileRadius := hPprofile.le
    have hrpos : 0 < r := by
      dsimp [r]
      exact mul_pos (mul_pos (by norm_num) hc') hρapos
    have hσpos : 0 < σ := by
      dsimp [σ]
      exact mul_pos (mul_pos (by norm_num) hc') P.ordinaryRadius_positive
    have hρpos : 0 < ρ := by
      dsimp [ρ]
      exact mul_pos (mul_pos (by norm_num) hc') P.ordinaryRadius_positive
    have hεpos : 0 < ε := by
      dsimp [ε]
      exact div_pos T.geometry.tilt_positive (by norm_num)
    have hεsmall : ε ≤ 1 / 512 := by
      dsimp [ε]
      nlinarith [T.geometry.tilt_small]
    have hc'2le : 2 * c' ≤ c₀ D := by nlinarith [hc'c, hcD₀scaled, hc₀pos]
    have hrsmall : r ≤ c₀ D * min 1 S.profileRadius := by
      dsimp [r]
      calc
        2 * c' * ρa ≤ c₀ D * ρa := mul_le_mul_of_nonneg_right hc'2le hρapos.le
        _ ≤ c₀ D * min 1 S.profileRadius :=
          mul_le_mul_of_nonneg_left hρaprofile hc₀pos.le
    have hOrdsmall : 64 * P.ordinaryRadius < min T.parameterRadius T.stateRadius := by
      nlinarith [P.ordinary_inside, A.formal.ordinaryRoom]
    have hPstate : P.ordinaryRadius < S.stateRadius / 512 := by
      have hTstate : 64 * P.ordinaryRadius < T.stateRadius :=
        lt_of_lt_of_le hOrdsmall (min_le_right _ _)
      nlinarith [hTstate, T.stateRadius_small]
    have hPparameter : P.ordinaryRadius < S.parameterRadius / 64 := by
      have hTparameter : 64 * P.ordinaryRadius < T.parameterRadius :=
        lt_of_lt_of_le hOrdsmall (min_le_left _ _)
      nlinarith [hTparameter, T.parameterRadius_small]
    have hc'half : 2 * c' ≤ 1 := by nlinarith [hc'small]
    have hσsmall : σ ≤ S.stateRadius / 8 := by
      dsimp [σ]
      calc
        2 * c' * P.ordinaryRadius = (2 * c') * P.ordinaryRadius := by ring
        _ ≤ 1 * P.ordinaryRadius :=
          mul_le_mul_of_nonneg_right hc'half P.ordinaryRadius_positive.le
        _ ≤ S.stateRadius / 8 := by nlinarith [hPstate]
    have hρsmall : ρ ≤ S.parameterRadius / 2 := by
      dsimp [ρ]
      calc
        2 * c' * P.ordinaryRadius = (2 * c') * P.ordinaryRadius := by ring
        _ ≤ 1 * P.ordinaryRadius :=
          mul_le_mul_of_nonneg_right hc'half P.ordinaryRadius_positive.le
        _ ≤ S.parameterRadius / 2 := by nlinarith [hPparameter]
    have hθlog₀ : 0 < s := by
      dsimp [s, M, passageMargin]
      positivity
    obtain ⟨θlog, hθlog, hlog⟩ := passage_threshold_for_log s hθlog₀.le
    let θ₀ : ℝ := max θbase θlog
    let θ : ℝ := θ₀ + 1
    have hθ₀three : 3 ≤ θ₀ := le_trans hθlog (le_max_right _ _)
    have hθ₀large : max 1 T.geometry.threshold < θ₀ := by
      have hbase : max 1 T.geometry.threshold + 1 ≤ θbase := le_max_right _ _
      have hle : θbase ≤ θ₀ := le_max_left _ _
      linarith
    have hθ₀one : 1 ≤ θ₀ := by linarith
    have hθ₀lt : θ₀ < θ := by dsimp [θ]; linarith
    have hθthree : 3 ≤ θ := by dsimp [θ]; linarith
    have hθone : 1 ≤ θ := by linarith
    have hθlarge : max 1 T.geometry.threshold < θ := hθ₀large.trans hθ₀lt
    have hlog₀ : ∀ t : ℝ, 4 * θ₀ < t → s * Real.log t < 3 * t / 4 := by
      intro t ht
      apply hlog t
      have hle : θlog ≤ θ₀ := le_max_right _ _
      linarith
    have hlogθ : ∀ t : ℝ, 4 * θ < t → s * Real.log t < 3 * t / 4 := by
      intro t ht
      apply hlog₀ t
      linarith [hθ₀lt]
    have hslope : 2 * passageMargin D + 1 ≤ s := by
      dsimp [s, M]
      rfl
    have hAmp1024 : ∀ {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S),
        C.amplitude ≤ c' * ρa → C.amplitude ≤ 1 / 1024 := by
      intro a K C hC
      calc
        C.amplitude ≤ c' * ρa := hC
        _ ≤ c' * 1 := mul_le_mul_of_nonneg_left hρaone hc'.le
        _ = c' := by ring
        _ ≤ 1 / 1024 := by nlinarith [hc'small]
    have hAmpc₁ : ∀ {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S),
        C.amplitude ≤ c' * ρa → C.amplitude ≤ c₁ D * min 1 S.profileRadius := by
      intro a K C hC
      calc
        C.amplitude ≤ c' * ρa := hC
        _ ≤ c₁ D * ρa := mul_le_mul_of_nonneg_right hc'₁ hρapos.le
        _ ≤ c₁ D * min 1 S.profileRadius :=
          mul_le_mul_of_nonneg_left hρaprofile hc₁pos.le
    have hInputState : ∀ {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S),
        C.inputRadius ≤ c' * P.ordinaryRadius → C.inputRadius ≤ S.stateRadius / 8 := by
      intro a K C hC
      have hsmall : c' * P.ordinaryRadius ≤ 2 * c' * P.ordinaryRadius := by
        calc
          c' * P.ordinaryRadius ≤ (2 * c') * P.ordinaryRadius :=
            mul_le_mul_of_nonneg_right (by linarith [hc']) P.ordinaryRadius_positive.le
          _ = 2 * c' * P.ordinaryRadius := by ring
      exact le_trans hC (le_trans hsmall hσsmall)
    have hInputParameter : ∀ {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S),
        C.parameterSlack ≤ c' * P.ordinaryRadius →
          C.parameterSlack ≤ S.parameterRadius / 2 := by
      intro a K C hC
      have hsmall : c' * P.ordinaryRadius ≤ 2 * c' * P.ordinaryRadius := by
        calc
          c' * P.ordinaryRadius ≤ (2 * c') * P.ordinaryRadius :=
            mul_le_mul_of_nonneg_right (by linarith [hc']) P.ordinaryRadius_positive.le
          _ = 2 * c' * P.ordinaryRadius := by ring
      exact le_trans hC (le_trans hsmall hρsmall)
    obtain ⟨output, trajectory, hanalytic, htrajectory⟩ :=
      htrajectory S (θ := θ₀) (s := s) (ε := ε) (r := r) (σ := σ) (ρ := ρ)
        hθ₀three hslope hεpos hεsmall hrpos hrsmall hσpos hσsmall hρpos hρsmall
    have hrealDomain {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
        (hθC : θ ≤ C.threshold) (hamp : C.amplitude ≤ c' * ρa)
        (hinput : C.inputRadius ≤ c' * P.ordinaryRadius)
        (hparameter : C.parameterSlack ≤ c' * P.ordinaryRadius)
        (x : Space a) (hx : x ∈ K.domain) :=
      passage_real_domain (C := C) (θ := θ₀) (s := s) (ε := ε) (r := r)
        (σ := σ) (ρ := ρ) hθ₀one
        (le_trans hθ₀lt.le hθC) hlog₀ hεpos
        (le_trans hamp (by
          dsimp [r]
          calc
            c' * ρa ≤ (2 * c') * ρa :=
              mul_le_mul_of_nonneg_right (by linarith [hc']) hρapos.le
            _ = 2 * c' * ρa := by ring))
        (le_trans hinput (by
          dsimp [σ]
          calc
            c' * P.ordinaryRadius ≤ (2 * c') * P.ordinaryRadius :=
              mul_le_mul_of_nonneg_right (by linarith [hc']) P.ordinaryRadius_positive.le
            _ = 2 * c' * P.ordinaryRadius := by ring))
        (le_trans hparameter (by
          dsimp [ρ]
          calc
            c' * P.ordinaryRadius ≤ (2 * c') * P.ordinaryRadius :=
              mul_le_mul_of_nonneg_right (by linarith [hc']) P.ordinaryRadius_positive.le
            _ = 2 * c' * P.ordinaryRadius := by ring)) x hx
    refine ⟨θ, hθlarge, ⟨{
      threshold := θ₀
      threshold_large := hθ₀large
      threshold_lt := hθ₀lt
      margin := M
      margin_positive := by dsimp [M, passageMargin]; positivity
      slope := s
      slope_large := hslope
      angle := ε
      angle_positive := hεpos
      angle_small := by rfl
      output := output
      analytic := hanalytic
      trajectory := trajectory
      trajectory_start := by
        intro p hp
        exact (htrajectory p hp).1
      trajectory_end := by
        intro p hp
        exact (htrajectory p hp).2.1
      trajectory_room := by
        intro p hp τ hτ
        exact ((htrajectory p hp).2.2 τ hτ).1
      trajectory_equation := by
        intro p hp τ hτ
        exact ((htrajectory p hp).2.2 τ hτ).2
      real_domain := by
        intro a K C hθC hamp hinput hparameter x hx
        exact (hrealDomain C hθC hamp hinput hparameter x hx).1
      real_endpoint := by
        intro a K C hθC hamp hinput hparameter x hx
        exact (hrealDomain C hθC hamp hinput hparameter x hx).2
          (hAmp1024 C hamp)
      real_identity := by
        intro a K C hθC hamp hinput hparameter x hx
        have hrd := hrealDomain C hθC hamp hinput hparameter x hx
        have hpointDomain : additiveBRealPoint C x ∈ additiveBPassageDomain S
            θ₀ s ε (2 * c' * ρa) (2 * c' * P.ordinaryRadius) (2 * c' * P.ordinaryRadius) :=
          Or.inl hrd.1.1
        have hclock := passage_real_clock_room C hθone hθC hlogθ hεpos x hx
        have hendpoint := hrd.2 (hAmp1024 C hamp)
        have hidentityPath := hidentity S C hθthree hθC hslope hεpos hεsmall
          (hAmpc₁ C hamp) (hInputState C hinput) (hInputParameter C hparameter)
          x hx hclock hendpoint (fun τ => trajectory (additiveBRealPoint C x) τ)
          (by
            have hstart := (htrajectory (additiveBRealPoint C x) hpointDomain).1
            simpa [additiveBRealPoint] using hstart)
          (by
            intro τ hτ
            exact ⟨((htrajectory (additiveBRealPoint C x) hpointDomain).2.2 τ hτ).1,
              ((htrajectory (additiveBRealPoint C x) hpointDomain).2.2 τ hτ).2⟩)
        calc
          (K.transfer x : ℂ) = trajectory (additiveBRealPoint C x) 1 := hidentityPath
          _ = output (additiveBRealPoint C x).1 (additiveBRealPoint C x).2.1
              (additiveBRealPoint C x).2.2 :=
            (htrajectory (additiveBRealPoint C x) hpointDomain).2.1
    }⟩⟩

end Hilbert16.AdditiveB
