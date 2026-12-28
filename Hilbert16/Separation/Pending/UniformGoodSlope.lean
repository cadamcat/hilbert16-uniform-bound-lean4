import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# One slope bound of the good contours of a family

With one horizontal phase bound for the whole family, the good contours of all members have
slopes at most `exp (c · referenceLog)` with one constant, at every point ready for one gated
threshold of the family.
Source: 02-flags.tex:581–597; 03-separation.tex:278–290.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private lemma band_log_diff {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain) (l : Fin m) :
    DifferentiableAt ℝ ((geometry.determination sign j).logarithm l) z := by
  have hdom := geometry.domain_inside sign j hz
  have hd := ((geometry.determination sign j).logarithm_smooth l).differentiableOn (by simp) z hdom
  exact hd.differentiableAt ((geometry.determination sign j).domain_open.mem_nhds hdom)

private lemma im_fderiv_apply {L : ℂ → ℂ} {q v : ℂ} (hL : DifferentiableAt ℝ L q) :
    fderiv ℝ (fun w => (L w).im) q v = (fderiv ℝ L q v).im := by
  have h1 : HasFDerivAt (fun w => (L w).im) (Complex.imCLM.comp (fderiv ℝ L q)) q :=
    Complex.imCLM.hasFDerivAt.comp q hL.hasFDerivAt
  rw [h1.fderiv]
  rfl

private lemma readyFilter_of_atTop' {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} [Nonempty ι]
    (A : ControlledPacketTests F b R ι) {Q : ℝ → Prop} (hQ : ∀ᶠ u in atTop, Q u) :
    ∀ᶠ x in readyFilter A, (A.test x.1).path.start < x.2 → Q x.2 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hm : 0 < m := by
    have h := (A.test i₀).path.smallest_last
    omega
  let last : Fin m := ⟨m - 1, by omega⟩
  have hlast : ∀ P : FreePath F, P.smallestNode = last := by
    intro P
    apply Fin.ext
    show P.smallestNode.val = m - 1
    have h := P.smallest_last
    omega
  obtain ⟨e, he_mem, he_eq⟩ := A.logarithm_comparisons last
  obtain ⟨T, hT⟩ := eventually_atTop.1 hQ
  have hgate : familyGate A (⟨[(.logarithm last, Real.exp T)]⟩ : RateThreshold m) := by
    intro e' he'
    rw [List.mem_singleton] at he'
    exact ⟨e, he_mem, by rw [he', he_eq]⟩
  refine readyFilter_mem_of _ (⟨[(.logarithm last, Real.exp T)]⟩ : RateThreshold m) hgate (clockFree_singleton trivial) ?_
  intro i u _ _ hx
  simp only [Set.mem_setOf_eq]
  intro hstart
  simp only [RateThreshold.Ready, List.mem_singleton, forall_eq] at hx
  have hc : Real.exp T ≤ (A.test i).path.referenceLog last u := hx
  have hlog : (A.test i).path.referenceLog last u = Real.exp u := by
    rw [← hlast (A.test i).path]
    exact (A.test i).path.smallest_log u hstart
  rw [hlog] at hc
  exact hT u (Real.exp_le_exp.mp hc)

private lemma abs_sin_ge_half {x : ℝ} (h0 : 0 ≤ Real.cos x) (h1 : Real.cos x ≤ 1 / 2) :
    1 / 2 ≤ |Real.sin x| := by
  have hcos2 : Real.cos x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    nlinarith
  have hsin2 : (1 / 2 : ℝ) ^ 2 ≤ Real.sin x ^ 2 := by
    have htrig := Real.sin_sq_add_cos_sq x
    linarith
  have hsq := (sq_le_sq).mp hsin2
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hsq
  exact hsq

private lemma goodSlope_abs_lateralSign (sign : Bool) : |lateralSign sign| = 1 := by
  cases sign <;> simp [lateralSign]

private lemma rate_inv_deriv_le {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j : Fin m} {u : ℝ}
    (hu : (geometry.room sign j).start < u) :
    |deriv (fun t => (P.rate j t)⁻¹) u| ≤ geometry.error.value u := by
  have hrate_diff : Differentiable ℝ (deriv (P.referenceLog j)) := by
    have hderiv := (P.referenceLog_smooth j).differentiable_iteratedDeriv 1 (by simp)
    simpa [iteratedDeriv_one] using hderiv
  have hpos : 0 < P.rate j u := geometry.rates_positive sign j u hu
  simp only [FreePath.rate]
  rw [deriv_fun_inv'' (hrate_diff u) hpos.ne', abs_div, abs_neg]
  have hden : 0 < (deriv (P.referenceLog j) u) ^ 2 := by
    simpa [FreePath.rate] using sq_pos_of_pos hpos
  rw [abs_of_pos hden, div_le_iff₀ hden]
  have hsec := geometry.second_rate_small sign j j u hu
  have hratedef : P.rate j = deriv (P.referenceLog j) := by
    funext t; simp [FreePath.rate]
  rw [hratedef] at hsec
  exact hsec

/-- One slope bound for the good contours of all members, along `readyFilter`.
Source: 02-flags.tex:581–597; 03-separation.tex:278–290. -/
theorem uniform_good_slope {D : PacketData C} {R : PacketRequest m n k b}
    (S : ControlledHistoryFamily D R) (phase : UniformHorizontalPhase S.family) :
    ∃ c : ℝ, ∀ᶠ x in readyFilter S.family, ∀ sign (j : Fin m),
      ((S.family.test x.1).geometry.room sign j).start < x.2 →
      |deriv ((S.family.test x.1).geometry.room sign j).good x.2| ≤
        Real.exp (c * (S.family.test x.1).path.referenceLog j x.2) := by
  obtain ⟨c₀, U₀, hphase⟩ := phase
  let c₁ : ℝ := max 0 c₀
  let K : ℝ := S.family.commonBound
  let c : ℝ := c₁ + Finset.sum Finset.univ (fun j : Fin m => |Real.log (2 * K * (S.geometry.epsilon j + 1))|)
  refine ⟨c, ?_⟩
  let exprs : List (RateExpression m × ℝ) :=
    Finset.univ.toList.map (fun j : Fin m => (.speed j, 2 * S.geometry.epsilon j))
  let H : RateThreshold m := ⟨exprs⟩
  have hgate : familyGate S.family H := by
    intro e he
    simp only [H, exprs, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at he
    rcases he with ⟨j, rfl⟩
    obtain ⟨t, ht_mem, ht_eq⟩ := S.family.speed_comparisons j
    exact ⟨t, ht_mem, ht_eq.symm⟩
  have hfree : H.ClockFree := by
    intro e he
    simp only [H, exprs, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at he
    rcases he with ⟨j, rfl⟩
    simp [RateExpression.ClockFree]
  have hready : ∀ᶠ x in readyFilter S.family, H.Ready (S.family.test x.1).path x.2 :=
    readyFilter_ready_of_clockFree _ H hgate hfree
  have h_error_atTop : ∀ᶠ u in atTop, S.family.geometry_error.value u ≤ 1/2 := by
    have ht := S.family.geometry_error.tends_zero
    have hnhds : {v : ℝ | v < 1/2} ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by norm_num)
    filter_upwards [ht.eventually hnhds] with u hu
    exact hu.le
  have h_U₀_atTop : ∀ᶠ u in atTop, U₀ < u := eventually_gt_atTop U₀
  have h_atTop : ∀ᶠ u in atTop, U₀ < u ∧ S.family.geometry_error.value u ≤ 1/2 :=
    h_U₀_atTop.and h_error_atTop
  have h_ready_atTop := readyFilter_of_atTop' S.family h_atTop
  have h_all := h_ready_atTop.and hready
  filter_upwards [h_all] with x hx sign j hu
  obtain ⟨hx_atTop, hx_ready⟩ := hx
  let q := x.1
  let u := x.2
  let T := S.family.test q
  let G := T.geometry
  let P := T.path
  let room := G.room sign j
  have hpstart : P.start < u := by
    have h1 : P.start ≤ G.commonStart := G.path_start
    have h2 : G.commonStart = room.start := (G.common_start sign j).symm
    linarith [h1, h2, hu]
  have hQ := hx_atTop hpstart
  have hU₀ : U₀ < u := hQ.1
  have herr_fam : S.family.geometry_error.value u ≤ 1/2 := hQ.2
  have herr : G.error.value u ≤ 1/2 :=
    (S.family.geometry_error_bound q u (T.cut_lt_of_commonStart_lt
      (by rw [← G.common_start sign j]; exact hu)).le).trans herr_fam
  have hspeed : 2 * G.epsilon j ≤ P.rate j u := by
    have hj_mem : (.speed j, 2 * S.geometry.epsilon j) ∈ H.comparisons := by
      simp only [H, exprs, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨j, rfl⟩
    have h1 := hx_ready (.speed j, 2 * S.geometry.epsilon j) hj_mem
    have h2 : G.epsilon j = S.geometry.epsilon j := S.geometry.epsilon_fixed q j
    rwa [h2]
  let z0 : ℂ := atHeight sign u (room.good u)
  have hz0 : z0 ∈ room.domain := good_height_mem_band room hu
  have hz0_re : z0.re = u := atHeight_re sign u (room.good u)
  have hA_phase := hphase q sign j z0 hz0 (by rwa [hz0_re])
  rw [hz0_re] at hA_phase
  let L := (G.determination sign j).logarithm j
  let g : ℂ → ℝ := fun w => (L w).im
  let A : ℝ := fderiv ℝ g z0 1
  let B : ℝ := fderiv ℝ g z0 Complex.I
  let s : ℝ := lateralSign sign
  have hlog0 : DifferentiableAt ℝ L z0 := band_log_diff G hz0 j
  have hdiff : DifferentiableAt ℝ room.good u :=
    ((room.smooth_good.differentiableOn (by simp)) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)
  set γ' : ℝ := deriv room.good u
  have hγ : HasDerivAt room.good γ' u := hdiff.hasDerivAt
  have hcast : HasDerivAt (fun t => (room.good t : ℂ)) (γ' : ℂ) u := by
    have houter : HasDerivAt (fun z : ℝ => (z : ℂ)) (1 : ℂ) (room.good u) := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := room.good u))
    simpa [Algebra.smul_def, mul_one] using! (houter.scomp u hγ)
  have hheight : HasDerivAt (fun t => Complex.I * ((s : ℂ) * (room.good t : ℂ)))
      (Complex.I * ((s : ℂ) * (γ' : ℂ))) u :=
    (hcast.const_mul (s : ℂ)).const_mul Complex.I
  have hre : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := u))
  have hatt : HasDerivAt (fun t => atHeight sign t (room.good t))
      (1 + Complex.I * ((s : ℂ) * (γ' : ℂ))) u := by
    have hfun : (fun t => atHeight sign t (room.good t)) =
        (fun t : ℝ => (t : ℂ)) + fun t : ℝ => Complex.I * ((s : ℂ) * (room.good t : ℂ)) := by
      funext t; simp [atHeight, s]
    rw [hfun]
    simpa using! (hre.add hheight)
  have houter_im : HasFDerivAt g (Complex.imCLM.comp (fderiv ℝ L z0)) z0 :=
    Complex.imCLM.hasFDerivAt.comp z0 hlog0.hasFDerivAt
  have hcomp := houter_im.comp_hasDerivAt u hatt
  have hdir : 1 + Complex.I * ((s : ℂ) * (γ' : ℂ)) =
      (1 : ℂ) + (s * γ') • Complex.I := by
    simp [Algebra.smul_def]; ring
  have hsplit_im : ((Complex.imCLM.comp (fderiv ℝ L z0)) (1 + Complex.I * ((s : ℂ) * (γ' : ℂ)))) =
      A + s * γ' * B := by
    rw [hdir]
    have happ : fderiv ℝ L z0 ((1 : ℂ) + (s * γ') • Complex.I) =
        fderiv ℝ L z0 (1 : ℂ) + (s * γ') • fderiv ℝ L z0 Complex.I := by
      rw [map_add, (fderiv ℝ L z0).map_smul (s * γ') Complex.I]
    simp only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, happ, Complex.add_im]
    have hsmul_im : ((s * γ') • fderiv ℝ L z0 Complex.I).im = (s * γ') * (fderiv ℝ L z0 Complex.I).im := by
      simp [Algebra.smul_def]
    rw [hsmul_im]
    have hA : (fderiv ℝ L z0 1).im = A := (im_fderiv_apply hlog0).symm
    have hB : (fderiv ℝ L z0 Complex.I).im = B := (im_fderiv_apply hlog0).symm
    rw [hA, hB]
  rw [hsplit_im] at hcomp
  let φ : ℝ → ℝ := g ∘ fun t => atHeight sign t (room.good t)
  have hcos : HasDerivAt (fun t => Real.cos (φ t)) (- Real.sin (φ u) * (A + s * γ' * B)) u :=
    (Real.hasDerivAt_cos (φ u)).comp u hcomp
  have hratedef : P.rate j = deriv (P.referenceLog j) := by funext t; simp [FreePath.rate]
  have hpos : 0 < P.rate j u := G.rates_positive sign j u hu
  have hrate_diff : Differentiable ℝ (deriv (P.referenceLog j)) := by
    have hderiv := (P.referenceLog_smooth j).differentiable_iteratedDeriv 1 (by simp)
    simpa [iteratedDeriv_one] using hderiv
  have hpos' : deriv (P.referenceLog j) u ≠ 0 := by
    have : P.rate j u ≠ 0 := hpos.ne'
    rwa [hratedef] at this
  have hinv := ((hrate_diff.differentiableAt (x := u)).inv hpos').hasDerivAt
  have hRHS : HasDerivAt (fun t => G.epsilon j * (P.rate j t)⁻¹)
      (G.epsilon j * deriv (fun t => (P.rate j t)⁻¹) u) u := by
    have hfun : (fun t => G.epsilon j * (P.rate j t)⁻¹) = (fun t => G.epsilon j * (deriv (P.referenceLog j) t)⁻¹) := by
      funext t; simp [hratedef]
    have h_deriv_eq : deriv (fun t => (deriv (P.referenceLog j) t)⁻¹) u = deriv (fun t => (P.rate j t)⁻¹) u := by
      have : (fun t => (deriv (P.referenceLog j) t)⁻¹) = (fun t => (P.rate j t)⁻¹) := by
        funext t; simp [hratedef]
      rw [this]
    rw [hfun, ← h_deriv_eq]
    exact hinv.const_mul (G.epsilon j)
  have hevent : (fun t => Real.cos (φ t)) =ᶠ[𝓝 u] (fun t => G.epsilon j * (P.rate j t)⁻¹) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    dsimp [φ, g, L]
    have heq := G.good_equation sign j t ht
    rw [div_eq_mul_inv] at heq
    exact heq
  have hderiv_eq : deriv (fun t => Real.cos (φ t)) u = deriv (fun t => G.epsilon j * (P.rate j t)⁻¹) u :=
    Filter.EventuallyEq.deriv_eq hevent
  rw [hcos.deriv, hRHS.deriv] at hderiv_eq
  have hinv_le := rate_inv_deriv_le G hu
  have hεpos : 0 < G.epsilon j := G.epsilon_positive j
  have hsin_mul : |Real.sin (φ u)| * |A + s * γ' * B| ≤ G.epsilon j * G.error.value u := by
    have h1 : |- Real.sin (φ u) * (A + s * γ' * B)| = |G.epsilon j * deriv (fun t => (P.rate j t)⁻¹) u| := by
      rw [hderiv_eq]
    rw [neg_mul, abs_neg, abs_mul] at h1
    rw [abs_mul, abs_of_pos hεpos] at h1
    rw [h1]
    exact mul_le_mul_of_nonneg_left hinv_le hεpos.le
  have hcos_u : Real.cos (φ u) = G.epsilon j / P.rate j u := by
    have heq := G.good_equation sign j u hu
    exact heq
  have hcos_nonneg : 0 ≤ Real.cos (φ u) := by
    rw [hcos_u]
    exact div_nonneg hεpos.le hpos.le
  have hcos_half : Real.cos (φ u) ≤ 1 / 2 := by
    rw [hcos_u, div_le_iff₀ hpos]
    linarith [hspeed]
  have hsin_ge := abs_sin_ge_half hcos_nonneg hcos_half
  have hAB_le : |A + s * γ' * B| ≤ G.epsilon j := by
    have h1 : (1 / 2 : ℝ) * |A + s * γ' * B| ≤ |Real.sin (φ u)| * |A + s * γ' * B| :=
      mul_le_mul_of_nonneg_right hsin_ge (abs_nonneg _)
    have h2 : (1 / 2 : ℝ) * |A + s * γ' * B| ≤ G.epsilon j * G.error.value u := h1.trans hsin_mul
    have h3 : G.epsilon j * G.error.value u ≤ G.epsilon j * (1 / 2) :=
      mul_le_mul_of_nonneg_left herr hεpos.le
    linarith
  have heq_diff : s * γ' * B = (A + s * γ' * B) - A := by ring
  have hB_bound : |s * γ' * B| ≤ G.epsilon j + |A| := by
    rw [heq_diff]
    have hsub := abs_sub (A + s * γ' * B) A
    linarith [hAB_le]
  have hs_abs : |s * γ' * B| = |γ'| * |B| := by
    rw [abs_mul, abs_mul, goodSlope_abs_lateralSign, one_mul]
  rw [hs_abs] at hB_bound
  have hspeed_ang := G.angular_speed sign j j z0 le_rfl hz0
  have hz0_re' : z0.re = u := atHeight_re sign u (room.good u)
  rw [hz0_re'] at hspeed_ang
  have hB_ge : P.rate j u / 2 ≤ |B| := by
    have hle := (abs_le.mp hspeed_ang).1
    have herr_rate : G.error.value u * P.rate j u ≤ (1 / 2) * P.rate j u :=
      mul_le_mul_of_nonneg_right herr hpos.le
    have : P.rate j u / 2 ≤ B := by linarith
    exact this.trans (le_abs_self B)
  have hγ_le : |γ'| * (P.rate j u / 2) ≤ G.epsilon j + |A| :=
    (mul_le_mul_of_nonneg_left hB_ge (abs_nonneg γ')).trans hB_bound
  have hγ_div : |γ'| ≤ 2 * (G.epsilon j + |A|) / P.rate j u := by
    have hpos_half : 0 < P.rate j u / 2 := by linarith [hpos]
    have h1 := (le_div_iff₀ hpos_half).mpr hγ_le
    have heq : (G.epsilon j + |A|) / (P.rate j u / 2) = 2 * (G.epsilon j + |A|) / P.rate j u := by
      rw [div_div_eq_mul_div, mul_comm]
    rwa [heq] at h1
  have hrate_bound : 1 / P.rate j u ≤ G.constant := by
    have hlog_gt1 : 1 < P.referenceLog j u := G.reference_positive sign j j u hu
    have hrb := (G.real_rate_bounds sign j j u hu).1
    have hCpos := G.constant_positive
    have : 1 / G.constant < P.rate j u := by
      have : 1 / G.constant < P.referenceLog j u / G.constant :=
        div_lt_div_of_pos_right (by linarith) hCpos
      exact this.trans_le hrb
    rw [div_le_iff₀ hpos]
    rw [← div_le_iff₀' hCpos]
    exact this.le
  have hconst_le : G.constant ≤ K := S.family.geometry_bound q
  have hinv_rate_K : 1 / P.rate j u ≤ K := hrate_bound.trans hconst_le
  have hγ_K : |γ'| ≤ 2 * K * (G.epsilon j + |A|) := by
    have heq : 2 * (G.epsilon j + |A|) / P.rate j u = 2 * (G.epsilon j + |A|) * (1 / P.rate j u) := by ring
    rw [heq] at hγ_div
    have hnonneg : 0 ≤ 2 * (G.epsilon j + |A|) := by
      have : 0 ≤ G.epsilon j + |A| := add_nonneg hεpos.le (abs_nonneg A)
      linarith
    have := mul_le_mul_of_nonneg_left hinv_rate_K hnonneg
    linarith
  have hA_exp : |A| ≤ Real.exp (c₁ * P.referenceLog j u) := by
    have hlog_gt1 : 1 < P.referenceLog j u := G.reference_positive sign j j u hu
    have hlog_pos : 0 < P.referenceLog j u := by linarith
    have hc0_le : c₀ * P.referenceLog j u ≤ c₁ * P.referenceLog j u :=
      mul_le_mul_of_nonneg_right (le_max_right 0 c₀) hlog_pos.le
    exact hA_phase.trans (Real.exp_le_exp.mpr hc0_le)
  have hE_ge1 : 1 ≤ Real.exp (c₁ * P.referenceLog j u) := by
    have hc1_nonneg : 0 ≤ c₁ := le_max_left 0 c₀
    have : 0 ≤ c₁ * P.referenceLog j u := mul_nonneg hc1_nonneg (by linarith [G.reference_positive sign j j u hu])
    simpa using Real.exp_le_exp.mpr this
  have hε_fixed : G.epsilon j = S.geometry.epsilon j := S.geometry.epsilon_fixed q j
  rw [hε_fixed] at hγ_K
  have hsum_le : S.geometry.epsilon j + |A| ≤ (S.geometry.epsilon j + 1) * Real.exp (c₁ * P.referenceLog j u) := by
    have h1 : S.geometry.epsilon j ≤ S.geometry.epsilon j * Real.exp (c₁ * P.referenceLog j u) := by
      have := mul_le_mul_of_nonneg_left hE_ge1 (S.geometry.epsilon_positive j).le
      simpa using this
    linarith
  have h2K_pos : 0 ≤ 2 * K := by linarith [S.family.commonBound_positive]
  have hγ_exp1 : |γ'| ≤ 2 * K * (S.geometry.epsilon j + 1) * Real.exp (c₁ * P.referenceLog j u) := by
    have := mul_le_mul_of_nonneg_left hsum_le h2K_pos
    linarith
  let M := 2 * K * (S.geometry.epsilon j + 1)
  have hM_pos : 0 < M := by
    have h1 : 0 < 2 * K := by linarith [S.family.commonBound_positive]
    have h2 : 0 < S.geometry.epsilon j + 1 := by linarith [S.geometry.epsilon_positive j]
    exact mul_pos h1 h2
  have hM_exp : M * Real.exp (c₁ * P.referenceLog j u) = Real.exp (c₁ * P.referenceLog j u + Real.log M) := by
    calc M * Real.exp (c₁ * P.referenceLog j u) = Real.exp (Real.log M) * Real.exp (c₁ * P.referenceLog j u) := by
          rw [Real.exp_log hM_pos]
      _ = Real.exp (c₁ * P.referenceLog j u + Real.log M) := by
          rw [mul_comm, ← Real.exp_add]
  have hc_diff : |Real.log M| ≤ c - c₁ := by
    have hj_le : |Real.log M| ≤ Finset.sum Finset.univ (fun i : Fin m => |Real.log (2 * K * (S.geometry.epsilon i + 1))|) :=
      Finset.single_le_sum (f := fun i : Fin m => |Real.log (2 * K * (S.geometry.epsilon i + 1))|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith [hj_le]
  have hlogM_le : Real.log M ≤ (c - c₁) * P.referenceLog j u := by
    have h1 : Real.log M ≤ |Real.log M| := le_abs_self _
    have h2 : |Real.log M| ≤ (c - c₁) * 1 := by linarith [hc_diff]
    have h3 : (c - c₁) * 1 ≤ (c - c₁) * P.referenceLog j u := by
      have hc_sub_nonneg : 0 ≤ c - c₁ := (abs_nonneg _).trans hc_diff
      have hlog_ge1 : 1 ≤ P.referenceLog j u := (G.reference_positive sign j j u hu).le
      exact mul_le_mul_of_nonneg_left hlog_ge1 hc_sub_nonneg
    linarith
  have hexp_final : Real.exp (c₁ * P.referenceLog j u + Real.log M) ≤ Real.exp (c * P.referenceLog j u) := by
    apply Real.exp_le_exp.mpr
    linarith
  calc |γ'| ≤ M * Real.exp (c₁ * P.referenceLog j u) := hγ_exp1
    _ = Real.exp (c₁ * P.referenceLog j u + Real.log M) := hM_exp
    _ ≤ Real.exp (c * P.referenceLog j u) := hexp_final

end Hilbert16.Separation
