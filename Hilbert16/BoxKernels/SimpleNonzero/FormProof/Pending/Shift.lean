import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Basic
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Data
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
/-!
# Additive action step: `exists_shift`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric Filter

/-
Proof sketch:
For fixed `w` put `H₀ = pot (zeroProfC w)`, `δ = pot w - H₀` (`‖δ‖ ≤ Kh ‖X‖`), `R = rest w`
(`‖R‖ ≤ Kh ‖X‖`) and `F_w(u) = H₀ ((1+u)^λ - 1) + R log (1+u) - δ` on `‖u‖ ≤ 1/2`
(principal branches; `1 + u` stays in the right half plane). `F_w(0) = -δ`,
`F_w'(u) = λ H₀ (1+u)^{λ-1} + R/(1+u)`, and `|λ H₀| ≥ mb`. With `Λ` finite, `|λ| ≤ Λmax`;
for `‖u‖ ≤ t` and `t` small (depending only on `Kh`, `mb`, `Λmax`) `‖F_w'(u) - λ H₀‖ ≤ mb/2`
once `‖X‖ ≤ ρc`. Newton/contraction `u ↦ u - F_w(u)/(λ H₀)` maps the closed disc of radius
`Ks ‖X‖` (`Ks = 4 Kh (1 + Λmax)/mb`) into itself and contracts by 1/2: unique fixed point `u(w)`;
`shift w = 1 + u(w)`. Analyticity in `w`: the implicit function theorem for the holomorphic map
`(w, u) ↦ F_w(u)` with `∂_u F ≠ 0` (`HasStrictFDerivAt.implicitFunction`), plus uniqueness to
glue. Reading: `F_w` depends only on `(ω, X)`. Reality: for real `w` the real Newton map preserves
reals (use the real fixed point and uniqueness). `Ks · ρc ≤ 1/2` by choosing `ρc` small.
-/
/-- The shift `h` solving `H = H₀ h^λ + R log h` near `1`, with
`H₀ = H(ω, 0)`; its derivative in `h` at the origin is `λ H₀ = b(ω, 0) ≠ 0`.
Source: 10-terminal.tex:276–282. -/
private theorem exists_small_log_root {lam : ℚ} {L Kh mb ρ x : ℝ} {H d R : ℂ}
    (hKh : 0 < Kh) (hmb : 0 < mb) (hρ : 0 < ρ)
    (hx0 : 0 ≤ x) (hxρ : x ≤ ρ) (hlam : lam ≠ 0)
    (hL : ‖(lam : ℂ)‖ ≤ L)
    (hA : mb ≤ ‖(lam : ℂ) * H‖)
    (hd : ‖d‖ ≤ Kh * x) (hR : ‖R‖ ≤ Kh * x)
    (hsmall : (4 * L + 1) * (Kh / mb) * ρ ≤ 1 / 2)
    (hexp : 4 * L * (Kh / mb) * ρ ≤ 1) :
    ∃ y : ℂ, ‖y‖ ≤ 2 * (Kh / mb) * x ∧
      H * (Complex.exp ((lam : ℂ) * y) - 1) + R * y = d ∧
      (∀ z : ℂ, ‖z‖ ≤ 2 * (Kh / mb) * ρ →
        H * (Complex.exp ((lam : ℂ) * z) - 1) + R * z = d → z = y) ∧
      (∀ z : ℂ, ‖z‖ ≤ 2 * (Kh / mb) * ρ →
        ‖z - y‖ ≤ 2 * ‖(H * (Complex.exp ((lam : ℂ) * z) - 1) + R * z - d) /
          ((lam : ℂ) * H)‖) := by
  let C : ℝ := Kh / mb
  let A : ℂ := (lam : ℂ) * H
  have hC : 0 < C := by dsimp [C]; exact div_pos hKh hmb
  have hA' : mb ≤ ‖A‖ := by simpa [A] using hA
  have hA0 : A ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hmb hA')
  have hLam0 : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  have hH0 : H ≠ 0 := by
    intro hh
    apply hA0
    simp [A, hh]
  have hL0 : 0 ≤ L := le_trans (norm_nonneg _) hL
  let s : ℝ := 2 * C * ρ
  have hs : 0 < s := by dsimp [s]; positivity
  let T : ℂ → ℂ := fun y => d / A - (Complex.exp ((lam : ℂ) * y) - 1) / (lam : ℂ) +
    y - (R / A) * y
  have hTderiv : ∀ y, HasDerivAt T
      (1 - Complex.exp ((lam : ℂ) * y) - R / A) y := by
    intro y
    have he : HasDerivAt (fun z : ℂ => Complex.exp ((lam : ℂ) * z))
        ((lam : ℂ) * Complex.exp ((lam : ℂ) * y)) y := by
      convert (Complex.hasDerivAt_exp ((lam : ℂ) * y)).comp y
        ((hasDerivAt_id y).const_mul (lam : ℂ)) using 1
      · rfl
      · ring
    have hq : HasDerivAt (fun z : ℂ =>
        (Complex.exp ((lam : ℂ) * z) - 1) / (lam : ℂ))
        (Complex.exp ((lam : ℂ) * y)) y := by
      convert (he.sub_const 1).div_const (lam : ℂ) using 1
      all_goals first | rfl | (field_simp [hLam0] <;> ring)
    have hc : HasDerivAt (fun _ : ℂ => d / A) 0 y := hasDerivAt_const y _
    have hid : HasDerivAt (fun z : ℂ => z) 1 y := hasDerivAt_id y
    have hr : HasDerivAt (fun z : ℂ => (R / A) * z) (R / A) y :=
      by simpa using (hasDerivAt_id y).const_mul (R / A)
    have h := ((hc.sub hq).add hid).sub hr
    convert h using 1 <;> simp [T] <;> ring
  have hderivBound : ∀ y ∈ closedBall (0 : ℂ) s,
      ‖deriv T y‖ ≤ (1 / 2 : ℝ) := by
    intro y hy
    have hyNorm : ‖y‖ ≤ s := by
      simpa only [mem_closedBall, dist_zero_right] using hy
    have hly : ‖(lam : ℂ) * y‖ ≤ 1 := by
      calc
        ‖(lam : ℂ) * y‖ ≤ ‖(lam : ℂ)‖ * ‖y‖ := le_of_eq (norm_mul _ _)
        _ ≤ L * (2 * C * ρ) := by
          dsimp [s] at hyNorm
          exact mul_le_mul hL hyNorm (norm_nonneg _) hL0
        _ ≤ 1 := by dsimp [C] at hexp ⊢; nlinarith [hexp]
    have hexp' := Complex.norm_exp_sub_one_le hly
    have hRdiv : ‖R / A‖ ≤ C * x := by
      rw [norm_div]
      apply (div_le_iff₀ (norm_pos_iff.mpr hA0)).2
      have hmul := mul_le_mul_of_nonneg_left hA'
        (mul_nonneg (le_of_lt hC) hx0)
      have hmul' : Kh * x ≤ (C * x) * ‖A‖ := by
        dsimp [C] at hmul ⊢
        field_simp [ne_of_gt hmb] at hmul ⊢
        nlinarith [hmul]
      exact le_trans hR hmul'
    rw [(hTderiv y).deriv]
    have hsum : ‖1 - Complex.exp ((lam : ℂ) * y) - R / A‖ ≤
        ‖Complex.exp ((lam : ℂ) * y) - 1‖ + ‖R / A‖ := by
      calc
        ‖1 - Complex.exp ((lam : ℂ) * y) - R / A‖ ≤
            ‖1 - Complex.exp ((lam : ℂ) * y)‖ + ‖R / A‖ := norm_sub_le _ _
        _ = ‖Complex.exp ((lam : ℂ) * y) - 1‖ + ‖R / A‖ := by rw [norm_sub_rev]
    calc
      ‖1 - Complex.exp ((lam : ℂ) * y) - R / A‖ ≤
          ‖Complex.exp ((lam : ℂ) * y) - 1‖ + ‖R / A‖ := hsum
      _ ≤ 2 * (L * (2 * C * ρ)) + C * x := by
        apply add_le_add
        · calc
            ‖Complex.exp ((lam : ℂ) * y) - 1‖ ≤ 2 * ‖(lam : ℂ) * y‖ := hexp'
            _ ≤ 2 * (L * (2 * C * ρ)) := by
              apply mul_le_mul_of_nonneg_left
                (calc
                  ‖(lam : ℂ) * y‖ = ‖(lam : ℂ)‖ * ‖y‖ := norm_mul _ _
                  _ ≤ L * (2 * C * ρ) := by
                    dsimp [s] at hyNorm
                    exact mul_le_mul hL hyNorm (norm_nonneg _) hL0)
                (by norm_num)
        · exact hRdiv
      _ ≤ (4 * L + 1) * C * ρ := by
        have hxle : C * x ≤ C * ρ := mul_le_mul_of_nonneg_left hxρ (le_of_lt hC)
        nlinarith
      _ ≤ 1 / 2 := by simpa [C, mul_assoc] using hsmall
  have hdiff : ∀ y ∈ closedBall (0 : ℂ) s, DifferentiableAt ℂ T y :=
    fun y _ => (hTderiv y).differentiableAt
  have hlip : LipschitzOnWith (1 / 2 : NNReal) T (closedBall (0 : ℂ) s) := by
    refine (convex_closedBall (0 : ℂ) s).lipschitzOnWith_of_nnnorm_deriv_le
      (C := (1 / 2 : NNReal)) hdiff ?_
    intro y hy
    exact_mod_cast hderivBound y hy
  have hT0 : ‖T 0‖ ≤ C * x := by
    have hdiv : ‖d / A‖ ≤ C * x := by
      rw [norm_div]
      apply (div_le_iff₀ (norm_pos_iff.mpr hA0)).2
      have hmul := mul_le_mul_of_nonneg_left hA'
        (mul_nonneg (le_of_lt hC) hx0)
      have hmul' : Kh * x ≤ (C * x) * ‖A‖ := by
        dsimp [C] at hmul ⊢
        field_simp [ne_of_gt hmb] at hmul ⊢
        nlinarith [hmul]
      exact le_trans hd hmul'
    simpa [T, hLam0] using hdiv
  have hzero : (0 : ℂ) ∈ closedBall (0 : ℂ) s := mem_closedBall_self (le_of_lt hs)
  have hmaps : MapsTo T (closedBall (0 : ℂ) s) (closedBall (0 : ℂ) s) := by
    intro y hy
    have hyNorm : ‖y‖ ≤ s := by
      simpa only [mem_closedBall, dist_zero_right] using hy
    have hdist : ‖T y - T 0‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
      simpa [dist_eq_norm] using hlip.dist_le_mul y hy 0 hzero
    rw [mem_closedBall, dist_zero_right]
    calc
      ‖T y‖ ≤ ‖T y - T 0‖ + ‖T 0‖ := by
        have h := norm_add_le (T y - T 0) (T 0)
        simpa [sub_add_cancel] using h
      _ ≤ (1 / 2 : ℝ) * ‖y‖ + C * x := add_le_add hdist hT0
      _ ≤ (1 / 2 : ℝ) * s + C * ρ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hyNorm (by norm_num)
        · exact mul_le_mul_of_nonneg_left hxρ (le_of_lt hC)
      _ = s := by dsimp [s, C]; ring
  let Trestr := hmaps.restrict T (closedBall (0 : ℂ) s) (closedBall (0 : ℂ) s)
  have hcontract : ContractingWith (1 / 2 : NNReal) Trestr := by
    refine ⟨by norm_num, hlip.mapsToRestrict hmaps⟩
  obtain ⟨y, hy, hfix, -⟩ := hcontract.exists_fixedPoint' isClosed_closedBall.isComplete
    hmaps hzero (edist_ne_top _ _)
  have hfixed : T y = y := by
    have h := hfix.eq
    simpa [Trestr] using h
  have hyNorm : ‖y‖ ≤ 2 * C * x := by
    have hdist : ‖y - T 0‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
      simpa [hfixed, dist_eq_norm, dist_zero_right] using hlip.dist_le_mul y hy 0 hzero
    have hself : ‖y‖ ≤ (1 / 2 : ℝ) * ‖y‖ + C * x := by
      calc
        ‖y‖ = ‖(y - T 0) + T 0‖ := by congr 1 <;> abel
        _ ≤ ‖y - T 0‖ + ‖T 0‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * ‖y‖ + C * x := add_le_add hdist hT0
    nlinarith [hself]
  have hroot : H * (Complex.exp ((lam : ℂ) * y) - 1) + R * y = d := by
    let q : ℂ := Complex.exp ((lam : ℂ) * y) - 1
    have hf : d / A - (Complex.exp ((lam : ℂ) * y) - 1) / (lam : ℂ) -
        (R / A) * y = 0 := by
      have := hfixed
      dsimp [T] at this
      linear_combination this
    have hcalc : (d / A - q / (lam : ℂ) - (R / A) * y) * (A * (lam : ℂ)) =
        (lam : ℂ) * (d - H * q - R * y) := by
      dsimp [A, q]
      field_simp [hLam0, hH0] <;> ring
    have hzero' : (lam : ℂ) * (d - H * q - R * y) = 0 := by
      calc
        _ = (d / A - q / (lam : ℂ) - (R / A) * y) * (A * (lam : ℂ)) := hcalc.symm
        _ = 0 := by simpa [q] using congrArg (fun z : ℂ => z * (A * (lam : ℂ))) hf
    have htarget : d - H * q - R * y = 0 := (mul_eq_zero.mp hzero').resolve_left hLam0
    linear_combination -htarget
  have hroot_unique : ∀ z : ℂ, ‖z‖ ≤ 2 * C * ρ →
      H * (Complex.exp ((lam : ℂ) * z) - 1) + R * z = d → z = y := by
    intro z hz hEq
    have hzball : z ∈ closedBall (0 : ℂ) s := by
      simpa [s, mem_closedBall, dist_zero_right, C] using hz
    have hnorm : d / A - (Complex.exp ((lam : ℂ) * z) - 1) / (lam : ℂ) -
        (R / A) * z = 0 := by
      field_simp [A, hLam0, hH0]
      linear_combination -(lam : ℂ) * hEq
    have hfixedz : T z = z := by
      dsimp [T]
      linear_combination hnorm
    have hdist := hlip.dist_le_mul z hzball y hy
    have hdist' : dist z y ≤ (1 / 2 : ℝ) * dist z y := by
      simpa [hfixedz, hfixed] using hdist
    have hzero' : dist z y = 0 := by
      have hd0 : 0 ≤ dist z y := dist_nonneg
      nlinarith [hd0]
    exact dist_eq_zero.mp hzero'
  have hroot_residual : ∀ z : ℂ, ‖z‖ ≤ 2 * C * ρ →
      ‖z - y‖ ≤ 2 * ‖(H * (Complex.exp ((lam : ℂ) * z) - 1) + R * z - d) /
        ((lam : ℂ) * H)‖ := by
    intro z hz
    by_cases h : H * (Complex.exp ((lam : ℂ) * z) - 1) + R * z = d
    · have hUnique := hroot_unique z hz h
      subst z
      have hN : H * (Complex.exp ((lam : ℂ) * y) - 1) + R * y - d = 0 := by
        linear_combination hroot
      simp [hN]
    · have hzball : z ∈ closedBall (0 : ℂ) s := by
        simpa [s, mem_closedBall, dist_zero_right, C] using hz
      have hdist := hlip.dist_le_mul z hzball y hy
      have hdist' : ‖T z - y‖ ≤ (1 / 2 : ℝ) * ‖z - y‖ := by
        simpa [hfixed, dist_eq_norm] using hdist
      have htriangle : ‖z - y‖ ≤ ‖z - T z‖ + ‖T z - y‖ := by
        calc
          ‖z - y‖ = ‖(z - T z) + (T z - y)‖ := by congr 1 <;> abel
          _ ≤ _ := norm_add_le _ _
      have hresid : z - T z =
          (H * (Complex.exp ((lam : ℂ) * z) - 1) + R * z - d) / A := by
        dsimp [T]
        field_simp [A, hA0, hLam0, hH0] <;> ring
      have hbound : ‖z - y‖ ≤ 2 * ‖z - T z‖ := by
        nlinarith [htriangle, hdist', norm_nonneg (z - T z)]
      rw [hresid] at hbound
      simpa [A] using hbound
  refine ⟨y, ?_, hroot, hroot_unique, hroot_residual⟩
  dsimp [C] at hyNorm ⊢
  exact hyNorm

private theorem complexify_mkArg_shift {k r : ℕ} (ω : Space k) (X : Space r) (z : ℝ) :
    complexify (mkArg ω X z) = mkArgC (complexify ω) (complexify X) (z : ℂ) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [mkArg, mkArgC, complexify]
  · simp [mkArg, mkArgC, complexify]

private theorem zeroProfC_complexify_shift {k r : ℕ} (x : Space (k + r + 1)) :
    zeroProfC (complexify x) =
      complexify (mkArg (argOrd x) (0 : Space r) (x (Fin.last _))) := by
  rw [complexify_mkArg_shift]
  have hOrd : argOrdC (complexify x) = complexify (argOrd x) := by
    funext i
    rfl
  change mkArgC (argOrdC (complexify x)) 0 ((complexify x) (Fin.last _)) =
    mkArgC (complexify (argOrd x)) (complexify (0 : Space r))
      ((x (Fin.last _) : ℝ) : ℂ)
  rw [hOrd]
  have hz : complexify (0 : Space r) = (0 : ComplexSpace r) := by
    funext j
    simp [complexify]
  rw [hz]
  simp [mkArgC, complexify]

private theorem baseBoxC_isOpen_shift {k r : ℕ} (ω₀ : ComplexSpace k) (ρ : ℝ) :
    IsOpen (baseBoxC (r := r) ω₀ ρ) := by
  have h1 : Continuous fun w : ComplexSpace (k + r + 1) => argOrdC w :=
    continuous_pi fun _ => continuous_apply _
  have h2 : Continuous fun w : ComplexSpace (k + r + 1) => argProfC w :=
    continuous_pi fun _ => continuous_apply _
  exact (isOpen_lt (continuous_norm.comp (h1.sub continuous_const)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp h2) continuous_const)

universe u v

private theorem analytic_inverse_at_shift
    {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {f : E → F} {c : E} (hf : AnalyticAt 𝕜 f c) (i : E ≃L[𝕜] F)
    (hi : fderiv 𝕜 f c = i.toContinuousLinearMap) :
    ∃ g : F → E, AnalyticAt 𝕜 g (f c) ∧ g (f c) = c ∧
      (∀ᶠ x in nhds c, g (f x) = x) ∧
      (∀ᶠ y in nhds (f c), f (g y) = y) := by
  have hd : HasStrictFDerivAt f i.toContinuousLinearMap c := by
    rw [← hi]
    exact hf.hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph f
  have hc : c ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  obtain ⟨p, hp⟩ := hf
  have hcoeff : p 1 = (continuousMultilinearCurryFin1 𝕜 E F).symm i.toContinuousLinearMap := by
    apply (continuousMultilinearCurryFin1 𝕜 E F).injective
    rw [(continuousMultilinearCurryFin1 𝕜 E F).apply_symm_apply]
    exact hp.fderiv_eq.symm.trans hi
  have hg : AnalyticAt 𝕜 R.symm (f c) :=
    (R.hasFPowerSeriesAt_symm hc hp hcoeff).analyticAt
  refine ⟨R.symm, hg, ?_, ?_, ?_⟩
  · exact R.left_inv hc
  · exact R.eventually_left_inverse hc
  · exact R.eventually_right_inverse' hc

private theorem triangular_linear_equiv_shift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (D : E × ℂ →L[ℂ] ℂ) (ha : (D.comp (ContinuousLinearMap.inr ℂ E ℂ)) 1 ≠ 0) :
    ∃ e : (E × ℂ) ≃L[ℂ] (ℂ × E),
      e.toContinuousLinearMap = D.prod (ContinuousLinearMap.fst ℂ E ℂ) := by
  let dleft : E →L[ℂ] ℂ := D.comp (ContinuousLinearMap.inl ℂ E ℂ)
  let dright : ℂ →L[ℂ] ℂ := D.comp (ContinuousLinearMap.inr ℂ E ℂ)
  let a : ℂ := dright 1
  have ha' : a ≠ 0 := by simpa [a, dright] using ha
  have hRightAt (v : ℂ) : dright v = a * v := by
    calc
      dright v = dright (v • (1 : ℂ)) := by simp
      _ = v • dright 1 := map_smul dright v 1
      _ = a * v := by simp [a, smul_eq_mul, mul_comm]
  have hsplit (u : E) (v : ℂ) : D (u, v) = dleft u + a * v := by
    have hp : (u, v) = (u, 0) + (0, v) := by ext <;> simp
    calc
      D (u, v) = D ((u, 0) + (0, v)) := by rw [hp]
      _ = D (u, 0) + D (0, v) := map_add _ _ _
      _ = dleft u + dright v := by simp [dleft, dright]
      _ = dleft u + a * v := by rw [hRightAt]
  let L : E × ℂ →L[ℂ] ℂ × E := D.prod (ContinuousLinearMap.fst ℂ E ℂ)
  let Li : ℂ × E →L[ℂ] E × ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ E).prod
      ((ContinuousLinearMap.toSpanSingleton ℂ a⁻¹).comp
        ((ContinuousLinearMap.fst ℂ ℂ E) -
          (dleft.comp (ContinuousLinearMap.snd ℂ ℂ E))))
  have hLapply (p : E × ℂ) : L p = (D p, p.1) := by rfl
  have hLiApply (q : ℂ × E) : Li q = (q.2, a⁻¹ * (q.1 - dleft q.2)) := by
    simp [Li, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hLeft : ∀ p : E × ℂ, Li (L p) = p := by
    intro p
    rcases p with ⟨u, v⟩
    rw [hLapply, hLiApply]
    apply Prod.ext
    · rfl
    · rw [hsplit]
      field_simp [ha'] <;> ring
  have hRightInv : ∀ q : ℂ × E, L (Li q) = q := by
    intro q
    rcases q with ⟨s, u⟩
    rw [hLiApply, hLapply]
    apply Prod.ext
    · change D (u, a⁻¹ * (s - dleft u)) = s
      rw [hsplit]
      field_simp [ha'] <;> ring
    · rfl
  have hbij : Function.Bijective L := by
    constructor
    · intro p q hpq
      calc
        p = Li (L p) := (hLeft p).symm
        _ = Li (L q) := congrArg Li hpq
        _ = q := hLeft q
    · intro q
      exact ⟨Li q, hRightInv q⟩
  let eLin : (E × ℂ) ≃ₗ[ℂ] (ℂ × E) := LinearEquiv.ofBijective L.toLinearMap hbij
  have hcoe : (eLin : E × ℂ → ℂ × E) = L := by
    funext p
    rfl
  have hcont : Continuous eLin := by
    rw [hcoe]
    exact L.continuous
  let e : (E × ℂ) ≃L[ℂ] (ℂ × E) := eLin.toContinuousLinearEquivOfContinuous hcont
  refine ⟨e, ?_⟩
  apply ContinuousLinearMap.ext
  intro p
  change eLin p = L p
  exact congrFun hcoe p

theorem exists_shift (Λ : Finset ℚ) (ρb Kh mb : ℝ) (hρb : 0 < ρb) (hKh : 0 < Kh) (hmb : 0 < mb) :
    ∃ ρc Ks : ℝ, 0 < ρc ∧ ρc ≤ ρb ∧ 0 < Ks ∧ Ks * ρc ≤ 1 / 2 ∧
      ∀ (k r : ℕ) (lam : ℚ), lam ∈ Λ → lam ≠ 0 →
      ∀ (ω₀ : Space k) (pot rest : ComplexSpace (k + r + 1) → ℂ),
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → pot w = pot w') →
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → rest w = rest w') →
        AnalyticOnNhd ℂ pot (baseBoxC (complexify ω₀) ρb) →
        AnalyticOnNhd ℂ rest (baseBoxC (complexify ω₀) ρb) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρb, ‖pot w‖ ≤ Kh) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρb,
          ‖pot w - pot (zeroProfC w)‖ ≤ Kh * ‖argProfC w‖) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρb, ‖rest w‖ ≤ Kh * ‖argProfC w‖) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρb, mb ≤ ‖(lam : ℂ) * pot (zeroProfC w)‖) →
        (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρb →
          (pot (complexify x)).im = 0 ∧ (rest (complexify x)).im = 0) →
        ∃ shift : ComplexSpace (k + r + 1) → ℂ,
          (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → shift w = shift w') ∧
          AnalyticOnNhd ℂ shift (baseBoxC (complexify ω₀) ρc) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρc,
            pot w = pot (zeroProfC w) * shift w ^ ((lam : ℚ) : ℂ) +
              rest w * Complex.log (shift w)) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρc, ‖shift w - 1‖ ≤ Ks * ‖argProfC w‖) ∧
          (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρc →
            (shift (complexify x)).im = 0) := by
  classical
  let C : ℝ := Kh / mb
  let L : ℝ := 1 + Λ.sum (fun q => |(q : ℝ)|)
  let ρc : ℝ := min ρb (min (1 / (8 * C))
    (min (Real.pi / (4 * C)) (1 / (2 * C * (4 * L + 1)))))
  let Ks : ℝ := 4 * C
  have hC : 0 < C := by dsimp [C]; exact div_pos hKh hmb
  have hL : 0 < L := by dsimp [L]; positivity
  have hρc : 0 < ρc := by dsimp [ρc]; positivity
  have hρcB : ρc ≤ ρb := by dsimp [ρc]; exact min_le_left _ _
  have hρc₁ : ρc ≤ 1 / (8 * C) := by
    dsimp [ρc]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hρcPi : ρc ≤ Real.pi / (4 * C) := by
    dsimp [ρc]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρc₂ : ρc ≤ 1 / (2 * C * (4 * L + 1)) := by
    dsimp [ρc]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hKs : 0 < Ks := by dsimp [Ks]; positivity
  have hKsρc : Ks * ρc ≤ 1 / 2 := by
    dsimp [Ks]
    calc
      4 * C * ρc ≤ 4 * C * (1 / (8 * C)) :=
        mul_le_mul_of_nonneg_left hρc₁ (by positivity)
      _ = 1 / 2 := by field_simp [ne_of_gt hC]; ring
  have hsmall : (4 * L + 1) * C * ρc ≤ 1 / 2 := by
    calc
      (4 * L + 1) * C * ρc ≤ (4 * L + 1) * C * (1 / (2 * C * (4 * L + 1))) :=
        mul_le_mul_of_nonneg_left hρc₂ (by positivity)
      _ = 1 / 2 := by
        field_simp [ne_of_gt hC, ne_of_gt (show 0 < 4 * L + 1 by positivity)]
        <;> ring
  have hexp : 4 * L * C * ρc ≤ 1 := by
    calc
      4 * L * C * ρc ≤ 4 * L * C * (1 / (2 * C * (4 * L + 1))) :=
        mul_le_mul_of_nonneg_left hρc₂ (by positivity)
      _ = 2 * L / (4 * L + 1) := by
        field_simp [ne_of_gt hC, ne_of_gt (show 0 < 4 * L + 1 by positivity)]
        ring
      _ ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith [hL])
  have hLamBound {lam : ℚ} (hl : lam ∈ Λ) : ‖(lam : ℂ)‖ ≤ L := by
    have hsum : |(lam : ℝ)| ≤ Λ.sum (fun q => |(q : ℝ)|) :=
      Finset.single_le_sum (s := Λ) (a := lam) (f := fun q : ℚ => |(q : ℝ)|)
        (fun q _ => abs_nonneg _) hl
    have hcast : ‖(lam : ℂ)‖ = |(lam : ℝ)| := by norm_cast
    rw [hcast]
    dsimp [L]
    linarith
  have hprofileRoot : ∀ (k r : ℕ) (lam : ℚ), lam ∈ Λ → lam ≠ 0 →
      ∀ (ω₀ : Space k) (pot rest : ComplexSpace (k + r + 1) → ℂ),
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → pot w = pot w') →
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → rest w = rest w') →
        (∀ w ∈ baseBoxC (complexify ω₀) ρb,
          ‖pot w - pot (zeroProfC w)‖ ≤ Kh * ‖argProfC w‖) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρb, ‖rest w‖ ≤ Kh * ‖argProfC w‖) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρb,
          mb ≤ ‖(lam : ℂ) * pot (zeroProfC w)‖) →
        ∀ w ∈ baseBoxC (complexify ω₀) ρc,
          ∃ y : ℂ, ‖y‖ ≤ 2 * C * ‖argProfC w‖ ∧
            pot (zeroProfC w) * (Complex.exp ((lam : ℂ) * y) - 1) + rest w * y =
              pot w - pot (zeroProfC w) ∧
            (∀ z : ℂ, ‖z‖ ≤ 2 * C * ρc →
              pot (zeroProfC w) * (Complex.exp ((lam : ℂ) * z) - 1) + rest w * z =
                pot w - pot (zeroProfC w) → z = y) ∧
            (∀ z : ℂ, ‖z‖ ≤ 2 * C * ρc →
              ‖z - y‖ ≤ 2 * ‖(pot (zeroProfC w) * (Complex.exp ((lam : ℂ) * z) - 1) +
                rest w * z - (pot w - pot (zeroProfC w))) / ((lam : ℂ) * pot (zeroProfC w))‖) := by
    intro k r lam hlam hlam0 ω₀ pot rest hpotRead hrestRead hpotDiff hrestBound hnondeg w hw
    have hwB : w ∈ baseBoxC (complexify ω₀) ρb := baseBoxC_mono hρcB hw
    exact exists_small_log_root (lam := lam) (L := L) (Kh := Kh) (mb := mb)
      (ρ := ρc) (x := ‖argProfC w‖) (H := pot (zeroProfC w))
      (d := pot w - pot (zeroProfC w)) (R := rest w)
      hKh hmb hρc (norm_nonneg _) (le_of_lt hw.2) hlam0 (hLamBound hlam)
      (hnondeg w hwB) (hpotDiff w hwB) (hrestBound w hwB) hsmall hexp
  refine ⟨ρc, Ks, hρc, hρcB, hKs, hKsρc, ?_⟩
  intro k r lam hlam hlam0 ω₀ pot rest hpotRead hrestRead hpotAnalytic hrestAnalytic
    hpotBound hpotDiff hrestBound hnondeg hreal
  let ωc : ComplexSpace k := complexify ω₀
  let D : Set (ComplexSpace (k + r + 1)) := baseBoxC ωc ρc
  let B : Set (ComplexSpace (k + r + 1)) := baseBoxC ωc ρb
  have hDsub : D ⊆ B := by
    intro w hw
    exact baseBoxC_mono hρcB hw
  have hroots := hprofileRoot k r lam hlam hlam0 ω₀ pot rest hpotRead hrestRead
    hpotDiff hrestBound hnondeg
  let Y : ComplexSpace (k + r + 1) → ℂ := fun w =>
    if hw : w ∈ D then Classical.choose (hroots w hw) else 0
  have hYspec {w : ComplexSpace (k + r + 1)} (hw : w ∈ D) :
      ‖Y w‖ ≤ 2 * C * ‖argProfC w‖ ∧
        pot (zeroProfC w) * (Complex.exp ((lam : ℂ) * Y w) - 1) + rest w * Y w =
          pot w - pot (zeroProfC w) ∧
        ∀ z : ℂ, ‖z‖ ≤ 2 * C * ρc →
          pot (zeroProfC w) * (Complex.exp ((lam : ℂ) * z) - 1) + rest w * z =
            pot w - pot (zeroProfC w) → z = Y w := by
    dsimp [Y]
    rw [dif_pos hw]
    rcases Classical.choose_spec (hroots w hw) with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3⟩
  have hYcompare {w : ComplexSpace (k + r + 1)} (hw : w ∈ D) :
      ∀ z : ℂ, ‖z‖ ≤ 2 * C * ρc →
        ‖z - Y w‖ ≤ 2 * ‖(pot (zeroProfC w) * (Complex.exp ((lam : ℂ) * z) - 1) +
          rest w * z - (pot w - pot (zeroProfC w))) / ((lam : ℂ) * pot (zeroProfC w))‖ := by
    simpa [Y, hw] using (Classical.choose_spec (hroots w hw)).2.2.2
  let shift : ComplexSpace (k + r + 1) → ℂ := fun w => Complex.exp (Y w)
  refine ⟨shift, ?_, ?_, ?_, ?_, ?_⟩
  · intro w w' hOrd hProf
    by_cases hw : w ∈ D
    · have hw' : w' ∈ D := by
        change ‖argOrdC w' - ωc‖ < ρc ∧ ‖argProfC w'‖ < ρc
        rw [← hOrd, ← hProf]
        exact hw
      have hOrd0 : argOrdC (zeroProfC w) = argOrdC (zeroProfC w') := by
        simp [zeroProfC, argOrdC_mkArgC, hOrd]
      have hProf0 : argProfC (zeroProfC w) = argProfC (zeroProfC w') := by
        simp [zeroProfC, argProfC_mkArgC]
      have hH0 : pot (zeroProfC w) = pot (zeroProfC w') :=
        hpotRead _ _ hOrd0 hProf0
      have hPot : pot w = pot w' := hpotRead _ _ hOrd hProf
      have hRest : rest w = rest w' := hrestRead _ _ hOrd hProf
      have hYbound : ‖Y w'‖ ≤ 2 * C * ρc := by
        calc
          ‖Y w'‖ ≤ 2 * C * ‖argProfC w'‖ := (hYspec hw').1
          _ ≤ 2 * C * ρc := mul_le_mul_of_nonneg_left (le_of_lt hw'.2) (by positivity)
      have hYeq : pot (zeroProfC w) * (Complex.exp ((lam : ℂ) * Y w') - 1) +
          rest w * Y w' = pot w - pot (zeroProfC w) := by
        rw [hH0, hRest, hPot]
        exact (hYspec hw').2.1
      have hUnique := (hYspec hw).2.2 (Y w') hYbound hYeq
      simpa [shift, Y, hw, hw'] using (congrArg Complex.exp hUnique).symm
    · have hw' : w' ∉ D := by
        intro hw'
        apply hw
        change ‖argOrdC w - ωc‖ < ρc ∧ ‖argProfC w‖ < ρc
        rw [hOrd, hProf]
        exact hw'
      simp [shift, Y, hw, hw']
  · intro w hw
    have hwB : w ∈ B := hDsub hw
    let y : ℂ := Y w
    let Hfun : ComplexSpace (k + r + 1) → ℂ := fun v => pot (zeroProfC v)
    let Delta : ComplexSpace (k + r + 1) → ℂ := fun v => pot v - Hfun v
    let F : (ComplexSpace (k + r + 1) × ℂ) → ℂ := fun p =>
      Hfun p.1 * (Complex.exp ((lam : ℂ) * p.2) - 1) + rest p.1 * p.2 - Delta p.1
    have hZeroAnalytic : AnalyticAt ℂ zeroProfC w := by
      rw [analyticAt_pi_iff]
      have hcoord (i : Fin (k + r + 1)) :
          AnalyticAt ℂ (fun v : ComplexSpace (k + r + 1) => v i) w :=
        (ContinuousLinearMap.proj (R := ℂ) i).analyticAt w
      intro i
      unfold zeroProfC mkArgC argOrdC
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa only [Fin.append_left] using hcoord (Fin.castAdd 1 (Fin.castAdd r j))
        · simpa [Fin.append_left, Fin.append_right] using
            (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexSpace (k + r + 1) => (0 : ℂ)) w)
      · simpa [Fin.append_right] using hcoord (Fin.last (k + r))
    have hPotAt : AnalyticAt ℂ pot w := hpotAnalytic w hwB
    have hRestAt : AnalyticAt ℂ rest w := hrestAnalytic w hwB
    have hZeroComp : AnalyticAt ℂ (fun p : ComplexSpace (k + r + 1) × ℂ =>
        zeroProfC p.1) (w, y) :=
      AnalyticAt.comp (g := zeroProfC) (f := fun p : ComplexSpace (k + r + 1) × ℂ => p.1)
        hZeroAnalytic analyticAt_fst
    have hHcomp : AnalyticAt ℂ (fun p : ComplexSpace (k + r + 1) × ℂ =>
        Hfun p.1) (w, y) :=
      AnalyticAt.comp (g := pot) (f := fun p : ComplexSpace (k + r + 1) × ℂ => zeroProfC p.1)
        (hpotAnalytic (zeroProfC w) (zeroProfC_mem hρb hwB)) hZeroComp
    have hPotComp : AnalyticAt ℂ (fun p : ComplexSpace (k + r + 1) × ℂ => pot p.1)
        (w, y) := AnalyticAt.comp (g := pot)
          (f := fun p : ComplexSpace (k + r + 1) × ℂ => p.1) hPotAt analyticAt_fst
    have hRestComp : AnalyticAt ℂ (fun p : ComplexSpace (k + r + 1) × ℂ => rest p.1)
        (w, y) := AnalyticAt.comp (g := rest)
          (f := fun p : ComplexSpace (k + r + 1) × ℂ => p.1) hRestAt analyticAt_fst
    have hDeltaComp : AnalyticAt ℂ (fun p : ComplexSpace (k + r + 1) × ℂ => Delta p.1)
        (w, y) := by
      dsimp [Delta]
      exact hPotComp.sub hHcomp
    have hExpInput : AnalyticAt ℂ (fun p : ComplexSpace (k + r + 1) × ℂ =>
        (lam : ℂ) * p.2) (w, y) := analyticAt_const.mul analyticAt_snd
    have hExpAnalytic : AnalyticAt ℂ (fun p : ComplexSpace (k + r + 1) × ℂ =>
        Complex.exp ((lam : ℂ) * p.2)) (w, y) := hExpInput.cexp'
    have hFanalytic : AnalyticAt ℂ F (w, y) := by
      dsimp [F]
      exact ((hHcomp.mul (hExpAnalytic.sub analyticAt_const)).add
        (hRestComp.mul analyticAt_snd)).sub hDeltaComp
    have hFzero : F (w, y) = 0 := by
      dsimp [F, Hfun, Delta, y]
      linear_combination (hYspec hw).2.1
    have hExpDeriv : HasDerivAt (fun z : ℂ => Complex.exp ((lam : ℂ) * z))
        ((lam : ℂ) * Complex.exp ((lam : ℂ) * y)) y := by
      convert (Complex.hasDerivAt_exp ((lam : ℂ) * y)).comp y
        ((hasDerivAt_id y).const_mul (lam : ℂ)) using 1
      · rfl
      · ring
    have hTerm1 : HasDerivAt (fun z : ℂ =>
        Hfun w * (Complex.exp ((lam : ℂ) * z) - 1))
        (Hfun w * ((lam : ℂ) * Complex.exp ((lam : ℂ) * y))) y := by
      convert (hExpDeriv.sub_const 1).const_mul (Hfun w) using 1 <;>
        simp [Function.comp_def] <;> ring
    have hTerm2 : HasDerivAt (fun z : ℂ => rest w * z) (rest w) y := by
      simpa using (hasDerivAt_id y).const_mul (rest w)
    have hConst : HasDerivAt (fun _ : ℂ => Delta w) 0 y := hasDerivAt_const y _
    have hSlice : HasDerivAt (fun z : ℂ => F (w, z))
        (Hfun w * ((lam : ℂ) * Complex.exp ((lam : ℂ) * y)) + rest w) y := by
      have h := (hTerm1.add hTerm2).sub hConst
      have heq : (fun z : ℂ => F (w, z)) =ᶠ[nhds y]
          (fun z => Hfun w * (Complex.exp ((lam : ℂ) * z) - 1) + rest w * z - Delta w) := by
        filter_upwards [] with z
        rfl
      simpa using h.congr_of_eventuallyEq heq
    let dF : (ComplexSpace (k + r + 1) × ℂ) →L[ℂ] ℂ := fderiv ℂ F (w, y)
    let dRight := dF.comp (ContinuousLinearMap.inr ℂ (ComplexSpace (k + r + 1)) ℂ)
    let a : ℂ := dRight 1
    have hSliceF : HasFDerivAt (fun z : ℂ => F (w, z)) dRight y := by
      simpa [dF, dRight, Function.comp_def] using
        hFanalytic.hasStrictFDerivAt.hasFDerivAt.comp y
          (hasFDerivAt_prodMk_right w y)
    have haEq : a = Hfun w * ((lam : ℂ) * Complex.exp ((lam : ℂ) * y)) + rest w := by
      simpa [a, dRight] using hSliceF.hasDerivAt.unique hSlice
    let A : ℂ := (lam : ℂ) * Hfun w
    have hAlo : mb ≤ ‖A‖ := by
      simpa [A, Hfun] using hnondeg w hwB
    have hA0 : A ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hmb hAlo)
    have hLam0 : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam0
    have hH0 : Hfun w ≠ 0 := by
      intro h
      apply hA0
      simp [A, h]
    have hYmax : ‖y‖ ≤ 2 * C * ρc := by
      calc
        ‖y‖ = ‖Y w‖ := by rfl
        _ ≤ 2 * C * ‖argProfC w‖ := (hYspec hw).1
        _ ≤ 2 * C * ρc := mul_le_mul_of_nonneg_left (le_of_lt hw.2) (by positivity)
    have hly : ‖(lam : ℂ) * y‖ ≤ 1 := by
      calc
        ‖(lam : ℂ) * y‖ = ‖(lam : ℂ)‖ * ‖y‖ := norm_mul _ _
        _ ≤ L * (2 * C * ρc) := mul_le_mul (hLamBound hlam) hYmax
          (norm_nonneg _) (le_trans (norm_nonneg _) (hLamBound hlam))
        _ ≤ 1 := by nlinarith [hexp]
    have hRdiv : ‖rest w / A‖ ≤ C * ‖argProfC w‖ := by
      rw [norm_div]
      apply (div_le_iff₀ (norm_pos_iff.mpr hA0)).2
      have hmul := mul_le_mul_of_nonneg_left hAlo
        (mul_nonneg (le_of_lt hC) (norm_nonneg (argProfC w)))
      have hmul' : Kh * ‖argProfC w‖ ≤ (C * ‖argProfC w‖) * ‖A‖ := by
        dsimp [C] at hmul ⊢
        field_simp [ne_of_gt hmb] at hmul ⊢
        nlinarith [hmul]
      exact le_trans (hrestBound w hwB) hmul'
    have hArel : (Hfun w * ((lam : ℂ) * Complex.exp ((lam : ℂ) * y)) + rest w) / A =
        Complex.exp ((lam : ℂ) * y) + rest w / A := by
      dsimp [A]
      field_simp [hLam0, hH0] <;> ring
    have hclose : ‖1 - a / A‖ ≤ 1 / 2 := by
      rw [haEq, hArel]
      have hexp' := Complex.norm_exp_sub_one_le hly
      calc
        ‖1 - (Complex.exp ((lam : ℂ) * y) + rest w / A)‖ =
            ‖(1 - Complex.exp ((lam : ℂ) * y)) - rest w / A‖ := by congr 1 <;> ring
        _ ≤ ‖1 - Complex.exp ((lam : ℂ) * y)‖ + ‖rest w / A‖ := norm_sub_le _ _
        _ = ‖Complex.exp ((lam : ℂ) * y) - 1‖ + ‖rest w / A‖ := by rw [norm_sub_rev]
        _ ≤ 2 * (L * (2 * C * ρc)) + C * ‖argProfC w‖ := by
          apply add_le_add
          · calc
              ‖Complex.exp ((lam : ℂ) * y) - 1‖ ≤ 2 * ‖(lam : ℂ) * y‖ := hexp'
              _ ≤ 2 * (L * (2 * C * ρc)) := by
                exact mul_le_mul_of_nonneg_left
                  (calc
                    ‖(lam : ℂ) * y‖ = ‖(lam : ℂ)‖ * ‖y‖ := norm_mul _ _
                    _ ≤ L * (2 * C * ρc) := by
                      exact mul_le_mul (hLamBound hlam) hYmax (norm_nonneg _) (le_trans
                        (norm_nonneg _) (hLamBound hlam))) (by norm_num)
          · exact hRdiv
        _ ≤ (4 * L + 1) * C * ρc := by
          have hxle : C * ‖argProfC w‖ ≤ C * ρc :=
            mul_le_mul_of_nonneg_left (le_of_lt hw.2) (le_of_lt hC)
          nlinarith
        _ ≤ 1 / 2 := hsmall
    have ha0 : a ≠ 0 := by
      intro h
      have h' := hclose
      rw [h] at h'
      norm_num at h'
    obtain ⟨e, he⟩ := triangular_linear_equiv_shift dF ha0
    let Phi : (ComplexSpace (k + r + 1) × ℂ) → ℂ × ComplexSpace (k + r + 1) :=
      fun p => (F p, p.1)
    have hPhiAnalytic : AnalyticAt ℂ Phi (w, y) := by
      dsimp [Phi]
      exact hFanalytic.prod analyticAt_fst
    have hPhiHas : HasFDerivAt Phi
        (dF.prod (ContinuousLinearMap.fst ℂ (ComplexSpace (k + r + 1)) ℂ)) (w, y) := by
      dsimp [Phi, dF]
      exact hFanalytic.differentiableAt.hasFDerivAt.prodMk hasFDerivAt_fst
    have hPhiDeriv : fderiv ℂ Phi (w, y) = e.toContinuousLinearMap :=
      hPhiHas.fderiv |>.trans he.symm
    obtain ⟨g, hg, hgc, _, hright⟩ := analytic_inverse_at_shift hPhiAnalytic e hPhiDeriv
    have hPhiCenter : Phi (w, y) = (0, w) := by
      change (F (w, y), w) = (0, w)
      exact Prod.ext hFzero rfl
    have hgAt : AnalyticAt ℂ g (0, w) := by
      rw [← hPhiCenter]
      exact hg
    let tau : ComplexSpace (k + r + 1) → ℂ := fun p => (g (0, p)).2
    have hpAnalytic : AnalyticAt ℂ (fun p : ComplexSpace (k + r + 1) => ((0 : ℂ), p)) w :=
      (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexSpace (k + r + 1) => (0 : ℂ)) w).prod
        analyticAt_id
    have htauAnalytic : AnalyticAt ℂ tau w := by
      dsimp [tau]
      exact analyticAt_snd.comp (hgAt.comp hpAnalytic)
    have htauCenter : tau w = y := by
      dsimp [tau]
      have h := congrArg Prod.snd hgc
      rw [hPhiCenter] at h
      exact h
    have hrightAt : ∀ᶠ p in nhds (0, w), Phi (g p) = p := by
      simpa [hPhiCenter] using hright
    have hnear : ∀ᶠ p in nhds w, Phi (g (0, p)) = (0, p) :=
      hpAnalytic.continuousAt.tendsto.eventually hrightAt
    have hFbranch : ∀ᶠ p in nhds w, F (p, tau p) = 0 := by
      filter_upwards [hnear] with p hp
      have hfst : F (g (0, p)) = 0 := by simpa [Phi] using congrArg Prod.fst hp
      have hsnd : (g (0, p)).1 = p := by simpa [Phi] using congrArg Prod.snd hp
      have hpair : (p, tau p) = g (0, p) := by
        apply Prod.ext
        · exact hsnd.symm
        · rfl
      rw [hpair]
      exact hfst
    have hDopen : IsOpen D := baseBoxC_isOpen_shift ωc ρc
    have hDnhds : D ∈ nhds w := hDopen.mem_nhds hw
    have hYstrict : ‖y‖ < 2 * C * ρc := by
      calc
        ‖y‖ = ‖Y w‖ := by rfl
        _ ≤ 2 * C * ‖argProfC w‖ := (hYspec hw).1
        _ < 2 * C * ρc := mul_lt_mul_of_pos_left hw.2 (by positivity)
    have hball : Metric.ball (0 : ℂ) (2 * C * ρc) ∈ nhds (tau w) := by
      rw [htauCenter]
      exact Metric.isOpen_ball.mem_nhds (by
        simpa [Metric.mem_ball, dist_zero_right] using hYstrict)
    have htauball : ∀ᶠ p in nhds w, ‖tau p‖ ≤ 2 * C * ρc := by
      have htend := htauAnalytic.continuousAt.tendsto.eventually hball
      filter_upwards [htend] with p hp
      exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hp)
    have hEqBranch : ∀ᶠ p in nhds w,
        Hfun p * (Complex.exp ((lam : ℂ) * tau p) - 1) + rest p * tau p =
          pot p - Hfun p := by
      filter_upwards [hFbranch] with p hp
      dsimp [F, Delta] at hp
      linear_combination hp
    have htauY : ∀ᶠ p in nhds w, tau p = Y p := by
      filter_upwards [hDnhds, htauball, hEqBranch] with p hpD hpball hpEq
      have hcomp := hYcompare hpD (tau p) hpball
      have hzero : ‖tau p - Y p‖ ≤ 0 := by
        simpa [hpEq, Hfun, Delta] using hcomp
      have heq : tau p - Y p = 0 := norm_le_zero_iff.mp hzero
      exact sub_eq_zero.mp heq
    have hshiftLocal : AnalyticAt ℂ shift w := by
      have hExpTau : AnalyticAt ℂ (fun p => Complex.exp (tau p)) w := htauAnalytic.cexp'
      have hevent : (fun p => Complex.exp (tau p)) =ᶠ[nhds w] shift := by
        filter_upwards [htauY] with p hp
        simp [shift, hp]
      exact AnalyticAt.congr hExpTau hevent
    exact hshiftLocal
  · intro w hw
    have hwB : w ∈ B := hDsub hw
    have hY := hYspec hw
    have hYsmall : ‖Y w‖ ≤ 1 := by
      have hYmax : ‖Y w‖ ≤ 2 * C * ρc := by
        calc
          ‖Y w‖ ≤ 2 * C * ‖argProfC w‖ := hY.1
          _ ≤ 2 * C * ρc := mul_le_mul_of_nonneg_left (le_of_lt hw.2) (by positivity)
      have hbound : 2 * C * ρc ≤ 1 := by
        calc
          2 * C * ρc ≤ 2 * C * (1 / (8 * C)) := mul_le_mul_of_nonneg_left hρc₁ (by positivity)
          _ ≤ 1 := by field_simp [ne_of_gt hC]; norm_num
      exact hYmax.trans hbound
    have hYmax : ‖Y w‖ ≤ 2 * C * ρc := by
      calc
        ‖Y w‖ ≤ 2 * C * ‖argProfC w‖ := hY.1
        _ ≤ 2 * C * ρc := mul_le_mul_of_nonneg_left (le_of_lt hw.2) (by positivity)
    have hYpi : ‖Y w‖ ≤ Real.pi / 2 := by
      calc
        ‖Y w‖ ≤ 2 * C * ρc := hYmax
        _ ≤ 2 * C * (Real.pi / (4 * C)) :=
          mul_le_mul_of_nonneg_left hρcPi (by positivity)
        _ = Real.pi / 2 := by field_simp [ne_of_gt hC]; ring
    have hlog : Complex.log (Complex.exp (Y w)) = Y w := by
      have him := (Complex.abs_im_le_norm (Y w)).trans hYpi
      rcases abs_le.mp him with ⟨hlo, hhi⟩
      have hπ : 0 < Real.pi := Real.pi_pos
      apply Complex.log_exp
      · linarith
      · linarith
    have hpow : Complex.exp (Y w) ^ ((lam : ℚ) : ℂ) =
        Complex.exp ((lam : ℂ) * Y w) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _) _, hlog]
      congr 1
      ring
    have hrel : pot w = pot (zeroProfC w) * Complex.exp ((lam : ℂ) * Y w) + rest w * Y w := by
      linear_combination -(hY.2.1)
    change pot w = pot (zeroProfC w) * (Complex.exp (Y w)) ^ ((lam : ℚ) : ℂ) +
      rest w * Complex.log (Complex.exp (Y w))
    rw [hpow, hlog]
    exact hrel
  · intro w hw
    have hY := hYspec hw
    have hYbound : ‖Y w‖ ≤ 2 * C * ‖argProfC w‖ := hY.1
    have hYsmall : ‖Y w‖ ≤ 1 := by
      have hYmax : ‖Y w‖ ≤ 2 * C * ρc := by
        calc
          ‖Y w‖ ≤ 2 * C * ‖argProfC w‖ := hYbound
          _ ≤ 2 * C * ρc := mul_le_mul_of_nonneg_left (le_of_lt hw.2) (by positivity)
      have hbound : 2 * C * ρc ≤ 1 := by
        calc
          2 * C * ρc ≤ 2 * C * (1 / (8 * C)) := mul_le_mul_of_nonneg_left hρc₁ (by positivity)
          _ ≤ 1 := by field_simp [ne_of_gt hC]; norm_num
      exact hYmax.trans hbound
    calc
      ‖shift w - 1‖ ≤ 2 * ‖Y w‖ := Complex.norm_exp_sub_one_le hYsmall
      _ ≤ 2 * (2 * C * ‖argProfC w‖) := mul_le_mul_of_nonneg_left hYbound (by norm_num)
      _ = Ks * ‖argProfC w‖ := by dsimp [Ks]; ring
  · intro x hx
    let w := complexify x
    have hw : w ∈ D := hx
    have hwB : w ∈ B := hDsub hw
    have hRealw := hreal x hwB
    let x0 : Space (k + r + 1) := mkArg (argOrd x) 0 (x (Fin.last _))
    have hzeroReal : zeroProfC (complexify x) = complexify x0 := by
      simpa [x0] using zeroProfC_complexify_shift x
    have hx0B : complexify x0 ∈ B := by
      rw [← hzeroReal]
      exact zeroProfC_mem hρb hwB
    have hHim : (pot (zeroProfC w)).im = 0 := by
      change (pot (zeroProfC (complexify x))).im = 0
      rw [hzeroReal]
      exact (hreal x0 hx0B).1
    have star_eq_of_im_zero {z : ℂ} (hz : z.im = 0) : star z = z := by
      apply Complex.ext
      · simp [Complex.star_def, Complex.conj_re]
      · simp [Complex.star_def, Complex.conj_im, hz]
    have hexpStar (z : ℂ) : star (Complex.exp z) = Complex.exp (star z) := by
      simpa only [Complex.star_def] using (Complex.exp_conj z).symm
    have hlamStar : star (lam : ℂ) = (lam : ℂ) := by simp
    have hYstar : star (Y w) = Y w := by
      have hPotStar : (starRingEnd ℂ) (pot w) = pot w := star_eq_of_im_zero hRealw.1
      have hHStar : (starRingEnd ℂ) (pot (zeroProfC w)) = pot (zeroProfC w) :=
        star_eq_of_im_zero hHim
      have hRestStar : (starRingEnd ℂ) (rest w) = rest w := star_eq_of_im_zero hRealw.2
      have hExpStarMap : (starRingEnd ℂ) (Complex.exp ((lam : ℂ) * Y w)) =
          Complex.exp ((lam : ℂ) * star (Y w)) := by
        calc
          _ = star (Complex.exp ((lam : ℂ) * Y w)) := rfl
          _ = Complex.exp (star ((lam : ℂ) * Y w)) := hexpStar _
          _ = Complex.exp ((lam : ℂ) * star (Y w)) := by congr 1; simp [hlamStar]
      have hbar : pot (zeroProfC w) * (Complex.exp ((lam : ℂ) * star (Y w)) - 1) +
          rest w * star (Y w) = pot w - pot (zeroProfC w) := by
        have h := congrArg (starRingEnd ℂ) (hYspec hw).2.1
        have h' : (starRingEnd ℂ) (pot (zeroProfC w)) *
            ((starRingEnd ℂ) (Complex.exp ((lam : ℂ) * Y w)) - 1) +
            (starRingEnd ℂ) (rest w) * (starRingEnd ℂ) (Y w) =
              (starRingEnd ℂ) (pot w) - (starRingEnd ℂ) (pot (zeroProfC w)) := by
          simpa only [map_add, map_mul, map_sub, map_one] using h
        have h'' := h'
        simp only [hHStar, hRestStar, hPotStar, hExpStarMap] at h''
        change pot (zeroProfC w) * (Complex.exp ((lam : ℂ) * star (Y w)) - 1) +
          rest w * star (Y w) = pot w - pot (zeroProfC w) at h''
        exact h''
      have hYbarBound : ‖star (Y w)‖ ≤ 2 * C * ρc := by
        calc
          ‖star (Y w)‖ = ‖Y w‖ := norm_star _
          _ ≤ 2 * C * ‖argProfC w‖ := hYspec hw |>.1
          _ ≤ 2 * C * ρc := mul_le_mul_of_nonneg_left (le_of_lt hw.2) (by positivity)
      exact (hYspec hw).2.2 (star (Y w)) hYbarBound hbar
    have hShiftStar : star (shift w) = shift w := by
      change star (Complex.exp (Y w)) = Complex.exp (Y w)
      rw [hexpStar, hYstar]
    change (shift w).im = 0
    exact Complex.conj_eq_iff_im.mp (by simpa only [Complex.star_def] using hShiftStar)

end Hilbert16.BoxKernels
