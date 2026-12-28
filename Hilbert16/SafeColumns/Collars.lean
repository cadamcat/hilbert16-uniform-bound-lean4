import Hilbert16.Blueprint.FlagCalculus.SafeColumns
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.SafeColumns.CollarWindow
import Hilbert16.SafeColumns.Columns
/-!
# Safe columns on exceptional collar windows

Uniform common columns keep their detuning on every active exceptional
collar window. At an active column `D_p > Z_j / f_j^{K+3}` forces
`f_j = O(log D_p)`, so the owning sweep speed is polynomial in `D_p`, while
the window has width `O(e^{-D_p} log(2 + D_p))`.
Source: 02-flags.tex:842–917.
-/

noncomputable section

namespace Hilbert16.SafeColumns

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- An active exceptional constant controls the owning logarithm. -/
theorem exceptional_controls_owner {f D K F₀ : ℝ} (hf1 : 1 ≤ f) (hF₀ : F₀ ≤ f)
    (hF₀7 : ∀ y, F₀ ≤ y → y ^ 7 ≤ Real.exp (y / 2)) (hK : K + 3 ≤ 7)
    (hD : Real.exp f / Real.rpow f (K + 3) < D) :
    Real.exp (f / 2) < D ∧ Real.exp f ≤ D ^ 2 ∧ f ≤ 2 * D := by
  have hrpos : 0 < Real.rpow f (K + 3) := Real.rpow_pos_of_pos (by linarith) _
  have hr7 : Real.rpow f (K + 3) ≤ f ^ 7 := by
    have := Real.rpow_le_rpow_of_exponent_le hf1 hK
    simpa [Real.rpow_natCast] using this
  have hDpos : 0 < D := lt_of_le_of_lt (div_nonneg (Real.exp_pos f).le hrpos.le) hD
  have h1 : Real.exp f < D * Real.exp (f / 2) := by
    rw [div_lt_iff₀ hrpos] at hD
    calc Real.exp f < D * Real.rpow f (K + 3) := hD
      _ ≤ D * f ^ 7 := mul_le_mul_of_nonneg_left hr7 hDpos.le
      _ ≤ D * Real.exp (f / 2) := mul_le_mul_of_nonneg_left (hF₀7 f hF₀) hDpos.le
  have hsplit : Real.exp f = Real.exp (f / 2) * Real.exp (f / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (f / 2) < D := by
    rw [hsplit] at h1
    exact lt_of_mul_lt_mul_right h1 (Real.exp_pos _).le
  refine ⟨h2, ?_, ?_⟩
  · rw [hsplit, sq]
    exact mul_le_mul h2.le h2.le (Real.exp_pos _).le hDpos.le
  · have h3 : f / 2 < Real.log D := by
      rw [Real.lt_log_iff_exp_lt hDpos]; exact h2
    have h4 := Real.log_le_sub_one_of_pos hDpos
    linarith

/-- A fast owning sweep forces a large owning logarithm. -/
theorem owner_large_of_speed {f Λ v G R F₀ : ℝ} {P : ℕ} (hG : 0 < G) (hf1 : 1 < f)
    (hR : G ^ 2 * Real.exp F₀ * F₀ ^ (P + 1) < R) (hv : R ≤ v)
    (hslope : v ≤ G * Real.exp f * Λ)
    (hΛ : Λ ≤ G * f * (1 + Real.log f) ^ P) : F₀ ≤ f := by
  by_contra hlt
  rw [not_le] at hlt
  have hlog : 1 + Real.log f ≤ f := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < f); linarith
  have hlog0 : 0 ≤ 1 + Real.log f := by
    have := Real.log_nonneg hf1.le; linarith
  have hΛ' : Λ ≤ G * f ^ (P + 1) := by
    calc Λ ≤ G * f * (1 + Real.log f) ^ P := hΛ
      _ ≤ G * f * f ^ P := by gcongr
      _ = G * f ^ (P + 1) := by ring
  have hpow : f ^ (P + 1) ≤ F₀ ^ (P + 1) := pow_le_pow_left₀ (by linarith) hlt.le _
  have hexp : Real.exp f ≤ Real.exp F₀ := Real.exp_le_exp.mpr hlt.le
  have : v ≤ G ^ 2 * Real.exp F₀ * F₀ ^ (P + 1) := by
    calc v ≤ G * Real.exp f * Λ := hslope
      _ ≤ G * Real.exp f * (G * f ^ (P + 1)) := by gcongr
      _ = G ^ 2 * Real.exp f * f ^ (P + 1) := by ring
      _ ≤ G ^ 2 * Real.exp F₀ * F₀ ^ (P + 1) := by gcongr
  linarith

/-- Polynomial times `e^{-D}` becomes arbitrarily small. -/
theorem eventually_const_mul_pow_mul_exp_neg_le (K ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ D in atTop, K * (D ^ n * Real.exp (-D)) ≤ ε := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul K
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds hε)

end Hilbert16.SafeColumns

namespace Hilbert16.Blueprint.Packages

open Set Filter
open scoped Topology
open Hilbert16.SafeColumns

/-- Uniform common columns retain their detuning throughout the active
exceptional collar windows, with the finite requested window constant.
Source: 02-flags.tex:842–917. -/
theorem flag_safe_collar_windows_proof {m k r : ℕ} {F : FlagSignature m k}
    {P : ℕ → FreePath F} (S : ControlledSweeps P r)
    (length C : ℝ) (hlength : 0 < length) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ q₀ : ℕ, ∀ q, q₀ ≤ q →
      ∀ a : ℝ, S.start q ≤ a → ∃ u ∈ Set.Icc a (a + length),
        CommonSafeColumn S q δ C u := by
  have hper : ∀ b, 0 < S.period b := fun b => by
    rw [← S.fixed_period 0 b]; exact (S.sweep 0 b).period_positive
  set δ := detuning S.period
  obtain ⟨hδ, hδ2, hδh⟩ := detuning_spec S.period hper
  refine ⟨δ, hδ, hδ2, ?_⟩
  set G := S.constant with hGdef
  have hG : 0 < G := S.constant_positive
  set Q := S.polylogPower with hQdef
  set B := S.backstep with hBdef
  -- the exceptional threshold
  have hDev : ∀ᶠ D in atTop, 1 ≤ D ∧ G < D ∧
      (4 * G ^ 2 * C * Real.exp B * 2 ^ (Q + 1)) * (D ^ (Q + 2) * Real.exp (-D)) ≤ 1 ∧
      (4 * G ^ 3 * Real.exp 1 * C * Real.exp B * 2 ^ (Q + 1)) *
        (D ^ (Q + 4) * Real.exp (-D)) ≤ δ / 2 :=
    (eventually_ge_atTop 1).and ((eventually_gt_atTop G).and
      ((eventually_const_mul_pow_mul_exp_neg_le _ 1 one_pos _).and
        (eventually_const_mul_pow_mul_exp_neg_le _ (δ / 2) (by positivity) _)))
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp hDev
  set D₂ := max D₁ 1
  have hD₂ : 0 < D₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- the owning logarithm threshold
  have hFev : ∀ᶠ y : ℝ in atTop, y ^ 7 ≤ Real.exp (y / 2) := by
    have h := eventually_const_mul_pow_mul_exp_neg_le 1 ((1 : ℝ) / 2 ^ 7) (by positivity) 7
    have h2 := (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num)).eventually h
    filter_upwards [h2] with y hy
    simp only [id, one_mul] at hy
    have hE : 0 < Real.exp (y / 2) := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hE] at hy
    have e : y ^ 7 = 2 ^ 7 * (y / 2) ^ 7 := by ring
    rw [e]
    calc 2 ^ 7 * (y / 2) ^ 7 ≤ 2 ^ 7 * (1 / 2 ^ 7 * Real.exp (y / 2)) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ = Real.exp (y / 2) := by field_simp
  obtain ⟨F₁, hF₁⟩ := eventually_atTop.mp hFev
  set F₀ := max (max F₁ 1) (2 * Real.log D₂)
  have hF₀1 : 1 ≤ F₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hF₀7 : ∀ y, F₀ ≤ y → y ^ 7 ≤ Real.exp (y / 2) := fun y hy =>
    hF₁ y ((le_max_left _ _).trans ((le_max_left _ _).trans hy))
  have hF₀D : D₂ ≤ Real.exp (F₀ / 2) := by
    calc D₂ = Real.exp (Real.log D₂) := (Real.exp_log hD₂).symm
      _ ≤ Real.exp (F₀ / 2) := by
        apply Real.exp_le_exp.mpr
        have := le_max_right (max F₁ 1) (2 * Real.log D₂)
        linarith
  -- the real column thresholds
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set X : ℝ := 1 + G * (∑ b, S.period b) / Real.log 2
  have hsum : ∀ b, S.period b ≤ ∑ b, S.period b := fun b =>
    Finset.single_le_sum (f := S.period) (fun b _ => (hper b).le) (Finset.mem_univ b)
  have hX0 : 0 < X := by
    have : 0 ≤ G * (∑ b, S.period b) / Real.log 2 :=
      div_nonneg (mul_nonneg hG.le (Finset.sum_nonneg fun b _ => (hper b).le)) hlog2.le
    linarith
  have hXh : ∀ b, G * S.period b ≤ X * Real.log 2 := by
    intro b
    have e : X * Real.log 2 = Real.log 2 + G * ∑ b, S.period b := by
      simp only [X]; field_simp
    rw [e]
    nlinarith [hsum b]
  set M : ℝ := 1 + 32 * ((r : ℝ) + 1) * δ / length
  have hM : 0 < M := by positivity
  have hMℓ : 32 * ((r : ℝ) + 1) * δ ≤ M * length := by
    have : M * length = length + 32 * ((r : ℝ) + 1) * δ := by
      simp only [M]; field_simp
    linarith
  set R : ℝ := max (max X M) (G ^ 2 * Real.exp F₀ * F₀ ^ (Q + 1) + 1)
  obtain ⟨q₁, hq₁⟩ := S.uniformly_far R
  have hUev : ∀ᶠ u in atTop, S.shift.value u ≤ δ / 2 ∧ S.geometry_error.value u ≤ 1 :=
    (S.shift.tends_zero.eventually (ge_mem_nhds (by positivity))).and
      (S.geometry_error.tends_zero.eventually (ge_mem_nhds one_pos))
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp hUev
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.mp (S.starts_diverge.eventually_ge_atTop U₁)
  refine ⟨max q₁ q₂, fun q hq a ha => ?_⟩
  have hqf := hq₁ q ((le_max_left _ _).trans hq)
  have hqU : U₁ ≤ S.start q := hq₂ q ((le_max_right _ _).trans hq)
  have hdiff := fun b => differentiable_and_deriv ((S.smooth q b).of_le le_top)
  have hfar : ∀ b u, S.start q ≤ u → R ≤ (S.sweep q b).realValue u ∧
      R ≤ deriv (S.sweep q b).realValue u := fun b u hu => hqf b u hu
  obtain ⟨u, hu, hsafe⟩ := exists_detuned_column (fun b => (S.sweep q b).realValue)
    (fun b => (S.sweep q b).offset) (fun b => (S.sweep q b).period) (T := S.start q)
    (X := X) (C := G) hlength hδ hG.le
    (fun b => by rw [S.fixed_period q b]; exact hδh b) hM hMℓ hX0
    (fun b => by rw [S.fixed_period q b]; exact hXh b)
    (fun b => (hdiff b).1) (fun b => (hdiff b).2) (fun b u hu => S.positive q b u hu)
    (fun b u hu => ((le_max_left _ _).trans (le_max_left _ _)).trans (hfar b u hu).1)
    (fun b u hu => ((le_max_right _ _).trans (le_max_left _ _)).trans (hfar b u hu).2)
    (fun b u hu => S.curvature q b u hu) ha
  have hua : S.start q ≤ u := ha.trans hu.1
  refine ⟨u, hu, ⟨fun b => safe_real_of_detuning _ (hsafe b), ?_, ?_⟩⟩
  · -- the angular range at the column
    intro b sign z hz hre
    refine safe_of_real_detuning (S.sweep q b) (η := δ) (by linarith) ?_ ?_
    · intro k; rw [hre]; have := hsafe b k; linarith
    · intro him
      have h1 := S.complex_shift q b sign z hz him
      rw [hre] at h1 ⊢
      have := (hU₁ u (hqU.trans hua)).1
      linarith
  · -- the collar windows
    intro b hb hactive sign z hz _ hstart hwin
    set j := S.owner b with hj
    set p : Fin m := ⟨j.val - 1, by omega⟩ with hp
    set D := (P q).enteringExceptional j with hDdef
    set geo := S.geometry q
    set f := (P q).referenceLog j u with hfdef
    have hroom : ∀ s, S.start q ≤ s → (geo.room true j).start < s := fun s hs =>
      lt_of_lt_of_le (S.room_start q true j) hs
    have hreal := geo.real_rate_bounds true j j u (hroom u hua)
    have hf1 : 1 < f := geo.reference_positive true j j u (hroom u hua)
    have hpolylog : (1 + Real.log f) ^ geo.polylogPower ≤ (1 + Real.log f) ^ Q :=
      pow_le_pow_right₀ (by have := Real.log_nonneg hf1.le; linarith) (S.polylog_bound q)
    have hΛf : (P q).rate j u ≤ G * f * (1 + Real.log f) ^ Q := by
      have hlog0 : 0 ≤ 1 + Real.log f := by have := Real.log_nonneg hf1.le; linarith
      calc (P q).rate j u ≤ geo.constant * f * (1 + Real.log f) ^ geo.polylogPower := hreal.2
        _ ≤ G * f * (1 + Real.log f) ^ Q := by
          gcongr
          · exact S.geometry_bound q
    have hslope_u : deriv (S.sweep q b).realValue u ≤
        G * Real.exp f * (P q).rate j u := by
      simpa only [FreePath.scale] using S.slope q b u hua
    have hfF₀ : F₀ ≤ f := owner_large_of_speed (P := Q) hG hf1
      (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)) (hfar b u hua).2 hslope_u hΛf
    have hK : geo.sidePower + 3 ≤ 7 := by linarith [geo.sidePower_upper]
    have hactive' : Real.exp f / Real.rpow f (geo.sidePower + 3) < D := by
      simpa only [FreePath.scale] using hactive
    obtain ⟨hDf, hfu, hf2D⟩ := exceptional_controls_owner hf1.le hfF₀ hF₀7 hK hactive'
    have hDD₂ : D₂ ≤ D := hF₀D.trans (le_of_lt (lt_of_le_of_lt
      (Real.exp_le_exp.mpr (by linarith)) hDf))
    have hD := hD₁ D ((le_max_left _ _).trans hDD₂)
    have hD1 : 1 ≤ D := hD.1
    have hΛu : (P q).rate j u ≤ G * (2 * D) ^ (Q + 1) := by
      have hlog : 1 + Real.log f ≤ f := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < f); linarith
      have hlog0 : 0 ≤ 1 + Real.log f := by have := Real.log_nonneg hf1.le; linarith
      calc (P q).rate j u ≤ G * f * (1 + Real.log f) ^ Q := hΛf
        _ ≤ G * f * f ^ Q := by gcongr
        _ = G * f ^ (Q + 1) := by ring
        _ ≤ G * (2 * D) ^ (Q + 1) := by gcongr
    -- the sweep moves by at most δ / 2 on the window
    have hrefj := differentiable_and_deriv ((P q).referenceLog_smooth j)
    have hrefp := differentiable_and_deriv ((P q).referenceLog_smooth p)
    have hmove := collar_sweep_change (x := (S.sweep q b).realValue)
      (Fj := (P q).referenceLog j) (Fp := (P q).referenceLog p) (s0 := S.start q)
      (G := G) (B := B) (Cw := C) (D := D) (u := u) (t := z.re) (P := Q)
      (hdiff b).1 hrefj.1 hrefj.2 hrefp.1 hG hC.le hD1
      (fun s hs => by simpa only [FreePath.scale, FreePath.rate] using S.slope q b s hs)
      (fun s hs => (S.positive q b s hs).2)
      (fun s hs => geo.rates_positive true j s (hroom s hs))
      (fun s hs => by
        have h1 := geo.second_rate_small true j j s (hroom s hs)
        have h2 := (S.geometry_error_bound q s).trans (hU₁ s (hqU.trans hs)).2
        have h3 : 0 ≤ ((P q).rate j s) ^ 2 := sq_nonneg _
        have h4 : geo.error.value s * ((P q).rate j s) ^ 2 ≤ ((P q).rate j s) ^ 2 := by
          have := geo.error.nonnegative s
          nlinarith
        exact h1.trans h4)
      (fun s hs => by
        have hgc : geo.constant < D := lt_of_le_of_lt (S.geometry_bound q) hD.2.1
        have h1 := geo.exceptional_large_speed true j hb s (hroom s hs) hgc
        have hgpos := geo.constant_positive
        have hexp : Real.exp (-B) ≤ Real.exp (s - (P q).anchor) := by
          apply Real.exp_le_exp.mpr
          have := S.anchor_range q
          linarith
        calc Real.exp D * Real.exp (-B) / G
            ≤ Real.exp D * Real.exp (s - (P q).anchor) / geo.constant := by
              apply div_le_div₀ (by positivity) (by gcongr) hgpos (S.geometry_bound q)
          _ ≤ (P q).rate p s := h1)
      hua hstart (by simpa only [FreePath.scale] using hfu) hΛu hwin
      (by
        have := hD.2.2.1
        calc 2 * (G * (2 * D) ^ (Q + 1)) * (2 * C * G * Real.exp B * D * Real.exp (-D))
            = (4 * G ^ 2 * C * Real.exp B * 2 ^ (Q + 1)) * (D ^ (Q + 2) * Real.exp (-D)) := by
              ring
          _ ≤ 1 := this)
    have hmove' : |(S.sweep q b).realValue z.re - (S.sweep q b).realValue u| ≤ δ / 2 := by
      refine hmove.trans ?_
      have := hD.2.2.2
      calc G * (Real.exp 1 * D ^ 2) * (2 * (G * (2 * D) ^ (Q + 1))) *
            (2 * C * G * Real.exp B * D * Real.exp (-D))
          = (4 * G ^ 3 * Real.exp 1 * C * Real.exp B * 2 ^ (Q + 1)) *
              (D ^ (Q + 4) * Real.exp (-D)) := by ring
        _ ≤ δ / 2 := this
    refine safe_of_real_detuning (S.sweep q b) (η := δ / 2) (by linarith) ?_ ?_
    · intro k
      have h1 := hsafe b k
      have h2 := abs_sub_le ((S.sweep q b).realValue u) ((S.sweep q b).realValue z.re)
        ((S.sweep q b).offset + (S.sweep q b).period * k)
      have e : |(S.sweep q b).realValue u - (S.sweep q b).realValue z.re| =
          |(S.sweep q b).realValue z.re - (S.sweep q b).realValue u| := abs_sub_comm _ _
      linarith
    · intro him
      have h1 := S.complex_shift q b sign z hz him
      exact h1.trans (hU₁ z.re (hqU.trans hstart)).1

end Hilbert16.Blueprint.Packages

#print axioms Hilbert16.Blueprint.Packages.flag_safe_collar_windows_proof
