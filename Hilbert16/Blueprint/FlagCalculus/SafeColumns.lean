import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.CommonSafeColumns.Detuning
import Hilbert16.PackageProofs.SafeCollarWindows.ExceptionalBounds
import Hilbert16.PackageProofs.SafeCollarWindows.WindowBounds
/-!
# Simultaneous pole avoidance and exceptional collar windows

The same column is used for a finite collection of sweeps. Uniform far
control concerns the whole backstep range and includes the exceptional
windows at the preceding level.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Finite real sweeps with the curvature control used in the period-counting
argument. Source: 02-flags.tex:842–865. -/
structure SweepData (r : ℕ) where
  sweep : Fin r → PoleSweep
  smooth : ∀ a, ContDiff ℝ ⊤ (sweep a).realValue
  diverges : ∀ a, Tendsto (sweep a).realValue atTop atTop
  derivative_diverges : ∀ a, Tendsto (deriv (sweep a).realValue) atTop atTop
  curvature : ∀ a, ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in atTop,
    |deriv (deriv (sweep a).realValue) u / (deriv (sweep a).realValue u) ^ 2| ≤
      C / (sweep a).realValue u
  applicable : Fin r → Set ℂ
  shift : VanishingModulus
  complex_shift : ∀ a z, z ∈ applicable a → |((sweep a).value z).im| < 1 →
    |((sweep a).value z).re - (sweep a).realValue z.re| ≤ shift.value z.re

/-- Sweeps on a controlled family of actual angular geometries. All constants
are common over the anchors; the sweep lower bounds hold on the full range.
Source: 02-flags.tex:842–876. -/
structure ControlledSweeps {m k : ℕ} {F : FlagSignature m k}
    (P : ℕ → FreePath F) (r : ℕ) where
  geometry : ∀ q, AngularGeometry (P q)
  start : ℕ → ℝ
  starts_diverge : Tendsto start atTop atTop
  backstep : ℝ
  backstep_nonnegative : 0 ≤ backstep
  anchor_range : ∀ q, (P q).anchor - backstep ≤ start q
  path_start : ∀ q, (P q).start < start q
  room_start : ∀ q sign j, ((geometry q).room sign j).start < start q
  sweep : ℕ → Fin r → PoleSweep
  owner : Fin r → Fin m
  smooth : ∀ q a, ContDiff ℝ ⊤ (sweep q a).realValue
  constant : ℝ
  constant_positive : 0 < constant
  geometry_bound : ∀ q, (geometry q).constant ≤ constant
  polylogPower : ℕ
  bufferPower : ℕ
  polylog_bound : ∀ q, (geometry q).polylogPower ≤ polylogPower
  buffer_bound : ∀ q, (geometry q).bufferPower ≤ bufferPower
  geometry_error : VanishingModulus
  geometry_error_bound : ∀ q u, (geometry q).error.value u ≤ geometry_error.value u
  positive : ∀ q a u, start q ≤ u → 0 < (sweep q a).realValue u ∧
    0 < deriv (sweep q a).realValue u
  uniformly_far : ∀ R : ℝ, ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∀ a u, start q ≤ u →
    R ≤ (sweep q a).realValue u ∧ R ≤ deriv (sweep q a).realValue u
  curvature : ∀ q a u, start q ≤ u →
    |deriv (deriv (sweep q a).realValue) u / (deriv (sweep q a).realValue u) ^ 2| ≤
      constant / (sweep q a).realValue u
  slope : ∀ q a u, start q ≤ u → deriv (sweep q a).realValue u ≤
    constant * (P q).scale (owner a) u * (P q).rate (owner a) u
  period : Fin r → ℝ
  offset : Fin r → ℝ
  fixed_period : ∀ q a, (sweep q a).period = period a
  fixed_offset : ∀ q a, (sweep q a).offset = offset a
  shift : VanishingModulus
  complex_shift : ∀ q a sign z,
    z ∈ ((geometry q).room sign (owner a)).domain →
    |((sweep q a).value z).im| < 1 →
    |((sweep q a).value z).re - (sweep q a).realValue z.re| ≤ shift.value z.re

/-- One selected column, including the entering-collar windows at every
active exceptional owner. Source: 02-flags.tex:852–876. -/
structure CommonSafeColumn {m k r : ℕ} {F : FlagSignature m k}
    {P : ℕ → FreePath F} (S : ControlledSweeps P r)
    (q : ℕ) (δ C u : ℝ) : Prop where
  real_detuning : ∀ a, (S.sweep q a).Safe (2 * δ) (u : ℂ)
  angular : ∀ a sign z, z ∈ ((S.geometry q).room sign (S.owner a)).domain →
    z.re = u → (S.sweep q a).Safe δ z
  collar : ∀ a (h : 0 < (S.owner a).val),
    (P q).scale (S.owner a) u /
      Real.rpow ((P q).referenceLog (S.owner a) u) ((S.geometry q).sidePower + 3) <
      (P q).enteringExceptional (S.owner a) → ∀ sign z,
    z ∈ ((S.geometry q).room sign (S.owner a)).domain →
    z ∈ ((S.geometry q).room sign ⟨(S.owner a).val - 1, by omega⟩).collar →
    S.start q ≤ z.re →
    |(P q).referenceLog ⟨(S.owner a).val - 1, by omega⟩ z.re -
      (P q).referenceLog ⟨(S.owner a).val - 1, by omega⟩ u| ≤
        C * Real.log (2 + (P q).enteringExceptional (S.owner a)) →
    (S.sweep q a).Safe δ z

namespace Packages

/-- A single column avoids all finitely many real lattices, and its whole
applicable angular range remains uniformly separated from the poles.
Source: 02-flags.tex:842–865,879–899. -/
theorem flag_common_safe_columns {r : ℕ} (S : SweepData r)
    (length : ℝ) (hlength : 0 < length) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ U : ℝ, ∀ a : ℝ, U ≤ a →
      ∃ u ∈ Set.Icc a (a + length),
        (∀ b, (S.sweep b).Safe (2 * δ) (u : ℂ)) ∧
        ∀ b z, z ∈ S.applicable b → z.re = u → (S.sweep b).Safe δ z := by
  classical
  set δ := Hilbert16.PackageProofs.CommonSafeColumns.detuning (fun b => (S.sweep b).period)
  obtain ⟨hδ, hδ2, hδh⟩ := Hilbert16.PackageProofs.CommonSafeColumns.detuning_spec (fun b => (S.sweep b).period)
    (fun b => (S.sweep b).period_positive)
  refine ⟨δ, hδ, hδ2, ?_⟩
  choose C hC hCev using S.curvature
  set Cmax : ℝ := ∑ b, C b
  have hCmax : ∀ b, C b ≤ Cmax := fun b =>
    Finset.single_le_sum (f := C) (fun b _ => (hC b).le) (Finset.mem_univ b)
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun b _ => (hC b).le
  set X : ℝ := 1 + ∑ b, Cmax * (S.sweep b).period / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX0 : 0 < X := by
    have : 0 ≤ ∑ b, Cmax * (S.sweep b).period / Real.log 2 :=
      Finset.sum_nonneg fun b _ => div_nonneg (mul_nonneg hCmax0
        (S.sweep b).period_positive.le) hlog2.le
    linarith
  have hXh : ∀ b, Cmax * (S.sweep b).period ≤ X * Real.log 2 := by
    intro b
    have hb : Cmax * (S.sweep b).period / Real.log 2 ≤
        ∑ b, Cmax * (S.sweep b).period / Real.log 2 :=
      Finset.single_le_sum (f := fun b => Cmax * (S.sweep b).period / Real.log 2)
        (fun b _ => div_nonneg (mul_nonneg hCmax0 (S.sweep b).period_positive.le) hlog2.le)
        (Finset.mem_univ b)
    have : Cmax * (S.sweep b).period = Cmax * (S.sweep b).period / Real.log 2 * Real.log 2 := by
      field_simp
    rw [this]
    nlinarith
  set M : ℝ := 1 + 32 * ((r : ℝ) + 1) * δ / length
  have hM : 0 < M := by positivity
  have hMℓ : 32 * ((r : ℝ) + 1) * δ ≤ M * length := by
    have : M * length = length + 32 * ((r : ℝ) + 1) * δ := by
      simp only [M]; field_simp
    linarith
  have hev : ∀ᶠ u in atTop, (∀ b, X ≤ (S.sweep b).realValue u ∧
      M ≤ deriv (S.sweep b).realValue u ∧
      |deriv (deriv (S.sweep b).realValue) u / (deriv (S.sweep b).realValue u) ^ 2| ≤
        C b / (S.sweep b).realValue u) ∧ S.shift.value u ≤ δ := by
    refine Filter.Eventually.and ?_ ?_
    · rw [Filter.eventually_all]
      intro b
      exact ((S.diverges b).eventually_ge_atTop X).and
        (((S.derivative_diverges b).eventually_ge_atTop M).and (hCev b))
    · exact S.shift.tends_zero.eventually (ge_mem_nhds hδ)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp hev
  refine ⟨U, fun a ha => ?_⟩
  have hdiff := fun b => Hilbert16.PackageProofs.CommonSafeColumns.differentiable_and_deriv ((S.smooth b).of_le le_top)
  obtain ⟨u, hu, hsafe⟩ := Hilbert16.PackageProofs.CommonSafeColumns.exists_detuned_column (fun b => (S.sweep b).realValue)
    (fun b => (S.sweep b).offset) (fun b => (S.sweep b).period) (T := U) (X := X) (C := Cmax)
    hlength hδ hCmax0 hδh hM hMℓ hX0 hXh (fun b => (hdiff b).1) (fun b => (hdiff b).2)
    (fun b u hu => ⟨lt_of_lt_of_le hX0 ((hU u hu).1 b).1,
      lt_of_lt_of_le hM ((hU u hu).1 b).2.1⟩)
    (fun b u hu => ((hU u hu).1 b).1) (fun b u hu => ((hU u hu).1 b).2.1)
    (fun b u hu => by
      have h := ((hU u hu).1 b).2.2
      have hxpos : 0 < (S.sweep b).realValue u := lt_of_lt_of_le hX0 ((hU u hu).1 b).1
      exact h.trans (div_le_div_of_nonneg_right (hCmax b) hxpos.le))
    ha
  refine ⟨u, hu, fun b => Hilbert16.PackageProofs.CommonSafeColumns.safe_real_of_detuning _ (hsafe b), ?_⟩
  intro b z hz hre
  have hua : U ≤ u := ha.trans hu.1
  refine Hilbert16.PackageProofs.CommonSafeColumns.safe_of_real_detuning (S.sweep b) (η := δ) (by linarith) ?_ ?_
  · intro q
    rw [hre]
    have := hsafe b q
    linarith
  · intro him
    have := S.complex_shift b z hz him
    rw [hre] at this ⊢
    exact this.trans (hU u hua).2

/-- Uniform common columns retain their detuning throughout the active
exceptional collar windows, with the finite requested window constant.
Source: 02-flags.tex:842–917. -/
theorem flag_safe_collar_windows {m k r : ℕ} {F : FlagSignature m k}
    {P : ℕ → FreePath F} (S : ControlledSweeps P r)
    (length C : ℝ) (hlength : 0 < length) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ q₀ : ℕ, ∀ q, q₀ ≤ q →
      ∀ a : ℝ, S.start q ≤ a → ∃ u ∈ Set.Icc a (a + length),
        CommonSafeColumn S q δ C u := by
  have hper : ∀ b, 0 < S.period b := fun b => by
    rw [← S.fixed_period 0 b]; exact (S.sweep 0 b).period_positive
  set δ := Hilbert16.PackageProofs.CommonSafeColumns.detuning S.period
  obtain ⟨hδ, hδ2, hδh⟩ := Hilbert16.PackageProofs.CommonSafeColumns.detuning_spec S.period hper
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
      ((Hilbert16.PackageProofs.SafeCollarWindows.eventually_const_mul_pow_mul_exp_neg_le _ 1 one_pos _).and
        (Hilbert16.PackageProofs.SafeCollarWindows.eventually_const_mul_pow_mul_exp_neg_le _ (δ / 2) (by positivity) _)))
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp hDev
  set D₂ := max D₁ 1
  have hD₂ : 0 < D₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- the owning logarithm threshold
  have hFev : ∀ᶠ y : ℝ in atTop, y ^ 7 ≤ Real.exp (y / 2) := by
    have h := Hilbert16.PackageProofs.SafeCollarWindows.eventually_const_mul_pow_mul_exp_neg_le 1 ((1 : ℝ) / 2 ^ 7) (by positivity) 7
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
  have hdiff := fun b => Hilbert16.PackageProofs.CommonSafeColumns.differentiable_and_deriv ((S.smooth q b).of_le le_top)
  have hfar : ∀ b u, S.start q ≤ u → R ≤ (S.sweep q b).realValue u ∧
      R ≤ deriv (S.sweep q b).realValue u := fun b u hu => hqf b u hu
  obtain ⟨u, hu, hsafe⟩ := Hilbert16.PackageProofs.CommonSafeColumns.exists_detuned_column (fun b => (S.sweep q b).realValue)
    (fun b => (S.sweep q b).offset) (fun b => (S.sweep q b).period) (T := S.start q)
    (X := X) (C := G) hlength hδ hG.le
    (fun b => by rw [S.fixed_period q b]; exact hδh b) hM hMℓ hX0
    (fun b => by rw [S.fixed_period q b]; exact hXh b)
    (fun b => (hdiff b).1) (fun b => (hdiff b).2) (fun b u hu => S.positive q b u hu)
    (fun b u hu => ((le_max_left _ _).trans (le_max_left _ _)).trans (hfar b u hu).1)
    (fun b u hu => ((le_max_right _ _).trans (le_max_left _ _)).trans (hfar b u hu).2)
    (fun b u hu => S.curvature q b u hu) ha
  have hua : S.start q ≤ u := ha.trans hu.1
  refine ⟨u, hu, ⟨fun b => Hilbert16.PackageProofs.CommonSafeColumns.safe_real_of_detuning _ (hsafe b), ?_, ?_⟩⟩
  · -- the angular range at the column
    intro b sign z hz hre
    refine Hilbert16.PackageProofs.CommonSafeColumns.safe_of_real_detuning (S.sweep q b) (η := δ) (by linarith) ?_ ?_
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
    have hfF₀ : F₀ ≤ f := Hilbert16.PackageProofs.SafeCollarWindows.owner_large_of_speed (P := Q) hG hf1
      (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)) (hfar b u hua).2 hslope_u hΛf
    have hK : geo.sidePower + 3 ≤ 7 := by linarith [geo.sidePower_upper]
    have hactive' : Real.exp f / Real.rpow f (geo.sidePower + 3) < D := by
      simpa only [FreePath.scale] using hactive
    obtain ⟨hDf, hfu, hf2D⟩ := Hilbert16.PackageProofs.SafeCollarWindows.exceptional_controls_owner hf1.le hfF₀ hF₀7 hK hactive'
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
    have hrefj := Hilbert16.PackageProofs.CommonSafeColumns.differentiable_and_deriv ((P q).referenceLog_smooth j)
    have hrefp := Hilbert16.PackageProofs.CommonSafeColumns.differentiable_and_deriv ((P q).referenceLog_smooth p)
    have hmove := Hilbert16.PackageProofs.SafeCollarWindows.collar_sweep_change (x := (S.sweep q b).realValue)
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
    refine Hilbert16.PackageProofs.CommonSafeColumns.safe_of_real_detuning (S.sweep q b) (η := δ / 2) (by linarith) ?_ ?_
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

end Packages

#print axioms Packages.flag_common_safe_columns
#print axioms Packages.flag_safe_collar_windows

end Hilbert16.Blueprint
