import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.Pending.HolomorphicLipschitz
/-! # Factors rescaled by the distance from a simple root

Let a bounded analytic factor vanish on the graph of a holomorphic root of
its ordinary arguments at zero profile. Measuring the state from that root
and the profiles on a fixed scale `σ`, and dividing by `σ`, gives a factor on a
ball of fixed radius whose bound does not depend on `σ`.
Source: 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Metric Hilbert16.Blueprint

/-- Factor arguments from ordinary arguments, profiles and the state. -/
def factorArgs {k n : ℕ} (β : ComplexSpace k) (Y : ComplexSpace n) (z : ℂ) :
    ComplexSpace (k + n + 1) :=
  Fin.append (Fin.append β Y) (fun _ : Fin 1 => z)

/-- The ordinary block of factor arguments. -/
def argsBase {k n : ℕ} (u : ComplexSpace (k + n + 1)) : ComplexSpace k :=
  fun i => u (Fin.castAdd 1 (Fin.castAdd n i))

/-- The profile block of factor arguments. -/
def argsProfile {k n : ℕ} (u : ComplexSpace (k + n + 1)) : ComplexSpace n :=
  fun j => u (Fin.castAdd 1 (Fin.natAdd k j))

/-- The state of factor arguments. -/
def argsState {k n : ℕ} (u : ComplexSpace (k + n + 1)) : ℂ := u (Fin.last (k + n))

theorem factorArgs_split {k n : ℕ} (u : ComplexSpace (k + n + 1)) :
    factorArgs (argsBase u) (argsProfile u) (argsState u) = u := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [factorArgs, argsBase, Fin.append_left]
    · simp [factorArgs, argsProfile, Fin.append_left, Fin.append_right]
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp only [factorArgs, Fin.append_right, argsState]
    rfl

theorem norm_factorArgs_le {k n : ℕ} (β : ComplexSpace k) (Y : ComplexSpace n) (z : ℂ)
    {M : ℝ} (hβ : ‖β‖ ≤ M) (hY : ‖Y‖ ≤ M) (hz : ‖z‖ ≤ M) :
    ‖factorArgs β Y z‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg z).trans hz
  refine (pi_norm_le_iff_of_nonneg hM).2 fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa [factorArgs, Fin.append_left] using (norm_le_pi_norm β i).trans hβ
    · simpa [factorArgs, Fin.append_left, Fin.append_right] using
        (norm_le_pi_norm Y j).trans hY
  · simpa [factorArgs, Fin.append_right] using hz

theorem norm_factorArgs_lt {k n : ℕ} (β : ComplexSpace k) (Y : ComplexSpace n) (z : ℂ)
    {M : ℝ} (hM : 0 < M) (hβ : ‖β‖ < M) (hY : ‖Y‖ < M) (hz : ‖z‖ < M) :
    ‖factorArgs β Y z‖ < M := by
  refine (pi_norm_lt_iff hM).2 fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa [factorArgs, Fin.append_left] using (norm_le_pi_norm β i).trans_lt hβ
    · simpa [factorArgs, Fin.append_left, Fin.append_right] using
        (norm_le_pi_norm Y j).trans_lt hY
  · simpa [factorArgs, Fin.append_right] using hz

theorem complexify_factorArgs {k n : ℕ} (β : Space k) (Y : Space n) (z : ℝ) :
    complexify (Fin.append (Fin.append β Y) (fun _ : Fin 1 => z)) =
      factorArgs (complexify β) (complexify Y) (z : ℂ) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [factorArgs, complexify, Fin.append_left]
    · simp [factorArgs, complexify, Fin.append_left, Fin.append_right]
  · simp [factorArgs, complexify, Fin.append_right]

theorem factorArgs_sub {k n : ℕ} (β β' : ComplexSpace k) (Y Y' : ComplexSpace n) (z z' : ℂ) :
    factorArgs β Y z - factorArgs β' Y' z' = factorArgs (β - β') (Y - Y') (z - z') := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [factorArgs, Fin.append_left]
    · simp [factorArgs, Fin.append_left, Fin.append_right]
  · simp [factorArgs, Fin.append_right]

theorem argsBase_mem_ball {k n : ℕ} {u c : ComplexSpace (k + n + 1)} {r : ℝ}
    (hu : u ∈ ball c r) : argsBase u ∈ ball (argsBase c) r := by
  have hr : 0 < r := pos_of_mem_ball hu
  rw [mem_ball, dist_pi_lt_iff hr]
  intro i
  exact (dist_le_pi_dist u c _).trans_lt hu

theorem argsProfile_mem_ball {k n : ℕ} {u c : ComplexSpace (k + n + 1)} {r : ℝ}
    (hu : u ∈ ball c r) : argsProfile u ∈ ball (argsProfile c) r := by
  have hr : 0 < r := pos_of_mem_ball hu
  rw [mem_ball, dist_pi_lt_iff hr]
  intro j
  exact (dist_le_pi_dist u c _).trans_lt hu

theorem argsState_mem_ball {k n : ℕ} {u c : ComplexSpace (k + n + 1)} {r : ℝ}
    (hu : u ∈ ball c r) : argsState u ∈ ball (argsState c) r :=
  (dist_le_pi_dist u c _).trans_lt hu


@[simp] theorem argsBase_factorArgs {k n : ℕ} (β : ComplexSpace k) (Y : ComplexSpace n) (z : ℂ) :
    argsBase (factorArgs β Y z) = β := by
  funext i
  simp [argsBase, factorArgs, Fin.append_left]

@[simp] theorem argsProfile_factorArgs {k n : ℕ} (β : ComplexSpace k) (Y : ComplexSpace n)
    (z : ℂ) : argsProfile (factorArgs β Y z) = Y := by
  funext j
  simp [argsProfile, factorArgs, Fin.append_left, Fin.append_right]

@[simp] theorem argsState_factorArgs {k n : ℕ} (β : ComplexSpace k) (Y : ComplexSpace n)
    (z : ℂ) : argsState (factorArgs β Y z) = z := by
  have h : Fin.last (k + n) = Fin.natAdd (k + n) (0 : Fin 1) := Fin.ext (by simp)
  simp only [argsState, factorArgs, h, Fin.append_right]

/-- The argument map of the rescaled factor. -/
def shellArgs {k n : ℕ} (R0 : ComplexSpace k → ℂ) (σ : ℝ) (u : ComplexSpace (k + n + 1)) :
    ComplexSpace (k + n + 1) :=
  factorArgs (argsBase u) ((σ : ℂ) • argsProfile u) (R0 (argsBase u) + σ * argsState u)

/-- The value of the rescaled factor. -/
def shellValue {k n : ℕ} (F : BoundedAnalyticField (k + n + 1)) (R0 : ComplexSpace k → ℂ)
    (σ : ℝ) (u : ComplexSpace (k + n + 1)) : ℂ :=
  F.value (shellArgs R0 σ u) / σ

/-- On the rescaled domain the argument map stays within `σ (W + 2 r)` of the
zero-profile root point. -/
theorem shellArgs_near {k n : ℕ} {R0 : ComplexSpace k → ℂ} {c₀ : ComplexSpace k}
    {r σ W : ℝ} (hσ : 0 < σ) {w0 : ℝ} (hw0 : |w0| ≤ W) {u : ComplexSpace (k + n + 1)}
    (hu : u ∈ ball (factorArgs c₀ 0 (w0 : ℂ)) (2 * r)) :
    ‖shellArgs R0 σ u - factorArgs (argsBase u) (0 : ComplexSpace n) (R0 (argsBase u))‖ ≤
      σ * (W + 2 * r) := by
  have hr : 0 < r := by have := pos_of_mem_ball hu; linarith
  have hW : 0 ≤ W := (abs_nonneg _).trans hw0
  have hp := argsProfile_mem_ball hu
  have hs := argsState_mem_ball hu
  simp only [argsProfile_factorArgs, argsState_factorArgs, mem_ball, dist_zero_right] at hp hs
  rw [shellArgs, factorArgs_sub, sub_self, sub_zero]
  have hσ0 : (0 : ℝ) ≤ σ := hσ.le
  refine norm_factorArgs_le _ _ _ ?_ ?_ ?_
  · rw [norm_zero]; positivity
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ0]
    exact mul_le_mul_of_nonneg_left (by linarith) hσ0
  · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ0]
    refine mul_le_mul_of_nonneg_left ?_ hσ0
    have h1 : ‖argsState u‖ ≤ ‖argsState u - (w0 : ℂ)‖ + ‖(w0 : ℂ)‖ := norm_le_norm_sub_add _ _
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    rw [dist_eq_norm] at hs
    linarith


theorem argsBase_analytic {k n : ℕ} (u : ComplexSpace (k + n + 1)) :
    AnalyticAt ℂ (@argsBase k n) u :=
  AnalyticAt.pi fun i => (ContinuousLinearMap.proj (R := ℂ) _).analyticAt u

theorem shellArgs_analytic {k n : ℕ} {R0 : ComplexSpace k → ℂ} (σ : ℝ)
    {u : ComplexSpace (k + n + 1)} (hR0 : AnalyticAt ℂ R0 (argsBase u)) :
    AnalyticAt ℂ (shellArgs (n := n) R0 σ) u := by
  have hproj (i : Fin (k + n + 1)) :
      AnalyticAt ℂ (fun v : ComplexSpace (k + n + 1) => v i) u :=
    (ContinuousLinearMap.proj (R := ℂ) i).analyticAt u
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa [shellArgs, factorArgs, argsBase, Fin.append_left] using hproj _
    · have h : AnalyticAt ℂ (fun v : ComplexSpace (k + n + 1) =>
          (σ : ℂ) * v (Fin.castAdd 1 (Fin.natAdd k j))) u :=
        analyticAt_const.mul (hproj _)
      simpa [shellArgs, factorArgs, argsProfile, Fin.append_left, Fin.append_right] using h
  · have h : AnalyticAt ℂ (fun v : ComplexSpace (k + n + 1) =>
        R0 (argsBase v) + (σ : ℂ) * v (Fin.last (k + n))) u :=
      (hR0.comp (argsBase_analytic u)).add (analyticAt_const.mul (hproj _))
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simpa [shellArgs, factorArgs, argsState, Fin.append_right] using h

/-- The rescaled factor, on the ball of radius `2 r` about the zero-profile
arguments at state `w0`. Its bound does not depend on `σ`. -/
def rescaledRootField {k n : ℕ} (F : BoundedAnalyticField (k + n + 1))
    (C : ComplexSpace (k + n + 1)) {Rad : ℝ} (hRad : 0 < Rad)
    (hroom : ball C (2 * Rad) ⊆ F.domain) (R0 : ComplexSpace k → ℂ) (c₀ : ComplexSpace k)
    {r : ℝ} (hr : 0 < r) (hR0an : AnalyticOnNhd ℂ R0 (ball c₀ (2 * r)))
    (hR0room : ∀ β ∈ ball c₀ (2 * r), factorArgs β (0 : ComplexSpace n) (R0 β) ∈
      ball C (3 / 2 * Rad))
    (hR0zero : ∀ β ∈ ball c₀ (2 * r), F.value (factorArgs β (0 : ComplexSpace n) (R0 β)) = 0)
    (hR0real : ∀ β : Space k, complexify β ∈ ball c₀ (2 * r) → (R0 (complexify β)).im = 0)
    {σ W : ℝ} (hσ : 0 < σ) (w0 : ℝ) (hw0 : |w0| ≤ W) (hsmall : σ * (W + 2 * r) ≤ Rad / 8) :
    BoundedAnalyticField (k + n + 1) where
  domain := ball (factorArgs c₀ 0 (w0 : ℂ)) (2 * r)
  domain_open := isOpen_ball
  value := shellValue F R0 σ
  analytic := by
    intro u hu
    have hb : argsBase u ∈ ball c₀ (2 * r) := by
      simpa using argsBase_mem_ball hu
    have hq := hR0room _ hb
    have hnear := shellArgs_near (n := n) (R0 := R0) hσ hw0 hu
    have hv : shellArgs R0 σ u ∈ F.domain := by
      apply hroom
      rw [mem_ball] at hq ⊢
      rw [dist_eq_norm] at hq ⊢
      have := norm_sub_le_norm_sub_add_norm_sub (shellArgs R0 σ u)
        (factorArgs (argsBase u) (0 : ComplexSpace n) (R0 (argsBase u))) C
      linarith
    exact ((F.analytic _ hv).comp (shellArgs_analytic σ (hR0an _ hb))).div_const
  bound := 8 * F.bound / Rad * (W + 2 * r)
  bound_positive := by
    have hW : 0 ≤ W := (abs_nonneg _).trans hw0
    have := F.bound_positive
    positivity
  bounded := by
    intro u hu
    have hb : argsBase u ∈ ball c₀ (2 * r) := by
      simpa using argsBase_mem_ball hu
    set q := factorArgs (argsBase u) (0 : ComplexSpace n) (R0 (argsBase u))
    have hq := hR0room _ hb
    have hnear := shellArgs_near (n := n) (R0 := R0) hσ hw0 hu
    have hball : ball q (Rad / 2) ⊆ F.domain := by
      refine (ball_subset_ball' ?_).trans hroom
      rw [mem_ball] at hq
      linarith
    have hlip := norm_sub_le_of_bounded_holomorphic (q := q) (r := Rad / 2) (B := F.bound)
      (by linarith) (fun v hv => (F.analytic v (hball hv)).differentiableAt.differentiableWithinAt)
      (fun v hv => F.bounded v (hball hv)) (u := q) (v := shellArgs R0 σ u)
      (mem_ball_self (by linarith)) (by linarith)
    rw [hR0zero _ hb, sub_zero] at hlip
    change ‖F.value (shellArgs R0 σ u) / (σ : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hσ.le, div_le_iff₀ hσ]
    have hB := F.bound_positive
    calc ‖F.value (shellArgs R0 σ u)‖ ≤ 4 * F.bound / (Rad / 2) * ‖shellArgs R0 σ u - q‖ := hlip
      _ ≤ 4 * F.bound / (Rad / 2) * (σ * (W + 2 * r)) := by gcongr
      _ = 8 * F.bound / Rad * (W + 2 * r) * σ := by field_simp; ring
  real_values := by
    intro x hx
    have hb : argsBase (fun j => (x j : ℂ)) ∈ ball c₀ (2 * r) := by
      simpa using argsBase_mem_ball hx
    have hbase : argsBase (fun j => (x j : ℂ)) =
        complexify (fun i : Fin k => x (Fin.castAdd 1 (Fin.castAdd n i))) := rfl
    have hreal := hR0real _ (hbase ▸ hb)
    let y : Space (k + n + 1) := Fin.append (Fin.append
      (fun i : Fin k => x (Fin.castAdd 1 (Fin.castAdd n i)))
      (fun j : Fin n => σ * x (Fin.castAdd 1 (Fin.natAdd k j))))
      (fun _ : Fin 1 => (R0 (complexify
        (fun i : Fin k => x (Fin.castAdd 1 (Fin.castAdd n i))))).re + σ * x (Fin.last (k + n)))
    have hy : shellArgs R0 σ (fun j => (x j : ℂ)) = fun j => ((y j : ℝ) : ℂ) := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp [shellArgs, factorArgs, argsBase, y, Fin.append_left]
        · simp [shellArgs, factorArgs, argsProfile, y, Fin.append_left, Fin.append_right]
      · have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        have hR : R0 (complexify (fun i : Fin k => x (Fin.castAdd 1 (Fin.castAdd n i)))) =
            ((R0 (complexify (fun i : Fin k => x (Fin.castAdd 1 (Fin.castAdd n i))))).re : ℂ) :=
          Complex.ext rfl (by simpa using hreal)
        have hl : Fin.last (k + n) = Fin.natAdd (k + n) (0 : Fin 1) := Fin.ext (by simp)
        simp only [shellArgs, factorArgs, argsState, y, Fin.append_right, hl]
        rw [hbase, hR]
        push_cast
        rfl
    have hq := hR0room _ hb
    have hnear := shellArgs_near (n := n) (R0 := R0) hσ hw0 hx
    have hv : shellArgs R0 σ (fun j => (x j : ℂ)) ∈ F.domain := by
      apply hroom
      rw [mem_ball] at hq ⊢
      rw [dist_eq_norm] at hq ⊢
      have := norm_sub_le_norm_sub_add_norm_sub (shellArgs R0 σ (fun j => (x j : ℂ)))
        (factorArgs (argsBase (fun j => (x j : ℂ))) (0 : ComplexSpace n)
          (R0 (argsBase (fun j => (x j : ℂ))))) C
      linarith
    rw [hy] at hv
    have hF := F.real_values y hv
    change (F.value (shellArgs R0 σ (fun j => (x j : ℂ))) / (σ : ℂ)).im = 0
    rw [hy, Complex.div_ofReal_im, hF, zero_div]


end Hilbert16.TerminalModels
