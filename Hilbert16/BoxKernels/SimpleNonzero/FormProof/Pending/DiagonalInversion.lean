import Hilbert16.AdditivePrimitives.Holomorphy
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Basic
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Data
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.TerminalAnnuli.ComplexLipschitz
/-!
# Additive action step: `exists_diagonal_inversion`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric
open scoped ComplexConjugate
open scoped Real

private def inversionDen (Q Λ : Finset ℚ) : ℕ :=
  (Q ∪ Λ).prod fun q => q.den

private theorem inversionDen_pos (Q Λ : Finset ℚ) : 0 < inversionDen Q Λ := by
  unfold inversionDen
  exact Finset.prod_pos fun q _ => q.den_pos

private theorem inversionDen_dvd (Q Λ : Finset ℚ) {q : ℚ}
    (hq : q ∈ Q ∪ Λ) : q.den ∣ inversionDen Q Λ := by
  unfold inversionDen
  exact Finset.dvd_prod_of_mem _ hq

private def inversionIntScale (N : ℕ) (q : ℚ) : ℤ :=
  (N / q.den : ℕ) * q.num

private theorem inversionIntScale_spec (N : ℕ) (q : ℚ) (hdiv : q.den ∣ N) :
    (inversionIntScale N q : ℚ) = (N : ℚ) * q := by
  have hnum : q * (q.den : ℚ) = q.num := Rat.mul_den_eq_num q
  calc
    (inversionIntScale N q : ℚ) = ((N / q.den : ℕ) : ℚ) * q.num := by
      simp only [inversionIntScale, Int.cast_mul, Int.cast_natCast, Rat.cast_intCast]
    _ = ((N / q.den : ℕ) : ℚ) * (q * (q.den : ℚ)) := by
      rw [hnum]
    _ = (((N / q.den) * q.den : ℕ) : ℚ) * q := by push_cast; ring
    _ = (N : ℚ) * q := by rw [Nat.div_mul_cancel hdiv]

private def inversionWeights {k r : ℕ} (N : ℕ) (rt : Fin r → ℚ) :
    Fin (k + r + 1) → ℤ :=
  Fin.append (Fin.append (fun _ : Fin k => (0 : ℤ)) (fun j => inversionIntScale N (rt j)))
    (fun _ : Fin 1 => 0)

private theorem inversionWeights_profile {k r : ℕ} (N : ℕ) (rt : Fin r → ℚ)
    (j : Fin r) :
    inversionWeights N rt (Fin.castAdd 1 (Fin.natAdd k j)) = inversionIntScale N (rt j) := by
  simp [inversionWeights]

private theorem norm_argOrdC_sub_le {k r : ℕ} (w w' : ComplexSpace (k + r + 1)) :
    ‖argOrdC w - argOrdC w'‖ ≤ ‖w - w'‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  simpa [argOrdC] using norm_le_pi_norm (w - w') (Fin.castAdd 1 (Fin.castAdd r i))

private theorem norm_argProfC_sub_le {k r : ℕ} (w w' : ComplexSpace (k + r + 1)) :
    ‖argProfC w - argProfC w'‖ ≤ ‖w - w'‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro j
  simpa [argProfC] using norm_le_pi_norm (w - w') (Fin.castAdd 1 (Fin.natAdd k j))

private theorem baseBoxC_isOpen' {k r : ℕ} (ω₀ : ComplexSpace k) (ρ : ℝ) :
    IsOpen (baseBoxC (r := r) ω₀ ρ) := by
  have hOrd : Continuous fun w : ComplexSpace (k + r + 1) => argOrdC w :=
    continuous_pi fun _ => continuous_apply _
  have hProf : Continuous fun w : ComplexSpace (k + r + 1) => argProfC w :=
    continuous_pi fun _ => continuous_apply _
  exact (isOpen_lt (continuous_norm.comp (hOrd.sub continuous_const)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp hProf) continuous_const)

private theorem inversion_torusAct_ord {k r : ℕ} (N : ℕ) (rt : Fin r → ℚ)
    (θ : ℝ) (w : ComplexSpace (k + r + 1)) :
    argOrdC (torusAct (inversionWeights N rt) θ w) = argOrdC w := by
  funext i
  simp [argOrdC, torusAct, inversionWeights]

private theorem inversion_torusAct_prof {k r : ℕ} (N : ℕ) (rt : Fin r → ℚ)
    (θ : ℝ) (w : ComplexSpace (k + r + 1)) :
    argProfC (torusAct (inversionWeights N rt) θ w) =
      torusAct (fun j => inversionIntScale N (rt j)) θ (argProfC w) := by
  funext j
  simp [argProfC, torusAct, inversionWeights]

private theorem inversion_torusAct_state {k r : ℕ} (N : ℕ) (rt : Fin r → ℚ)
    (θ : ℝ) (w : ComplexSpace (k + r + 1)) :
    torusAct (inversionWeights N rt) θ w (Fin.last _) = w (Fin.last _) := by
  have hlast : (Fin.last (k + r) : Fin (k + r + 1)) =
      Fin.natAdd (k + r) (0 : Fin 1) := by ext; simp
  rw [hlast]
  simp [torusAct, inversionWeights]

private theorem inversion_torusInvariant {k r : ℕ} (N : ℕ) (rt : Fin r → ℚ)
    (ω₀ : ComplexSpace k) (ρ : ℝ) :
    TorusInvariant (inversionWeights N rt) (baseBoxC (r := r) ω₀ ρ) := by
  intro θ w hw
  refine ⟨?_, ?_⟩
  · simpa only [inversion_torusAct_ord] using hw.1
  · rw [inversion_torusAct_prof, norm_torusAct]
    exact hw.2

private theorem baseBoxC_closedBall_subset {k r : ℕ} {ω₀ : ComplexSpace k}
    {δ R : ℝ} {w : ComplexSpace (k + r + 1)}
    (hOrd : ‖argOrdC w - ω₀‖ + δ < R) (hProf : ‖argProfC w‖ + δ < R)
    {y : ComplexSpace (k + r + 1)} (hy : y ∈ Metric.closedBall w δ) :
    y ∈ baseBoxC (r := r) ω₀ R := by
  have hdist : ‖y - w‖ ≤ δ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  refine ⟨?_, ?_⟩
  · calc
      ‖argOrdC y - ω₀‖ = ‖(argOrdC y - argOrdC w) + (argOrdC w - ω₀)‖ := by congr 1 <;> abel
      _ ≤ ‖argOrdC y - argOrdC w‖ + ‖argOrdC w - ω₀‖ := norm_add_le _ _
      _ ≤ ‖y - w‖ + ‖argOrdC w - ω₀‖ := add_le_add (norm_argOrdC_sub_le y w) le_rfl
      _ ≤ δ + ‖argOrdC w - ω₀‖ := add_le_add hdist le_rfl
      _ < R := by linarith
  · calc
      ‖argProfC y‖ = ‖(argProfC y - argProfC w) + argProfC w‖ := by congr 1 <;> abel
      _ ≤ ‖argProfC y - argProfC w‖ + ‖argProfC w‖ := norm_add_le _ _
      _ ≤ ‖y - w‖ + ‖argProfC w‖ := add_le_add (norm_argProfC_sub_le y w) le_rfl
      _ ≤ δ + ‖argProfC w‖ := add_le_add hdist le_rfl
      _ < R := by linarith

private theorem norm_sub_zeroProfC_le {k r : ℕ} (w : ComplexSpace (k + r + 1)) :
    ‖w - zeroProfC w‖ ≤ ‖argProfC w‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro a
    refine Fin.addCases ?_ ?_ a
    · intro i
      simp [zeroProfC, mkArgC, argOrdC]
    · intro j
      simpa [zeroProfC, mkArgC, argProfC] using norm_le_pi_norm (argProfC w) j
  · intro s
    have hs : s = 0 := Fin.eq_zero s
    subst s
    have hidx : Fin.natAdd (k + r) (0 : Fin 1) = Fin.last (k + r) := by ext; simp
    have hstate : zeroProfC w (Fin.last (k + r)) = w (Fin.last (k + r)) := by
      change (Fin.append (Fin.append (argOrdC w) (0 : ComplexSpace r))
        (fun _ : Fin 1 => w (Fin.last (k + r)))) (Fin.last (k + r)) = _
      rw [← hidx]
      simp [Fin.append_right]
    rw [hidx, Pi.sub_apply, hstate]
    simp

private theorem inversion_cauchy_variation {k r : ℕ} {ω₀ : ComplexSpace k}
    {ρa Kb : ℝ} (hρa : 0 < ρa) (hKb : 0 ≤ Kb)
    {b : ComplexSpace (k + r + 1) → ℂ}
    (hbAnalytic : AnalyticOnNhd ℂ b (baseBoxC (r := r) ω₀ ρa))
    (hbBound : ∀ w ∈ baseBoxC (r := r) ω₀ ρa, ‖b w‖ ≤ Kb)
    {w : ComplexSpace (k + r + 1)} (hw : w ∈ baseBoxC (r := r) ω₀ (ρa / 4)) :
    ‖b w - b (zeroProfC w)‖ ≤ (8 * Kb / ρa) * ‖argProfC w‖ := by
  let z₀ := zeroProfC w
  have hz₀ : z₀ ∈ baseBoxC (r := r) ω₀ (ρa / 4) := by
    exact zeroProfC_mem (by linarith) hw
  have hBall : Metric.ball z₀ (ρa / 2) ⊆ baseBoxC (r := r) ω₀ ρa := by
    intro y hy
    exact baseBoxC_closedBall_subset (w := z₀) (δ := ρa / 2)
      (by have := hz₀.1; nlinarith) (by have := hz₀.2; nlinarith)
      (Metric.ball_subset_closedBall hy)
  have hdiff : DifferentiableOn ℂ b (Metric.ball z₀ (ρa / 2)) := by
    intro y hy
    exact (hbAnalytic y (hBall hy)).differentiableAt.differentiableWithinAt
  have hbound : ∀ y ∈ Metric.ball z₀ (ρa / 2), ‖b y‖ ≤ Kb :=
    fun y hy => hbBound y (hBall hy)
  have hdistw : w ∈ Metric.closedBall z₀ ((ρa / 2) / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_sub_zeroProfC_le w).trans (by nlinarith [hw.2])
  have hz₀ball : z₀ ∈ Metric.closedBall z₀ ((ρa / 2) / 2) := by
    rw [Metric.mem_closedBall, dist_self]
    linarith
  have hmv := Hilbert16.TerminalAnnuli.lipschitz_of_bounded_ball
    (by linarith : 0 < ρa / 2) hdiff hbound hdistw hz₀ball
  have hmv' : ‖b w - b z₀‖ ≤ (8 * Kb / ρa) * ‖w - z₀‖ := by
    have hs : 4 * Kb / (ρa / 2) = 8 * Kb / ρa := by
      field_simp [hρa.ne']
      ring
    rw [hs] at hmv
    exact hmv
  calc
    ‖b w - b (zeroProfC w)‖ ≤ (8 * Kb / ρa) * ‖w - zeroProfC w‖ := by simpa [z₀] using hmv'
    _ ≤ (8 * Kb / ρa) * ‖argProfC w‖ :=
      mul_le_mul_of_nonneg_left (norm_sub_zeroProfC_le w) (by positivity)

private theorem inversionIntScale_complex (N : ℕ) (q : ℚ) (hdiv : q.den ∣ N) :
    (inversionIntScale N q : ℂ) = (N : ℂ) * (q : ℂ) := by
  exact_mod_cast inversionIntScale_spec N q hdiv

private theorem torusEuler_inversionWeights {k r : ℕ} (N : ℕ) (rt : Fin r → ℚ)
    (hscale : ∀ j, (inversionIntScale N (rt j) : ℂ) = (N : ℂ) * (rt j : ℂ))
    (f : ComplexSpace (k + r + 1) → ℂ) (w : ComplexSpace (k + r + 1)) :
    torusEuler (inversionWeights N rt) f w = (N : ℂ) * rateEuler rt f w := by
  unfold torusEuler rateEuler inversionWeights
  rw [Fin.sum_univ_add]
  simp only [Fin.append_right, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fin.sum_univ_add, Finset.mul_sum]
  simp only [Fin.append_left, Fin.append_right, Int.cast_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hscale j]
  simp only [argProfC]
  ring

private theorem torusIntegral_sub_inversion {m : ℕ} {W : Fin m → ℤ} {U : Set (ComplexSpace m)}
    (hinv : TorusInvariant W U) {κ : ℝ → ℂ} (hκ : Continuous κ)
    {f g : ComplexSpace m → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    {x : ComplexSpace m} (hx : x ∈ U) :
    torusIntegral W κ (fun y => f y - g y) x =
      torusIntegral W κ f x - torusIntegral W κ g x := by
  unfold torusIntegral
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_orbit hinv hκ hf hx 0 1)
    (intervalIntegrable_orbit hinv hκ hg hx 0 1)]
  congr 1
  funext θ
  ring

private theorem torusIntegral_const_inversion {m : ℕ} (W : Fin m → ℤ)
    (κ : ℝ → ℂ) (c : ℂ) (x : ComplexSpace m) :
    torusIntegral W κ (fun _ => c) x = (∫ θ in (0 : ℝ)..1, κ θ) * c := by
  unfold torusIntegral
  rw [intervalIntegral.integral_mul_const]

private theorem inversion_torusIntegral_read {k r : ℕ} (N : ℕ) (rt : Fin r → ℚ)
    {κ : ℝ → ℂ} (b : ComplexSpace (k + r + 1) → ℂ)
    (hread : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → b w = b w')
    (w w' : ComplexSpace (k + r + 1))
    (hord : argOrdC w = argOrdC w') (hprof : argProfC w = argProfC w') :
    torusIntegral (inversionWeights N rt) κ b w =
      torusIntegral (inversionWeights N rt) κ b w' := by
  unfold torusIntegral
  congr 1
  funext θ
  have hord' : argOrdC (torusAct (inversionWeights N rt) θ w) =
      argOrdC (torusAct (inversionWeights N rt) θ w') := by
    rw [inversion_torusAct_ord, inversion_torusAct_ord, hord]
  have hprof' : argProfC (torusAct (inversionWeights N rt) θ w) =
      argProfC (torusAct (inversionWeights N rt) θ w') := by
    rw [inversion_torusAct_prof, inversion_torusAct_prof, hprof]
  rw [hread _ _ hord' hprof']

private theorem inversion_circleChar_one_sub (q : ℤ) (θ : ℝ) :
    circleChar q (1 - θ) = star (circleChar q θ) := by
  have h1 : circleChar q (1 - θ) * circleChar q θ = 1 := by
    rw [← circleChar_add]
    simp
  have h2 : star (circleChar q θ) * circleChar q θ = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_circleChar]
    simp
  exact mul_right_cancel₀ (circleChar_ne_zero q θ) (h1.trans h2.symm)

private theorem inversion_torusAct_one_sub_conj {m : ℕ} (W : Fin m → ℤ)
    (θ : ℝ) (w : ComplexSpace m) :
    torusAct W (1 - θ) (conjC w) = conjC (torusAct W θ w) := by
  funext i
  simp [torusAct, conjC, inversion_circleChar_one_sub]

private theorem inversion_projKernel_one_sub (n : ℤ) (θ : ℝ) :
    projKernel n (1 - θ) = star (projKernel n θ) := by
  simp [projKernel, inversion_circleChar_one_sub]

private theorem inversion_invKernel_one_sub (N : ℕ) (n : ℤ) (θ : ℝ) :
    invKernel N n (1 - θ) = star (invKernel N n θ) := by
  unfold invKernel
  rw [inversion_circleChar_one_sub]
  simp [Complex.conj_ofReal, Complex.conj_I, map_sub, map_ofNat]
  ring

private theorem inversion_torusIntegral_conj {m : ℕ} {W : Fin m → ℤ}
    {U : Set (ComplexSpace m)} {κ : ℝ → ℂ}
    (hκ : ∀ θ, κ (1 - θ) = star (κ θ)) {f : ComplexSpace m → ℂ}
    (hinv : TorusInvariant W U)
    (hf : ∀ y ∈ U, f (conjC y) = star (f y))
    {z : ComplexSpace m} (hz : z ∈ U) :
    torusIntegral W κ f (conjC z) = star (torusIntegral W κ f z) := by
  have hκ' : ∀ θ, κ (1 - θ) = conj (κ θ) := by
    intro θ
    simpa only [Complex.star_def] using hκ θ
  have hf' : ∀ y ∈ U, f (conjC y) = conj (f y) := by
    intro y hy
    simpa only [Complex.star_def] using hf y hy
  unfold torusIntegral
  simp only [Complex.star_def]
  rw [← intervalIntegral.intervalIntegral_conj]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ => κ θ * f (torusAct W θ (conjC z))) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  rw [← hsub]
  apply intervalIntegral.integral_congr
  intro θ hθ
  simp only
  rw [hκ', inversion_torusAct_one_sub_conj, hf' _ (hinv θ z hz)]
  simp

private def inversionOrbitSet {m : ℕ} (W : Fin m → ℤ) (w : ComplexSpace m) :
    Set (ComplexSpace m) := Set.range fun θ : ℝ => torusAct W θ w

private theorem inversionOrbitSet_invariant {m : ℕ} (W : Fin m → ℤ)
    (w : ComplexSpace m) : TorusInvariant W (inversionOrbitSet W w) := by
  intro θ y hy
  rcases hy with ⟨s, rfl⟩
  refine ⟨θ + s, ?_⟩
  exact torusAct_add W θ s w

private theorem inversionOrbitSet_mem {m : ℕ} (W : Fin m → ℤ)
    (w : ComplexSpace m) : w ∈ inversionOrbitSet W w := by
  exact ⟨0, torusAct_zero W w⟩

/-
Proof sketch:
Let `Dd` be a common denominator of `Q ∪ Λ`, `W` the integer weights zero on the ordinary block and the
state and `Dd · rt j` on profile `j`, and `n = -Dd · lam` (an integer, nonzero). Then
`torusEuler W f = Dd · rateEuler rt f` and `(lam + D_r) = (torusEuler W - n) / Dd`. As in
`exists_diagonal_splitting` (which is the frequency-0 case), with the frequency `n` kernels of
TorusAveraging/ResonanceInverse: `rest := torusIntegral W (projKernel n) b` (the resonant monomials
`κ · r = -lam`, so `torusEuler W rest = n rest`, i.e. `rateEuler rt rest = -lam rest`), and
`pot := Dd⁻¹ · torusIntegral W (invKernel Dd n) b` with `(torusEuler W - n) pot' = Dd (b - rest)`.
`rest(ω, 0) = 0` because `κ = 0` is not resonant (`lam ≠ 0`): the frequency-`n` average of the
constant `b(ω, 0)` vanishes. Bounds on `ρb ≤ ρa / 2` by `norm_torusIntegral_le` and the Cauchy bound
on profile derivatives: `‖rest‖ ≤ Kh ‖X‖`, `‖pot - pot(ω, 0)‖ ≤ Kh ‖X‖`, `‖pot‖ ≤ Kh`.
Reading, analyticity and reality exactly as in `exists_diagonal_splitting`.
-/
/-- The diagonal inversion `b = (λ + D_r) H + R`, `D_r R = -λ R`, of a
coefficient `b(ω, X)` for a nonzero time exponent, by orbit averages with
integer weights. Source: 10-terminal.tex:100–121, 266–275. -/
theorem exists_diagonal_inversion (D : ℕ) (Q Λ : Finset ℚ) (ρa Kb m' : ℝ) (hρa : 0 < ρa)
    (hKb : 0 < Kb) (hm' : 0 < m') :
    ∃ ρb Kh : ℝ, 0 < ρb ∧ ρb ≤ ρa ∧ 0 < Kh ∧
      ∀ (k r : ℕ), k + r + 1 ≤ D → ∀ (rt : Fin r → ℚ), (∀ j, rt j ≠ 0 ∧ rt j ∈ Q) →
      ∀ lam : ℚ, lam ∈ Λ → lam ≠ 0 →
      ∀ (ω₀ : Space k) (b : ComplexSpace (k + r + 1) → ℂ),
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → b w = b w') →
        AnalyticOnNhd ℂ b (baseBoxC (complexify ω₀) ρa) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρa, m' ≤ ‖b w‖ ∧ ‖b w‖ ≤ Kb) →
        (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρa →
          (b (complexify x)).im = 0) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρa, b (conjC w) = star (b w)) →
        ∃ pot rest : ComplexSpace (k + r + 1) → ℂ,
          (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → pot w = pot w') ∧
          (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → rest w = rest w') ∧
          AnalyticOnNhd ℂ pot (baseBoxC (complexify ω₀) ρb) ∧
          AnalyticOnNhd ℂ rest (baseBoxC (complexify ω₀) ρb) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρb,
            (lam : ℂ) * pot w + rateEuler rt pot w + rest w = b w) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρb, rateEuler rt rest w = -(lam : ℂ) * rest w) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρb, ‖pot w‖ ≤ Kh) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρb,
            ‖pot w - pot (zeroProfC w)‖ ≤ Kh * ‖argProfC w‖) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρb, ‖rest w‖ ≤ Kh * ‖argProfC w‖) ∧
          (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρb →
            (pot (complexify x)).im = 0 ∧ (rest (complexify x)).im = 0) := by
  classical
  let N := inversionDen Q Λ
  let ρb : ℝ := ρa / 4
  let L : ℝ := 8 * Kb / ρa
  let Kh : ℝ := max (π * (N : ℝ) * Kb) (max (π * (N : ℝ) * L) L)
  have hN : 0 < N := inversionDen_pos Q Λ
  have hρb : 0 < ρb := by dsimp [ρb]; positivity
  have hρble : ρb ≤ ρa := by dsimp [ρb]; linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hKh : 0 < Kh := by
    dsimp [Kh]
    positivity
  have hKhTop : π * (N : ℝ) * Kb ≤ Kh := le_max_left _ _
  have hKhMid : π * (N : ℝ) * L ≤ Kh :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hKhBot : L ≤ Kh := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ρb, Kh, hρb, hρble, hKh, ?_⟩
  intro k r hk rt hrt lam hlam hlamNe ω₀ b hread hbAnalytic hbBounds hbReal hbSymm
  have hNdivRate : ∀ j, (rt j).den ∣ N := by
    intro j
    exact inversionDen_dvd Q Λ (Finset.mem_union_left Λ (hrt j).2)
  have hNdivLam : lam.den ∣ N :=
    inversionDen_dvd Q Λ (Finset.mem_union_right Q hlam)
  have hscale : ∀ j, (inversionIntScale N (rt j) : ℂ) =
      (N : ℂ) * (rt j : ℂ) := fun j => inversionIntScale_complex N (rt j) (hNdivRate j)
  have hlamScaleQ := inversionIntScale_spec N lam hNdivLam
  let n : ℤ := -inversionIntScale N lam
  have hncast : (n : ℂ) = -(N : ℂ) * (lam : ℂ) := by
    simp [n, inversionIntScale_complex N lam hNdivLam]
  have hnNe : n ≠ 0 := by
    intro hn
    have hscale0 : inversionIntScale N lam = 0 := by
      dsimp [n] at hn
      exact neg_eq_zero.mp hn
    rw [hscale0] at hlamScaleQ
    have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    have hprod : (N : ℚ) * lam = 0 := by simpa using hlamScaleQ.symm
    exact hlamNe ((mul_eq_zero.mp hprod).resolve_left hNq)
  let U : Set (ComplexSpace (k + r + 1)) :=
    baseBoxC (complexify ω₀) ρb
  let W : Fin (k + r + 1) → ℤ := inversionWeights N rt
  have hUopen : IsOpen U := by
    dsimp [U]
    exact baseBoxC_isOpen' _ _
  have hUinv : TorusInvariant W U := by
    dsimp [U, W]
    exact inversion_torusInvariant N rt _ _
  have hbAnalyticU : AnalyticOnNhd ℂ b U := by
    intro y hy
    exact hbAnalytic y (baseBoxC_mono hρble hy)
  have hbBoundU : ∀ y ∈ U, ‖b y‖ ≤ Kb := by
    intro y hy
    exact (hbBounds y (baseBoxC_mono hρble hy)).2
  have hbBoundA : ∀ y ∈ baseBoxC (complexify ω₀) ρa, ‖b y‖ ≤ Kb := by
    intro y hy
    exact (hbBounds y hy).2
  let pot : ComplexSpace (k + r + 1) → ℂ := torusIntegral W (invKernel N n) b
  let rest : ComplexSpace (k + r + 1) → ℂ := torusIntegral W (projKernel n) b
  have hpotRead : ∀ y y', argOrdC y = argOrdC y' → argProfC y = argProfC y' → pot y = pot y' := by
    intro y y' hy hp
    exact inversion_torusIntegral_read N rt b hread y y' hy hp
  have hrestRead : ∀ y y', argOrdC y = argOrdC y' → argProfC y = argProfC y' → rest y = rest y' := by
    intro y y' hy hp
    exact inversion_torusIntegral_read N rt b hread y y' hy hp
  have hpotAnalytic : AnalyticOnNhd ℂ pot U := by
    have hdiff := differentiableOn_torusIntegral hUopen hUinv
      (continuous_invKernel N n) hbAnalyticU
    exact analyticOnNhd_of_differentiableOn_complexSpace hUopen hdiff
  have hrestAnalytic : AnalyticOnNhd ℂ rest U := by
    have hdiff := differentiableOn_torusIntegral hUopen hUinv
      (continuous_projKernel n) hbAnalyticU
    exact analyticOnNhd_of_differentiableOn_complexSpace hUopen hdiff
  have hNcomplex : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hEquation : ∀ y ∈ U,
      (lam : ℂ) * pot y + rateEuler rt pot y + rest y = b y := by
    intro y hy
    have hEulerPot : torusEuler W pot y = (N : ℂ) * rateEuler rt pot y := by
      simpa [W] using torusEuler_inversionWeights N rt hscale pot y
    have hEulerInv : torusEuler W pot y =
        (N : ℂ) * (b y - rest y) + (n : ℂ) * pot y := by
      simpa [pot, rest, W] using torusEuler_inv hUopen hUinv N n hbAnalyticU hy
    have hscaled : (N : ℂ) * ((lam : ℂ) * pot y + rateEuler rt pot y + rest y) =
        (N : ℂ) * b y := by
      calc
        _ = ((N : ℂ) * (lam : ℂ)) * pot y +
            (N : ℂ) * rateEuler rt pot y + (N : ℂ) * rest y := by ring
        _ = ((N : ℂ) * (lam : ℂ)) * pot y + torusEuler W pot y +
            (N : ℂ) * rest y := by rw [← hEulerPot]
        _ = (-(n : ℂ)) * pot y + torusEuler W pot y +
            (N : ℂ) * rest y := by rw [hncast]; ring
        _ = (N : ℂ) * (b y - rest y) + (n : ℂ) * pot y -
            (n : ℂ) * pot y + (N : ℂ) * rest y := by rw [hEulerInv]; ring
        _ = (N : ℂ) * b y := by ring
    exact mul_left_cancel₀ hNcomplex hscaled
  have hRestEigen : ∀ y ∈ U, rateEuler rt rest y = -(lam : ℂ) * rest y := by
    intro y hy
    have hEulerRest : torusEuler W rest y = (N : ℂ) * rateEuler rt rest y := by
      simpa [W] using torusEuler_inversionWeights N rt hscale rest y
    have hProj : torusEuler W rest y = (n : ℂ) * rest y := by
      simpa [rest, W] using torusEuler_proj hUopen hUinv n hbAnalyticU hy
    have hscaled : (N : ℂ) * rateEuler rt rest y =
        (N : ℂ) * (-(lam : ℂ) * rest y) := by
      calc
        _ = torusEuler W rest y := hEulerRest.symm
        _ = (n : ℂ) * rest y := hProj
        _ = (N : ℂ) * (-(lam : ℂ) * rest y) := by rw [hncast]; ring
    exact mul_left_cancel₀ hNcomplex hscaled
  have hlamNonzeroIntegerFreq : (-n : ℤ) ≠ 0 := by omega
  have hprojIntegral : (∫ θ in (0 : ℝ)..1, projKernel n θ) = 0 := by
    simpa [projKernel] using integral_circleChar hlamNonzeroIntegerFreq
  have hconstProj (c : ℂ) (y : ComplexSpace (k + r + 1)) :
      torusIntegral W (projKernel n) (fun _ => c) y = 0 := by
    rw [torusIntegral_const_inversion, hprojIntegral]
    simp
  have hzeroProfProf (y : ComplexSpace (k + r + 1)) : argProfC (zeroProfC y) = 0 := by
    rw [zeroProfC, argProfC_mkArgC]
  have hbOrbitConst (y : ComplexSpace (k + r + 1)) (θ : ℝ) :
      b (torusAct W θ (zeroProfC y)) = b (zeroProfC y) := by
    apply hread
    · exact inversion_torusAct_ord N rt θ (zeroProfC y)
    · calc
        argProfC (torusAct W θ (zeroProfC y)) =
            torusAct (fun j => inversionIntScale N (rt j)) θ (argProfC (zeroProfC y)) :=
              inversion_torusAct_prof N rt θ (zeroProfC y)
        _ = 0 := by
          rw [hzeroProfProf]
          ext j
          simp [torusAct]
        _ = argProfC (zeroProfC y) := (hzeroProfProf y).symm
  have hconstOrbit (κ : ℝ → ℂ) (y : ComplexSpace (k + r + 1)) :
      torusIntegral W κ b (zeroProfC y) =
        torusIntegral W κ (fun _ => b (zeroProfC y)) (zeroProfC y) := by
    unfold torusIntegral
    congr 1
    funext θ
    simp [hbOrbitConst]
  have hpotBaseEq (y : ComplexSpace (k + r + 1)) :
      pot (zeroProfC y) =
        torusIntegral W (invKernel N n) (fun _ => b (zeroProfC y)) y := by
    calc
      pot (zeroProfC y) = torusIntegral W (invKernel N n) b (zeroProfC y) := rfl
      _ = torusIntegral W (invKernel N n) (fun _ => b (zeroProfC y)) (zeroProfC y) :=
        hconstOrbit (invKernel N n) y
      _ = (∫ θ in (0 : ℝ)..1, invKernel N n θ) * b (zeroProfC y) :=
        torusIntegral_const_inversion W (invKernel N n) (b (zeroProfC y)) (zeroProfC y)
      _ = torusIntegral W (invKernel N n) (fun _ => b (zeroProfC y)) y :=
        (torusIntegral_const_inversion W (invKernel N n) (b (zeroProfC y)) y).symm
  have hSymmU : ∀ y ∈ U, b (conjC y) = star (b y) := by
    intro y hy
    exact hbSymm y (baseBoxC_mono hρble hy)
  have hpotConj (y : ComplexSpace (k + r + 1)) (hy : y ∈ U) :
      pot (conjC y) = star (pot y) := by
    simpa [pot] using inversion_torusIntegral_conj
      (inversion_invKernel_one_sub N n) hUinv hSymmU hy
  have hrestConj (y : ComplexSpace (k + r + 1)) (hy : y ∈ U) :
      rest (conjC y) = star (rest y) := by
    simpa [rest] using inversion_torusIntegral_conj
      (inversion_projKernel_one_sub n) hUinv hSymmU hy
  have hpotBound : ∀ y ∈ U, ‖pot y‖ ≤ Kh := by
    intro y hy
    have hraw := norm_torusIntegral_le (W := W) (U := U) (κ := invKernel N n)
      (Kκ := π * (N : ℝ)) hUinv (fun θ hθ => norm_invKernel_le N n hθ)
      hbBoundU hy
    calc
      ‖pot y‖ ≤ π * (N : ℝ) * Kb := by simpa [pot] using hraw
      _ ≤ Kh := hKhTop
  have hsubProj (y : ComplexSpace (k + r + 1)) (hy : y ∈ U) :
      torusIntegral W (projKernel n) (fun v => b v - b (zeroProfC y)) y = rest y := by
    have hsub := torusIntegral_sub_inversion (W := W) (U := U) hUinv
      (continuous_projKernel n) (f := b) (g := fun _ => b (zeroProfC y)) hbAnalyticU.continuousOn continuousOn_const hy
    rw [hconstProj (b (zeroProfC y)) y] at hsub
    simpa [rest] using hsub
  have hsubInv (y : ComplexSpace (k + r + 1)) (hy : y ∈ U) :
      pot y - pot (zeroProfC y) =
        torusIntegral W (invKernel N n) (fun v => b v - b (zeroProfC y)) y := by
    have hsub := torusIntegral_sub_inversion (W := W) (U := U) hUinv
      (continuous_invKernel N n) (f := b) (g := fun _ => b (zeroProfC y)) hbAnalyticU.continuousOn continuousOn_const hy
    rw [hpotBaseEq y]
    exact hsub.symm
  have hprofVariation (y : ComplexSpace (k + r + 1)) (hy : y ∈ U) :
      ∀ v ∈ inversionOrbitSet W y,
        ‖b v - b (zeroProfC y)‖ ≤ L * ‖argProfC y‖ := by
    intro v hv
    rcases hv with ⟨θ, rfl⟩
    have hbox : torusAct W θ y ∈ U := hUinv θ y hy
    have hzero : zeroProfC (torusAct W θ y) = zeroProfC y := by
      unfold zeroProfC
      rw [inversion_torusAct_ord, inversion_torusAct_state]
    have hvar := inversion_cauchy_variation hρa (le_of_lt hKb) hbAnalytic hbBoundA
      (by simpa [U, ρb] using hbox)
    calc
      ‖b (torusAct W θ y) - b (zeroProfC y)‖ =
          ‖b (torusAct W θ y) - b (zeroProfC (torusAct W θ y))‖ := by rw [hzero]
      _ ≤ (8 * Kb / ρa) * ‖argProfC (torusAct W θ y)‖ := hvar
      _ = L * ‖argProfC y‖ := by
        rw [inversion_torusAct_prof, norm_torusAct]
  have hrestBound : ∀ y ∈ U, ‖rest y‖ ≤ Kh * ‖argProfC y‖ := by
    intro y hy
    have hraw := norm_torusIntegral_le (W := W) (U := inversionOrbitSet W y)
      (κ := projKernel n) (Kκ := 1) (inversionOrbitSet_invariant W y)
      (fun θ hθ => norm_projKernel_le n θ) (hprofVariation y hy)
      (inversionOrbitSet_mem W y)
    calc
      ‖rest y‖ = ‖torusIntegral W (projKernel n)
          (fun v => b v - b (zeroProfC y)) y‖ := by rw [hsubProj y hy]
      _ ≤ L * ‖argProfC y‖ := by simpa using hraw
      _ ≤ Kh * ‖argProfC y‖ :=
        mul_le_mul_of_nonneg_right hKhBot (norm_nonneg _)
  have hpotVariation : ∀ y ∈ U,
      ‖pot y - pot (zeroProfC y)‖ ≤ Kh * ‖argProfC y‖ := by
    intro y hy
    have hraw := norm_torusIntegral_le (W := W) (U := inversionOrbitSet W y)
      (κ := invKernel N n) (Kκ := π * (N : ℝ)) (inversionOrbitSet_invariant W y)
      (fun θ hθ => norm_invKernel_le N n hθ) (hprofVariation y hy)
      (inversionOrbitSet_mem W y)
    calc
      ‖pot y - pot (zeroProfC y)‖ = ‖torusIntegral W (invKernel N n)
          (fun v => b v - b (zeroProfC y)) y‖ := by rw [hsubInv y hy]
      _ ≤ π * (N : ℝ) * (L * ‖argProfC y‖) := by simpa using hraw
      _ = (π * (N : ℝ) * L) * ‖argProfC y‖ := by ring
      _ ≤ Kh * ‖argProfC y‖ :=
        mul_le_mul_of_nonneg_right hKhMid (norm_nonneg _)
  have hreal (x : Space (k + r + 1)) (hx : complexify x ∈ U) :
      (pot (complexify x)).im = 0 ∧ (rest (complexify x)).im = 0 := by
    have hfix : conjC (complexify x) = complexify x := by
      funext i
      simp [conjC, complexify]
    have hpotStar : pot (complexify x) = star (pot (complexify x)) := by
      simpa [hfix] using hpotConj (complexify x) hx
    have hrestStar : rest (complexify x) = star (rest (complexify x)) := by
      simpa [hfix] using hrestConj (complexify x) hx
    have hpotIm : (pot (complexify x)).im = 0 := by
      have h := congrArg Complex.im hpotStar
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    have hrestIm : (rest (complexify x)).im = 0 := by
      have h := congrArg Complex.im hrestStar
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    exact ⟨hpotIm, hrestIm⟩
  exact ⟨pot, rest, hpotRead, hrestRead, hpotAnalytic, hrestAnalytic,
    hEquation, hRestEigen, hpotBound, hpotVariation, hrestBound, hreal⟩

end Hilbert16.BoxKernels
