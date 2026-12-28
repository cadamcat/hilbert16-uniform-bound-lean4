import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Pending.SubarcLogBetween
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# The coefficient along a subarc with bounded end coefficients

Along a subarc of annulus data with time power one whose coefficient
`A T u^{m-1}` is bounded by `B` at both ends and whose state ratio is in
`[R⁻¹, R]`, the logarithmic state stays within `log R` of its left value and
the coefficient stays below `B R^{2|m-1|}`: the logarithmic clock lies between
its end values, so the coefficient is the end coefficient of one of the two
ends times a factor `e^{s} e^{(m-1) y}` with `s ≤ 0`.
Source: 10-terminal.tex:76-95, 430-468.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

private theorem longCoef_clock_monotone (V : PolynomialVectorField) (curve : ℝ → Plane)
    (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) :
    StrictMonoOn (fun s => Real.log (clockAt P V (curve s))) (Icc start finish) ∨
      StrictAntiOn (fun s => Real.log (clockAt P V (curve s))) (Icc start finish) := by
  let θ : ℝ → ℝ := fun s => Real.log (clockAt P V (curve s))
  let θ' : ℝ → ℝ := fun s =>
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
      clockAt P V (curve s)
  have hθd : ∀ s ∈ Icc start finish, HasDerivAt θ (θ' s) s := by
    intro s hs
    obtain ⟨hτd, _⟩ := chartAlong_hasDerivAt P V h.degree curve s (h.solution s)
      (h.admissible s hs)
    have hτpos := P.positive_clock _ (h.admissible s hs)
    simpa [θ, θ', clockAt, chartAlong] using hτd.log hτpos.ne'
  have hθ0 : ∀ s ∈ Icc start finish, θ' s ≠ 0 := by
    intro s hs
    have hτpos := P.positive_clock _ (h.admissible s hs)
    exact div_ne_zero (P.clock_nonzero _ (h.admissible s hs)) hτpos.ne'
  obtain ⟨_, hmono, _, _⟩ := clock_reparam_Icc (θ := θ) (θ' := θ')
    (v := fun _ => (0 : ℝ)) (G := fun _ => (0 : ℝ)) h.ordered hθd hθ0
    (fun s _ => by simpa using hasDerivAt_const s (0 : ℝ))
  simpa [θ] using hmono

private theorem longCoef_shift_at {ε : ℝ} (N : AnnulusData P ε) (V : PolynomialVectorField)
    (zL z : Plane) (hzL : Fin.append (A.parameter V) (planeCoordinates zL) ∈ P.region)
    (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region) :
    coefAt N V zL * Real.exp ((Real.log (clockAt P V z) - Real.log (clockAt P V zL)) +
      ((N.statePower : ℝ) - 1) * (Real.log (stateAt P V z) - Real.log (stateAt P V zL))) =
      coefAt N V z := by
  let TL := clockAt P V zL
  let T := clockAt P V z
  let UL := stateAt P V zL
  let U := stateAt P V z
  let k := N.statePower - 1
  have hTL : 0 < TL := P.positive_clock _ hzL
  have hT : 0 < T := P.positive_clock _ hz
  have hUL : 0 < UL := N.positive_state _ hzL
  have hU : 0 < U := N.positive_state _ hz
  have hclock : Real.exp (Real.log T - Real.log TL) = T / TL := by
    rw [← Real.log_div hT.ne' hTL.ne']
    exact Real.exp_log (div_pos hT hTL)
  have hstate : Real.exp (((N.statePower : ℝ) - 1) * (Real.log U - Real.log UL)) =
      (U / UL) ^ k := by
    rw [← Real.rpow_intCast (U / UL) k]
    rw [Real.rpow_def_of_pos (div_pos hU hUL)]
    congr 1
    rw [Real.log_div hU.ne' hUL.ne']
    rw [show (k : ℝ) = (N.statePower : ℝ) - 1 by simp [k]]
    ring
  have hcalc : N.amplitude (A.parameter V) * TL * UL ^ k *
      ((T / TL) * (U / UL) ^ k) = N.amplitude (A.parameter V) * T * U ^ k := by
    rw [div_zpow]
    field_simp [hTL.ne', hUL.ne', zpow_ne_zero k hUL.ne']
  unfold coefAt
  rw [Real.exp_add, hclock, hstate]
  simpa [TL, T, UL, U, k] using hcalc

private theorem longCoef_state_between {ε : ℝ} (hε : ε ≤ 1) (N : AnnulusData P ε)
    (hc : N.clockPower = 1) (V : PolynomialVectorField) (curve : ℝ → Plane)
    (start finish : ℝ) (h : ScalarSubarc P V curve start finish) (t : ℝ)
    (ht : t ∈ Icc start finish) :
    |Real.log (stateAt P V (curve t)) - Real.log (stateAt P V (curve start))| ≤
      |Real.log (stateAt P V (curve finish)) - Real.log (stateAt P V (curve start))| := by
  let U : ℝ → ℝ := fun s => stateAt P V (curve s)
  let τ : ℝ → ℝ := fun s => clockAt P V (curve s)
  let θ : ℝ → ℝ := fun s => Real.log (τ s)
  let θ' : ℝ → ℝ := fun s =>
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) / τ s
  let uD : ℝ → ℝ := fun s =>
    fderiv ℝ (fun w : Plane => (P.coordinate
      (Fin.append (A.parameter V) (planeCoordinates w))).2) (curve s) (V.toFun (curve s))
  let F : ℝ → ℝ := fun s => N.factor.value (A.parameter V)
    (N.profiles.value (A.parameter V) (τ s) (U s)) 0
  let c : ℝ → ℝ := fun s =>
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))
  have hsI : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfI : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hUpos : ∀ s ∈ Icc start finish, 0 < U s := by
    intro s hs
    exact N.positive_state _ (h.admissible s hs)
  have hτpos : ∀ s ∈ Icc start finish, 0 < τ s := by
    intro s hs
    exact P.positive_clock _ (h.admissible s hs)
  have hθd : ∀ s ∈ Icc start finish, HasDerivAt θ (θ' s) s := by
    intro s hs
    obtain ⟨hτd, _⟩ := chartAlong_hasDerivAt P V h.degree curve s (h.solution s)
      (h.admissible s hs)
    simpa [θ, θ', τ, clockAt, chartAlong] using (hτd.log (hτpos s hs).ne')
  have hmonoθ := longCoef_clock_monotone V curve start finish h
  have hUderiv : ∀ s ∈ Icc start finish, HasDerivAt U (uD s) s := by
    intro s hs
    obtain ⟨_, hu⟩ := chartAlong_hasDerivAt P V h.degree curve s (h.solution s)
      (h.admissible s hs)
    simpa [U, uD, stateAt, chartAlong] using hu
  have hrel (s : ℝ) (hs : s ∈ Icc start finish) :
      τ s * uD s = c s *
        (N.amplitude (A.parameter V) * τ s * U s ^ N.statePower * F s) := by
    let x : Space (a + 2) := Fin.append (A.parameter V) (planeCoordinates (curve s))
    have hx : x ∈ P.region := h.admissible s hs
    have hp : (fun j : Fin a => x (Fin.castAdd 2 j)) = A.parameter V := by
      exact append_castAdd_param (A.parameter V) (curve s)
    have hid := N.identity x hx
    simp only at hid
    rw [hp, Prod.mk.eta, hc] at hid
    simp only [Rat.cast_one] at hid
    have hfi := P.field_identity (A.parameter V) (curve s) hx
    simp only at hfi
    rw [A.recovery V h.degree, hid] at hfi
    simpa [τ, U, uD, F, c, clockAt, stateAt, chartAlong] using hfi
  have hUeq (s : ℝ) (hs : s ∈ Icc start finish) :
      uD s = τ s * θ' s * N.amplitude (A.parameter V) *
        U s ^ N.statePower * F s := by
    have hτ := hτpos s hs
    have hmain := hrel s hs
    have hceq : c s = τ s * θ' s := by
      dsimp [c, τ, θ']
      calc
        P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) =
            (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
              clockAt P V (curve s)) * clockAt P V (curve s) :=
                (div_mul_cancel₀ _ hτ.ne').symm
        _ = clockAt P V (curve s) *
            (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
              clockAt P V (curve s)) := mul_comm _ _
    rw [hceq] at hmain
    calc
      uD s = (τ s * uD s) / τ s := by field_simp [hτ.ne']
      _ = (τ s * θ' s * N.amplitude (A.parameter V) * τ s *
          U s ^ N.statePower * F s) / τ s := by rw [hmain]; ring
      _ = τ s * θ' s * N.amplitude (A.parameter V) *
          U s ^ N.statePower * F s := by field_simp [hτ.ne']
  have hFpos : ∀ s ∈ Icc start finish, 0 < F s := by
    intro s hs
    have hb := (N.bounds _ (h.admissible s hs)).2.2
    have hb' : |F s - 1| < ε := by
      simpa [F, τ, U, clockAt, stateAt] using hb
    have hlower := (abs_lt.mp hb').1
    linarith
  have hAne : N.amplitude (A.parameter V) ≠ 0 := by
    have h := N.amplitude_nonzero
      (Fin.append (A.parameter V) (planeCoordinates (curve start))) (h.admissible start hsI)
    have hp := append_castAdd_param (A.parameter V) (curve start)
    rw [hp] at h
    exact h
  have hAsign : 0 < N.amplitude (A.parameter V) ∨ N.amplitude (A.parameter V) < 0 := by
    by_cases hp : 0 < N.amplitude (A.parameter V)
    · exact Or.inl hp
    · right
      exact lt_of_le_of_ne (le_of_not_gt hp) hAne
  have hθsign : (∀ s ∈ Ioo start finish, 0 ≤ θ' s) ∨
      (∀ s ∈ Ioo start finish, θ' s ≤ 0) := by
    rcases hmonoθ with hm | hm
    · left
      intro s hs
      have hsI' : s ∈ Icc start finish := ⟨hs.1.le, hs.2.le⟩
      have hder : 0 ≤ derivWithin θ (Icc start finish) s := hm.monotoneOn.derivWithin_nonneg
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)] at hder
      rw [(hθd s hsI').deriv] at hder
      exact hder
    · right
      intro s hs
      have hsI' : s ∈ Icc start finish := ⟨hs.1.le, hs.2.le⟩
      have hder : derivWithin θ (Icc start finish) s ≤ 0 := hm.antitoneOn.derivWithin_nonpos
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)] at hder
      rw [(hθd s hsI').deriv] at hder
      exact hder
  have hUdir : (∀ s ∈ Ioo start finish, 0 ≤ uD s) ∨
      (∀ s ∈ Ioo start finish, uD s ≤ 0) := by
    rcases hθsign with hθpos | hθneg
    · rcases hAsign with hApos | hAneg
      · left
        intro s hs
        have hsI' : s ∈ Icc start finish := ⟨hs.1.le, hs.2.le⟩
        have hτs := hτpos s hsI'
        have hθs := hθpos s hs
        have hpow := zpow_pos (hUpos s hsI') N.statePower
        have hFs := hFpos s hsI'
        rw [hUeq s hsI']
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hτs.le hθs) hApos.le) hpow.le) hFs.le
      · right
        intro s hs
        have hsI' : s ∈ Icc start finish := ⟨hs.1.le, hs.2.le⟩
        have hτs := hτpos s hsI'
        have hθs := hθpos s hs
        have hpow := zpow_pos (hUpos s hsI') N.statePower
        have hFs := hFpos s hsI'
        have h1 : τ s * θ' s * N.amplitude (A.parameter V) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hτs.le hθs) hAneg.le
        have h2 : τ s * θ' s * N.amplitude (A.parameter V) * U s ^ N.statePower ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h1 hpow.le
        rw [hUeq s hsI']
        exact mul_nonpos_of_nonpos_of_nonneg h2 hFs.le
    · rcases hAsign with hApos | hAneg
      · right
        intro s hs
        have hsI' : s ∈ Icc start finish := ⟨hs.1.le, hs.2.le⟩
        have hτs := hτpos s hsI'
        have hθs := hθneg s hs
        have hpow := zpow_pos (hUpos s hsI') N.statePower
        have hFs := hFpos s hsI'
        have h1 : τ s * θ' s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτs.le hθs
        have h2 : τ s * θ' s * N.amplitude (A.parameter V) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h1 hApos.le
        have h3 : τ s * θ' s * N.amplitude (A.parameter V) * U s ^ N.statePower ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h2 hpow.le
        rw [hUeq s hsI']
        exact mul_nonpos_of_nonpos_of_nonneg h3 hFs.le
      · left
        intro s hs
        have hsI' : s ∈ Icc start finish := ⟨hs.1.le, hs.2.le⟩
        have hτs := hτpos s hsI'
        have hθs := hθneg s hs
        have hpow := zpow_pos (hUpos s hsI') N.statePower
        have hFs := hFpos s hsI'
        have h1 : τ s * θ' s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτs.le hθs
        have h2 : 0 ≤ τ s * θ' s * N.amplitude (A.parameter V) :=
          mul_nonneg_of_nonpos_of_nonpos h1 hAneg.le
        have h3 : 0 ≤ τ s * θ' s * N.amplitude (A.parameter V) * U s ^ N.statePower :=
          mul_nonneg h2 hpow.le
        rw [hUeq s hsI']
        exact mul_nonneg h3 hFs.le
  have hUcont : ContinuousOn U (Icc start finish) := by
    intro s hs
    exact (hUderiv s hs).continuousAt.continuousWithinAt
  have hUmono : MonotoneOn U (Icc start finish) ∨ AntitoneOn U (Icc start finish) := by
    rcases hUdir with hpos | hneg
    · left
      exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc start finish) hUcont
        (fun s hs => (hUderiv s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs => hpos s (by simpa only [interior_Icc] using hs))
    · right
      exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc start finish) hUcont
        (fun s hs => (hUderiv s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs => hneg s (by simpa only [interior_Icc] using hs))
  have hUs := hUpos start hsI
  have hUt := hUpos t ht
  have hUf := hUpos finish hfI
  rcases hUmono with hmono | hanti
  · have ht₁ := hmono hsI ht ht.1
    have ht₂ := hmono ht hfI ht.2
    have hlog₁ := Real.log_le_log hUs ht₁
    have hlog₂ := Real.log_le_log hUt ht₂
    have hbound : |Real.log (U t) - Real.log (U start)| ≤
        |Real.log (U finish) - Real.log (U start)| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlog₁),
        abs_of_nonneg (sub_nonneg.mpr (le_trans hlog₁ hlog₂))]
      exact sub_le_sub_right hlog₂ _
    simpa [U] using hbound
  · have ht₁ := hanti hsI ht ht.1
    have ht₂ := hanti ht hfI ht.2
    have hlog₁ := Real.log_le_log hUt ht₁
    have hlog₂ := Real.log_le_log hUf ht₂
    have hbound : |Real.log (U t) - Real.log (U start)| ≤
        |Real.log (U finish) - Real.log (U start)| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hlog₁),
        abs_of_nonpos (sub_nonpos.mpr (le_trans hlog₂ hlog₁))]
      linarith
    simpa [U] using hbound

/- Proof sketch. The chart identity and annulus equation show that the state derivative has the fixed
sign of the product of the clock velocity and amplitude: the factor stays positive because
`ε ≤ 1`, and positive states have positive integer powers. The logarithmic clock is strictly
monotone because its derivative is nonzero. Thus the state, and then its logarithm, stays between
its endpoint values. The endpoint ratio bounds put the logarithmic endpoint difference in
`[-log R, log R]`. At each intermediate time, monotonicity of the clock gives an endpoint whose
log-clock difference is nonpositive. The coefficient at that time is the endpoint coefficient
multiplied by the exponential of the log-clock difference plus `(m - 1)` times the log-state
difference. The latter has absolute value at most `2 log R`, giving the claimed bound. -/
theorem long_coef_bound {ε : ℝ} (hε : ε ≤ 1) (N : AnnulusData P ε) (hc : N.clockPower = 1)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) {B R : ℝ} (hR : 1 ≤ R)
    (hBs : |coefAt N V (curve start)| ≤ B) (hBf : |coefAt N V (curve finish)| ≤ B)
    (hr1 : R⁻¹ ≤ stateAt P V (curve finish) / stateAt P V (curve start))
    (hr2 : stateAt P V (curve finish) / stateAt P V (curve start) ≤ R) :
    ∀ t ∈ Icc start finish,
      |Real.log (stateAt P V (curve t)) - Real.log (stateAt P V (curve start))| ≤ Real.log R ∧
      |coefAt N V (curve t)| ≤ B * Real.exp (2 * |(N.statePower : ℝ) - 1| * Real.log R) := by
  intro t ht
  set θ : ℝ → ℝ := fun s => Real.log (clockAt P V (curve s))
  set φ : ℝ → ℝ := fun s => Real.log (stateAt P V (curve s))
  have hsI : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfI : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hUs : 0 < stateAt P V (curve start) := N.positive_state _ (h.admissible start hsI)
  have hUf : 0 < stateAt P V (curve finish) := N.positive_state _ (h.admissible finish hfI)
  have hq : 0 < stateAt P V (curve finish) / stateAt P V (curve start) := div_pos hUf hUs
  have hlogEnds : |φ finish - φ start| ≤ Real.log R := by
    rw [← Real.log_div hUf.ne' hUs.ne', abs_le]
    constructor
    · have hlow := Real.log_le_log
        (inv_pos.mpr (lt_of_lt_of_le one_pos hR)) hr1
      rw [Real.log_inv] at hlow
      linarith
    · exact Real.log_le_log hq hr2
  have hlogR0 : 0 ≤ Real.log R := Real.log_nonneg hR
  have hmono := longCoef_clock_monotone V curve start finish h
  have hbetween := longCoef_state_between hε N hc V curve start finish h t ht
  have hstateStart : |φ t - φ start| ≤ Real.log R := by
    simpa [φ] using hbetween.trans hlogEnds
  have hstateEnd (e : ℝ) (he : e = start ∨ e = finish) :
      |φ t - φ e| ≤ 2 * Real.log R := by
    rcases he with he | he
    · calc
        |φ t - φ e| ≤ Real.log R := by simpa [he] using hstateStart
        _ ≤ 2 * Real.log R := by linarith
    · calc
        |φ t - φ e| ≤ |φ t - φ start| + |φ finish - φ start| := by
          rw [he]
          have heq : φ t - φ finish = (φ t - φ start) - (φ finish - φ start) := by ring
          rw [heq]
          exact abs_sub _ _
        _ ≤ Real.log R + Real.log R := add_le_add hstateStart hlogEnds
        _ = 2 * Real.log R := by ring
  have hchoose : ∃ e : ℝ, (e = start ∨ e = finish) ∧ θ t - θ e ≤ 0 := by
    rcases hmono with hm | hm
    · refine ⟨finish, Or.inr rfl, ?_⟩
      have hle := hm.monotoneOn ht hfI ht.2
      linarith
    · refine ⟨start, Or.inl rfl, ?_⟩
      have hle := hm.antitoneOn hsI ht ht.1
      linarith
  refine ⟨by simpa [φ] using hstateStart, ?_⟩
  obtain ⟨e, he, hclock⟩ := hchoose
  have heI : e ∈ Icc start finish := by
    rcases he with he | he
    · simpa [he] using hsI
    · simpa [he] using hfI
  have hBe : |coefAt N V (curve e)| ≤ B := by
    rcases he with he | he
    · simpa [he] using hBs
    · simpa [he] using hBf
  have hstateTerm : ((N.statePower : ℝ) - 1) * (φ t - φ e) ≤
      |(N.statePower : ℝ) - 1| * (2 * Real.log R) := by
    calc
      ((N.statePower : ℝ) - 1) * (φ t - φ e) ≤
          |((N.statePower : ℝ) - 1) * (φ t - φ e)| := le_abs_self _
      _ = |(N.statePower : ℝ) - 1| * |φ t - φ e| := abs_mul _ _
      _ ≤ |(N.statePower : ℝ) - 1| * (2 * Real.log R) :=
        mul_le_mul_of_nonneg_left (hstateEnd e he) (abs_nonneg _)
  have hexp : (θ t - θ e) + ((N.statePower : ℝ) - 1) * (φ t - φ e) ≤
      2 * |(N.statePower : ℝ) - 1| * Real.log R := by
    calc
      (θ t - θ e) + ((N.statePower : ℝ) - 1) * (φ t - φ e) ≤
          0 + |(N.statePower : ℝ) - 1| * (2 * Real.log R) := add_le_add hclock hstateTerm
      _ = 2 * |(N.statePower : ℝ) - 1| * Real.log R := by ring
  have hshift := longCoef_shift_at N V (curve e) (curve t)
    (h.admissible e heI) (h.admissible t ht)
  have habs : |coefAt N V (curve t)| =
      |coefAt N V (curve e)| * Real.exp ((θ t - θ e) +
        ((N.statePower : ℝ) - 1) * (φ t - φ e)) := by
    rw [← hshift, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hBe
  calc
    |coefAt N V (curve t)| =
        |coefAt N V (curve e)| * Real.exp ((θ t - θ e) +
          ((N.statePower : ℝ) - 1) * (φ t - φ e)) := habs
    _ ≤ B * Real.exp ((θ t - θ e) + ((N.statePower : ℝ) - 1) * (φ t - φ e)) :=
      mul_le_mul_of_nonneg_right hBe (Real.exp_pos _).le
    _ ≤ B * Real.exp (2 * |(N.statePower : ℝ) - 1| * Real.log R) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hB0

end Hilbert16.PowerAnnuli
