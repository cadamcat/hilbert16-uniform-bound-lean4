import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.SwapBase
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# State ratios of power-swap subarcs with positive amplitude below the root

For `k > 0` the state `U` increases in the clock `T`, and
`U_b - U_a ≤ (1 + ε) k T_b = (1 + ε) r_b U_b` at the end `b` with larger
clock; for ratios at most `1 - θ` and `ε ≤ θ/2` this bounds the quotient of
the end states by `2/θ`.
Source: 10-terminal.tex:378-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

private theorem swap_clock_dynamics_local {ε : ℝ} (N : AnnulusData P ε)
    (hc : N.clockPower = 1) (hm : N.statePower = 0) (V : PolynomialVectorField)
    (hV : V.DegreeLE d) (curve : ℝ → Plane) (s : ℝ)
    (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    HasDerivAt (fun t => clockAt P V (curve t))
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))) s ∧
    HasDerivAt (fun t => stateAt P V (curve t))
      (N.amplitude (A.parameter V) *
        N.factor.value (A.parameter V)
          (N.profiles.value (A.parameter V) (clockAt P V (curve s)) (stateAt P V (curve s))) 0 *
        P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))) s := by
  obtain ⟨hτd, hUd⟩ := chartAlong_hasDerivAt P V hV curve s hsol hs
  have hτd' : HasDerivAt (fun t => clockAt P V (curve t))
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))) s := by
    simpa only [clockAt, chartAlong] using hτd
  set x := Fin.append (A.parameter V) (planeCoordinates (curve s)) with hx
  have hp : (fun j : Fin a => x (Fin.castAdd 2 j)) = A.parameter V := by
    simpa [x] using append_castAdd_param (A.parameter V) (curve s)
  have hid := N.identity x hs
  simp only at hid
  rw [hp, Prod.mk.eta, hc, hm] at hid
  simp only [Rat.cast_one, Real.rpow_eq_pow, Real.rpow_one, zpow_zero, mul_one] at hid
  have hfi := P.field_identity (A.parameter V) (curve s) hs
  simp only at hfi
  rw [← hx, A.recovery V hV] at hfi
  have hτpos : 0 < (P.coordinate x).1 := P.positive_clock x hs
  have hder : fderiv ℝ (fun w : Plane =>
      (P.coordinate (Fin.append (A.parameter V) (planeCoordinates w))).2)
      (curve s) (V.toFun (curve s)) =
      N.amplitude (A.parameter V) *
        N.factor.value (A.parameter V)
          (N.profiles.value (A.parameter V) (P.coordinate x).1 (P.coordinate x).2) 0 *
        P.clockVelocity x := by
    apply (mul_left_cancel₀ hτpos.ne')
    calc
      (P.coordinate x).1 * fderiv ℝ
          (fun w : Plane => (P.coordinate
            (Fin.append (A.parameter V) (planeCoordinates w))).2)
          (curve s) (V.toFun (curve s)) =
        P.clockVelocity x * P.scalar (A.parameter V) (P.coordinate x) := hfi
      _ = (P.coordinate x).1 *
          (N.amplitude (A.parameter V) *
            N.factor.value (A.parameter V)
              (N.profiles.value (A.parameter V) (P.coordinate x).1 (P.coordinate x).2) 0 *
            P.clockVelocity x) := by rw [hid]; ring
  have hUd' := hUd.congr_deriv hder
  have hUd'' : HasDerivAt (fun t => stateAt P V (curve t))
      (N.amplitude (A.parameter V) *
        N.factor.value (A.parameter V)
          (N.profiles.value (A.parameter V) (clockAt P V (curve s))
            (stateAt P V (curve s))) 0 *
        P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))) s := by
    simpa only [stateAt, chartAlong, clockAt] using hUd'
  exact ⟨hτd', hUd''⟩

/- The field identity gives `U' = k F T'` along the subarc. Cauchy's mean
value theorem and the nonzero clock velocity relate the endpoint increments
by `U_b - U_a = k F(c) (T_b - T_a)`. The factor bounds and the larger-clock
ratio then give `U_a ≥ (θ/2) U_b`; positivity and monotonicity of the clock
give both endpoint quotients in `[θ/2, 2/θ]`.
Source: 10-terminal.tex:378-416. -/
theorem swap_positive_state_ratio {ε θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hε : ε ≤ θ / 2)
    (N : AnnulusData P ε) (hc : N.clockPower = 1) (hm : N.statePower = 0)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) (hk : 0 < N.amplitude (A.parameter V))
    (hs : ratioAt N V (curve start) ≤ 1 - θ) (hf : ratioAt N V (curve finish) ≤ 1 - θ) :
    θ / 2 ≤ stateAt P V (curve finish) / stateAt P V (curve start) ∧
      stateAt P V (curve finish) / stateAt P V (curve start) ≤ 2 / θ := by
  let x (t : ℝ) : Space (a + 2) :=
    Fin.append (A.parameter V) (planeCoordinates (curve t))
  let T : ℝ → ℝ := fun t => clockAt P V (curve t)
  let U : ℝ → ℝ := fun t => stateAt P V (curve t)
  let T' : ℝ → ℝ := fun t => P.clockVelocity (x t)
  let F : ℝ → ℝ := fun t =>
    N.factor.value (A.parameter V)
      (N.profiles.value (A.parameter V) (T t) (U t)) 0
  let k : ℝ := N.amplitude (A.parameter V)
  have hstart : start ∈ Icc start finish := ⟨le_rfl, h.ordered.le⟩
  have hfinish : finish ∈ Icc start finish := ⟨h.ordered.le, le_rfl⟩
  have hreg (t : ℝ) (ht : t ∈ Icc start finish) : x t ∈ P.region := by
    simpa [x] using h.admissible t ht
  have hdyn (t : ℝ) (ht : t ∈ Icc start finish) :
      HasDerivAt T (T' t) t ∧ HasDerivAt U (k * F t * T' t) t := by
    have hd := swap_clock_dynamics_local N hc hm V h.degree curve t
      (h.solution t) (h.admissible t ht)
    simpa only [T, U, T', F, k, x] using hd
  have hTpos (t : ℝ) (ht : t ∈ Icc start finish) : 0 < T t := by
    have hpos := P.positive_clock (x t) (hreg t ht)
    simpa only [T, clockAt, x] using hpos
  have hUpos (t : ℝ) (ht : t ∈ Icc start finish) : 0 < U t := by
    have hpos := N.positive_state (x t) (hreg t ht)
    simpa only [U, stateAt, x] using hpos
  have hFdev (t : ℝ) (ht : t ∈ Icc start finish) : |F t - 1| < ε := by
    obtain ⟨_, _, hdev⟩ := N.bounds (x t) (hreg t ht)
    have hp : (fun j : Fin a => x t (Fin.castAdd 2 j)) = A.parameter V := by
      simpa only [x] using append_castAdd_param (A.parameter V) (curve t)
    simpa only [F, T, U, clockAt, stateAt, hp] using hdev
  have hεpos : 0 < ε := lt_of_le_of_lt (abs_nonneg (F start - 1)) (hFdev start hstart)
  have hεhalf : ε ≤ 1 / 2 := by linarith [hε, hθ1]
  have hFpos (t : ℝ) (ht : t ∈ Icc start finish) : 0 < F t := by
    have hdev := abs_lt.mp (hFdev t ht)
    linarith
  have hFupper (t : ℝ) (ht : t ∈ Icc start finish) : F t ≤ 1 + ε := by
    have hdev := abs_lt.mp (hFdev t ht)
    linarith
  have hclockNonzero (t : ℝ) (ht : t ∈ Icc start finish) : T' t ≠ 0 := by
    exact P.clock_nonzero (x t) (hreg t ht)
  obtain ⟨_, hclockMono, _, _⟩ :=
    clock_reparam_Icc (θ := T) (v := U) (θ' := T') (G := fun t => k * F t)
      h.ordered (fun t ht => (hdyn t ht).1)
      (fun t ht => hclockNonzero t ht) (fun t ht => (hdyn t ht).2)
  have hUc : ContinuousOn U (Icc start finish) := by
    intro t ht
    exact (hdyn t ht).2.continuousAt.continuousWithinAt
  have hTc : ContinuousOn T (Icc start finish) := by
    intro t ht
    exact (hdyn t ht).1.continuousAt.continuousWithinAt
  have hUderiv : ∀ t ∈ Ioo start finish, HasDerivAt U (k * F t * T' t) t := by
    intro t ht
    exact (hdyn t ⟨ht.1.le, ht.2.le⟩).2
  have hTderiv : ∀ t ∈ Ioo start finish, HasDerivAt T (T' t) t := by
    intro t ht
    exact (hdyn t ⟨ht.1.le, ht.2.le⟩).1
  obtain ⟨c, hc, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    U (fun t => k * F t * T' t) h.ordered hUc hUderiv
    T T' hTc hTderiv
  have hstateDiff : U finish - U start = k * F c * (T finish - T start) := by
    have hT'c : T' c ≠ 0 := hclockNonzero c ⟨hc.1.le, hc.2.le⟩
    apply mul_right_cancel₀ hT'c
    calc
      (U finish - U start) * T' c =
          (T finish - T start) * (k * F c * T' c) := hcmvt.symm
      _ = (k * F c * (T finish - T start)) * T' c := by ring
  have hratioAt (t : ℝ) : ratioAt N V (curve t) = k * T t / U t := by
    simp [ratioAt, swapRatio, T, U, k, clockAt, stateAt, abs_of_pos hk]
  have hcomparison {ta tb : ℝ} (hta : ta ∈ Icc start finish)
      (htb : tb ∈ Icc start finish)
      (hstate : U tb - U ta = k * F c * (T tb - T ta))
      (hTord : T ta < T tb)
      (hr : ratioAt N V (curve tb) ≤ 1 - θ) : θ / 2 * U tb ≤ U ta := by
    have hTaPos := hTpos ta hta
    have hTbPos := hTpos tb htb
    have hUaPos := hUpos ta hta
    have hUbPos := hUpos tb htb
    have hratio : k * T tb / U tb ≤ 1 - θ := by
      rw [← hratioAt tb]
      exact hr
    have hratioMul : k * T tb ≤ (1 - θ) * U tb :=
      (div_le_iff₀ hUbPos).mp hratio
    have hcoeff : (1 + ε) * (1 - θ) ≤ 1 - θ / 2 := by
      nlinarith [mul_nonneg hεpos.le hθ.le]
    have hmove : U tb - U ta ≤ (1 - θ / 2) * U tb := by
      have hfac : k * F c ≤ k * (1 + ε) :=
        mul_le_mul_of_nonneg_left (hFupper c ⟨hc.1.le, hc.2.le⟩) hk.le
      have hdelta : 0 ≤ T tb - T ta := sub_nonneg.mpr hTord.le
      have hstep : k * F c * (T tb - T ta) ≤ (1 + ε) * (k * T tb) := by
        calc
          k * F c * (T tb - T ta) ≤ (k * (1 + ε)) * (T tb - T ta) :=
            mul_le_mul_of_nonneg_right hfac hdelta
          _ ≤ (k * (1 + ε)) * T tb :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hk.le (by linarith))
          _ = (1 + ε) * (k * T tb) := by ring
      have hratioScaled := mul_le_mul_of_nonneg_left hratioMul (by linarith : 0 ≤ 1 + ε)
      have hcoeffScaled := mul_le_mul_of_nonneg_right hcoeff hUbPos.le
      have hmove' : U tb - U ta ≤ (1 - θ / 2) * U tb := by
        calc
          U tb - U ta = k * F c * (T tb - T ta) := hstate
          _ ≤ (1 + ε) * (k * T tb) := hstep
          _ ≤ (1 + ε) * ((1 - θ) * U tb) := hratioScaled
          _ = ((1 + ε) * (1 - θ)) * U tb := by ring
          _ ≤ (1 - θ / 2) * U tb := hcoeffScaled
      exact hmove'
    nlinarith [hmove]
  rcases hclockMono with hmono | hanti
  · have hTorder : T start < T finish := hmono hstart hfinish h.ordered
    have hcmp := hcomparison hstart hfinish hstateDiff hTorder hf
    have hsmall : θ / 2 * U finish ≤ U start := hcmp
    have hUorder : U start < U finish := by
      have hprod : 0 < k * F c * (T finish - T start) :=
        mul_pos (mul_pos hk (hFpos c ⟨hc.1.le, hc.2.le⟩)) (sub_pos.mpr hTorder)
      rw [← hstateDiff] at hprod
      linarith
    have hratioLo : 1 ≤ U finish / U start :=
      (le_div_iff₀ (hUpos start hstart)).2 (by simpa using hUorder.le)
    have hratioHi : U finish / U start ≤ 2 / θ := by
      apply (div_le_iff₀ (hUpos start hstart)).2
      have hscale : 0 < 2 / θ := by positivity
      have hfactor : (2 / θ) * (θ / 2) = 1 := by
        field_simp [ne_of_gt hθ]
      have hmul := mul_le_mul_of_nonneg_left hsmall hscale.le
      calc
        U finish = 1 * U finish := by ring
        _ = ((2 / θ) * (θ / 2)) * U finish := by rw [hfactor]
        _ = (2 / θ) * (θ / 2 * U finish) := by ring
        _ ≤ (2 / θ) * U start := hmul
    constructor
    · exact le_trans (by linarith [hθ1] : θ / 2 ≤ 1) hratioLo
    · exact hratioHi
  · have hTorder : T finish < T start := hanti hstart hfinish h.ordered
    have hstateRev : U start - U finish = k * F c * (T start - T finish) := by
      calc
        U start - U finish = -(U finish - U start) := by ring
        _ = -(k * F c * (T finish - T start)) := by rw [hstateDiff]
        _ = k * F c * (T start - T finish) := by ring
    have hcmp := hcomparison hfinish hstart hstateRev hTorder hs
    have hratioLo : θ / 2 ≤ U finish / U start :=
      (le_div_iff₀ (hUpos start hstart)).2 hcmp
    have hratioHi : U finish / U start ≤ 1 :=
      (div_le_iff₀ (hUpos start hstart)).2 (by
        have hUorder : U finish ≤ U start := by
          have hprod : 0 < k * F c * (T start - T finish) :=
            mul_pos (mul_pos hk (hFpos c ⟨hc.1.le, hc.2.le⟩)) (sub_pos.mpr hTorder)
          rw [← hstateRev] at hprod
          linarith
        simpa using hUorder)
    have hone : 1 ≤ 2 / θ := (le_div_iff₀ hθ).2 (by linarith [hθ1])
    constructor
    · exact hratioLo
    · exact le_trans hratioHi hone

end Hilbert16.PowerAnnuli
