import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Pending.ComparableNegativeLength
import Hilbert16.PowerAnnuli.SwapBase
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# Comparable power-swap subarcs away from the root are short

For `k > 0` the comparable state `z = U/(|k|T)` satisfies `z_{log T} = F - z`
with `|F - 1| < ε`. Where `|log z| ≥ ρ` (with `ρ ≤ 1` and `ε ≤ ρ/4`) the right
side has absolute value at least `ρ/4`; on a subarc staying in that region
with `z ∈ [δ, 1/δ]` the sign is fixed, so the logarithmic clock length is at
most `4/(ρ δ)`.
Source: 10-terminal.tex:404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

private theorem comparable_positive_dynamics {ε : ℝ} (N : AnnulusData P ε)
    (hc : N.clockPower = 1) (hm : N.statePower = 0) (V : PolynomialVectorField)
    (hV : V.DegreeLE d) (curve : ℝ → Plane) (s : ℝ)
    (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hk : 0 < N.amplitude (A.parameter V))
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    HasDerivAt (fun t => Real.log (chartAlong P V curve t).1)
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
        (chartAlong P V curve s).1) s ∧
    HasDerivAt (fun t => (chartAlong P V curve t).2 /
        ((chartAlong P V curve t).1 * |N.amplitude (A.parameter V)|))
      ((N.factor.value (A.parameter V)
          (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
            (chartAlong P V curve s).2) 0 -
        (chartAlong P V curve s).2 /
          ((chartAlong P V curve s).1 * |N.amplitude (A.parameter V)|)) *
        (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
          (chartAlong P V curve s).1)) s := by
  obtain ⟨hτd, hud⟩ := chartAlong_hasDerivAt P V hV curve s hsol hs
  set x := Fin.append (A.parameter V) (planeCoordinates (curve s)) with hx
  set τ := (chartAlong P V curve s).1
  set u := (chartAlong P V curve s).2
  set k := N.amplitude (A.parameter V)
  set c := P.clockVelocity x
  set udot := fderiv ℝ (fun w : Plane =>
    (P.coordinate (Fin.append (A.parameter V) (planeCoordinates w))).2) (curve s)
      (V.toFun (curve s))
  set F := N.factor.value (A.parameter V)
    (N.profiles.value (A.parameter V) τ u) 0
  have hτpos : 0 < τ := P.positive_clock x hs
  have hupos : 0 < u := N.positive_state x hs
  have hk0 : k ≠ 0 := ne_of_gt hk
  have ha : 0 < |k| := abs_pos.mpr hk0
  have hθ : HasDerivAt (fun t => Real.log (chartAlong P V curve t).1) (c / τ) s := by
    simpa [c, τ] using hτd.log hτpos.ne'
  have hden : HasDerivAt (fun t => (chartAlong P V curve t).1 * |k|) (c * |k|) s := by
    simpa [c] using hτd.mul_const |k|
  have hfield : τ * udot = c * (k * τ * F) := by
    have hp : (fun j => x (Fin.castAdd 2 j)) = A.parameter V := by
      rw [hx]
      funext j
      simp
    have hid := N.identity x hs
    simp only at hid
    rw [hp, Prod.mk.eta, hm, hc] at hid
    simp only [Rat.cast_one, Real.rpow_eq_pow, Real.rpow_one, zpow_zero, mul_one] at hid
    have hfi := P.field_identity (A.parameter V) (curve s) hs
    simp only at hfi
    rw [← hx, A.recovery V hV, hid] at hfi
    simpa [τ, u, k, c, udot, F, chartAlong, hx, mul_assoc] using hfi
  have hquot := hud.fun_div hden (mul_ne_zero hτpos.ne' ha.ne')
  have hval :
      (udot * (τ * |k|) - u * (c * |k|)) / (τ * |k|) ^ 2 =
        (F - u / (τ * |k|)) * (c / τ) := by
    rw [abs_of_pos hk]
    field_simp [hτpos.ne', hk0]
    nlinarith [hfield]
  refine ⟨hθ, ?_⟩
  have hquot' : HasDerivAt
      (fun t => (chartAlong P V curve t).2 /
        ((chartAlong P V curve t).1 * |k|))
      ((udot * (τ * |k|) - u * (c * |k|)) / (τ * |k|) ^ 2) s := by
    simpa [τ, u, c, udot] using hquot
  rw [hval] at hquot'
  simpa [F, τ, u, k] using hquot'

/- Proof sketch. As in `comparable_negative_length`: with `θ t = log T(t)` and
`z t = U(t)/(|k|T(t))`, `comparable_negative_dynamics`-style differentiation
(here `k > 0`) gives `θ' ≠ 0` and `z' = (F - z) θ'`, and `clock_reparam_Icc`
gives `W` with `W (θ t) = z t`, `W' (θ t) = F t - z t`. Since `ratioAt = z⁻¹`,
the staying hypothesis gives `z t ∈ [δ, 1/δ]` and `|log z t| ≥ ρ`. By
continuity `log z` keeps one sign on the interval (intermediate value theorem),
so either `z ≥ e^ρ ≥ 1 + ρ` everywhere (then `z - F ≥ ρ - ε ≥ ρ/4`) or
`z ≤ e^{-ρ} ≤ 1 - ρ/2` everywhere (then `F - z ≥ ρ/2 - ε ≥ ρ/4`); here
`|F - 1| < ε` comes from `(N.bounds _ hx).2.2`. The mean value theorem for `W`
on `uIcc (θ start) (θ finish)` gives `(ρ/4) |Δθ| ≤ |Δz| ≤ 1/δ`. -/
theorem comparable_off_root_length {ε : ℝ} (N : AnnulusData P ε)
    (hc : N.clockPower = 1) (hm : N.statePower = 0) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hερ : ε ≤ ρ / 4)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) (hk : 0 < N.amplitude (A.parameter V))
    (hstay : ∀ t ∈ Icc start finish, δ ≤ ratioAt N V (curve t) ∧
      ratioAt N V (curve t) ≤ 1 / δ ∧ ρ ≤ |Real.log (ratioAt N V (curve t))|) :
    logLength P V curve start finish ≤ 4 / (ρ * δ) := by
  set k := N.amplitude (A.parameter V)
  set θ : ℝ → ℝ := fun t => Real.log (chartAlong P V curve t).1
  set θ' : ℝ → ℝ := fun t =>
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve t))) /
      (chartAlong P V curve t).1
  set z : ℝ → ℝ := fun t => (chartAlong P V curve t).2 /
    (|k| * (chartAlong P V curve t).1)
  set F : ℝ → ℝ := fun t => N.factor.value (A.parameter V)
    (N.profiles.value (A.parameter V) (chartAlong P V curve t).1
      (chartAlong P V curve t).2) 0
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hθ : ∀ t ∈ Icc start finish, HasDerivAt θ (θ' t) t := by
    intro t ht
    simpa [θ, θ'] using
      (comparable_positive_dynamics N hc hm V h.degree curve t (h.solution t) hk
        (h.admissible t ht)).1
  have hθ0 : ∀ t ∈ Icc start finish, θ' t ≠ 0 := by
    intro t ht
    dsimp [θ']
    apply div_ne_zero
    · exact P.clock_nonzero _ (h.admissible t ht)
    · exact (P.positive_clock _ (h.admissible t ht)).ne'
  have hz : ∀ t ∈ Icc start finish,
      HasDerivAt z ((F t - z t) * θ' t) t := by
    intro t ht
    simpa [z, F, θ', k, mul_comm] using
      (comparable_positive_dynamics N hc hm V h.degree curve t (h.solution t) hk
        (h.admissible t ht)).2
  have hFabs : ∀ t ∈ Icc start finish, |F t - 1| < ε := by
    intro t ht
    have hb := N.bounds _ (h.admissible t ht)
    simp only [append_castAdd_param] at hb
    obtain ⟨-, -, hb⟩ := hb
    have hb' : |F t - 1| < ε := by simpa [F, chartAlong] using hb
    exact hb'
  have hzpos : ∀ t ∈ Icc start finish, 0 < z t := by
    intro t ht
    dsimp [z]
    apply div_pos (N.positive_state _ (h.admissible t ht))
    exact mul_pos (abs_pos.mpr hk0) (P.positive_clock _ (h.admissible t ht))
  have hratio : ∀ t ∈ Icc start finish,
      z t = (ratioAt N V (curve t))⁻¹ := by
    intro t ht
    dsimp [z, ratioAt, swapRatio, k, chartAlong]
    have hτ := P.positive_clock _ (h.admissible t ht)
    have hu := N.positive_state _ (h.admissible t ht)
    simp only [append_castAdd_param]
    field_simp [hτ.ne', hu.ne', abs_pos.mpr hk0]
  have hlogz : ∀ t ∈ Icc start finish, ρ ≤ |Real.log (z t)| := by
    intro t ht
    rw [hratio t ht, Real.log_inv, abs_neg]
    exact (hstay t ht).2.2
  have hregion : ∀ t ∈ Icc start finish,
      1 + ρ ≤ z t ∨ z t ≤ 1 - ρ / 2 := by
    intro t ht
    have hp := hzpos t ht
    have hl := hlogz t ht
    by_cases hzle : z t ≤ 1
    · have hlogle : Real.log (z t) ≤ 0 := Real.log_nonpos (le_of_lt hp) hzle
      have habs : |Real.log (z t)| = -Real.log (z t) := abs_of_nonpos hlogle
      have hrecipLog : ρ ≤ Real.log ((z t)⁻¹) := by
        rw [Real.log_inv]
        rw [habs] at hl
        exact hl
      have hrecipBound : 1 + ρ ≤ (z t)⁻¹ := by
        have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
        rw [Real.log_inv] at hle
        linarith
      have hmul : (1 + ρ) * z t ≤ 1 := by
        calc
          (1 + ρ) * z t ≤ (z t)⁻¹ * z t :=
            mul_le_mul_of_nonneg_right hrecipBound (le_of_lt hp)
          _ = 1 := inv_mul_cancel₀ hp.ne'
      have hden : 0 < 1 + ρ := by linarith
      have hlow : z t ≤ 1 / (1 + ρ) := by
        apply (le_div_iff₀ hden).2
        simpa [mul_comm] using hmul
      have hsmall : 1 / (1 + ρ) ≤ 1 - ρ / 2 := by
        rw [div_le_iff₀ hden]
        have hprod := mul_nonneg (le_of_lt hρ) (show 0 ≤ 1 - ρ by linarith)
        nlinarith
      exact Or.inr (le_trans hlow hsmall)
    · have hzgt : 1 < z t := lt_of_not_ge hzle
      have hlogpos : 0 < Real.log (z t) := Real.log_pos hzgt
      have hloglow : ρ ≤ Real.log (z t) := by
        rw [abs_of_pos hlogpos] at hl
        exact hl
      have hle := Real.log_le_sub_one_of_pos hp
      exact Or.inl (by linarith)
  have hGabs : ∀ t ∈ Icc start finish, ρ / 4 ≤ |F t - z t| := by
    intro t ht
    rcases hregion t ht with hhigh | hlow
    · have hFhi : F t < 1 + ε := by
        have := (abs_lt.mp (hFabs t ht)).2
        linarith
      have hnonpos : F t - z t ≤ 0 := by linarith
      rw [abs_of_nonpos hnonpos]
      have : ρ / 4 ≤ z t - F t := by linarith [hερ]
      linarith
    · have hFlo : 1 - ε < F t := by
        have := (abs_lt.mp (hFabs t ht)).1
        linarith
      have hnonneg : 0 ≤ F t - z t := by linarith
      rw [abs_of_nonneg hnonneg]
      have : ρ / 4 ≤ F t - z t := by linarith [hερ]
      exact this
  obtain ⟨W, hmono, hleft, hder⟩ :=
    clock_reparam_Icc (θ := θ) (v := z) (θ' := θ') (G := fun t => F t - z t)
      h.ordered hθ hθ0 hz
  have hθcont : ContinuousOn θ (Icc start finish) := by
    intro t ht
    exact (hθ t ht).continuousAt.continuousWithinAt
  have hlength : (ρ / 4) * |θ finish - θ start| ≤ |z finish - z start| := by
    rcases hmono with hmono | hanti
    · have hab : θ start < θ finish :=
        hmono (left_mem_Icc.mpr h.ordered.le) (right_mem_Icc.mpr h.ordered.le) h.ordered
      have hWcont : ContinuousOn W (Icc (θ start) (θ finish)) := by
        intro x hx
        obtain ⟨t, ht, htx⟩ := intermediate_value_Icc h.ordered.le hθcont hx
        have hd := hder t ht
        rw [htx] at hd
        exact hd.continuousAt.continuousWithinAt
      have hWder : ∀ x ∈ Ioo (θ start) (θ finish),
          HasDerivAt W (deriv W x) x := by
        intro x hx
        obtain ⟨t, ht, htx⟩ := intermediate_value_Icc h.ordered.le hθcont ⟨hx.1.le, hx.2.le⟩
        have hts : t ∈ Ioo start finish := by
          constructor
          · rcases lt_or_eq_of_le ht.1 with hlt | heq
            · exact hlt
            · subst t
              linarith [hx.1, htx]
          · rcases lt_or_eq_of_le ht.2 with hlt | heq
            · exact hlt
            · subst t
              linarith [hx.2, htx]
        have hd : HasDerivAt W (F t - z t) x := by simpa [htx] using hder t ⟨hts.1.le, hts.2.le⟩
        have hdval : deriv W x = F t - z t := hd.deriv
        simpa [hdval] using hd
      obtain ⟨c, hc, hcslope⟩ := exists_hasDerivAt_eq_slope W (deriv W) hab hWcont hWder
      have hcpre : ∃ t ∈ Icc start finish, θ t = c :=
        intermediate_value_Icc h.ordered.le hθcont ⟨hc.1.le, hc.2.le⟩
      obtain ⟨t, ht, htc⟩ := hcpre
      have hderabs : ρ / 4 ≤ |deriv W c| := by
        have heq : deriv W c = F t - z t := by
          calc
            deriv W c = deriv W (θ t) := by rw [htc]
            _ = F t - z t := (hder t ht).deriv
        rw [heq]
        exact hGabs t ht
      have hdiv : ρ / 4 ≤ |W (θ finish) - W (θ start)| /
          (θ finish - θ start) := by
        rw [hcslope] at hderabs
        simpa [abs_div, abs_of_pos (sub_pos.mpr hab)] using hderabs
      have hmul := (le_div_iff₀ (sub_pos.mpr hab)).mp hdiv
      rw [hleft finish (right_mem_Icc.mpr h.ordered.le),
        hleft start (left_mem_Icc.mpr h.ordered.le)] at hmul
      calc
        (ρ / 4) * |θ finish - θ start| = (ρ / 4) * (θ finish - θ start) := by
          rw [abs_of_pos (sub_pos.mpr hab)]
        _ ≤ |z finish - z start| := hmul
    · have hab : θ finish < θ start :=
        hanti (left_mem_Icc.mpr h.ordered.le) (right_mem_Icc.mpr h.ordered.le) h.ordered
      have hWcont : ContinuousOn W (Icc (θ finish) (θ start)) := by
        intro x hx
        obtain ⟨t, ht, htx⟩ := intermediate_value_Icc' h.ordered.le hθcont hx
        have hd := hder t ht
        rw [htx] at hd
        exact hd.continuousAt.continuousWithinAt
      have hWder : ∀ x ∈ Ioo (θ finish) (θ start),
          HasDerivAt W (deriv W x) x := by
        intro x hx
        obtain ⟨t, ht, htx⟩ := intermediate_value_Icc' h.ordered.le hθcont ⟨hx.1.le, hx.2.le⟩
        have hts : t ∈ Ioo start finish := by
          constructor
          · rcases lt_or_eq_of_le ht.1 with hlt | heq
            · exact hlt
            · subst t
              linarith [hx.2, htx]
          · rcases lt_or_eq_of_le ht.2 with hlt | heq
            · exact hlt
            · subst t
              linarith [hx.1, htx]
        have hd : HasDerivAt W (F t - z t) x := by simpa [htx] using hder t ⟨hts.1.le, hts.2.le⟩
        have hdval : deriv W x = F t - z t := hd.deriv
        simpa [hdval] using hd
      obtain ⟨c, hc, hcslope⟩ := exists_hasDerivAt_eq_slope W (deriv W) hab hWcont hWder
      have hcpre : ∃ t ∈ Icc start finish, θ t = c :=
        intermediate_value_Icc' h.ordered.le hθcont ⟨hc.1.le, hc.2.le⟩
      obtain ⟨t, ht, htc⟩ := hcpre
      have hderabs : ρ / 4 ≤ |deriv W c| := by
        have heq : deriv W c = F t - z t := by
          calc
            deriv W c = deriv W (θ t) := by rw [htc]
            _ = F t - z t := (hder t ht).deriv
        rw [heq]
        exact hGabs t ht
      have hdiv : ρ / 4 ≤ |W (θ start) - W (θ finish)| /
          (θ start - θ finish) := by
        rw [hcslope] at hderabs
        simpa [abs_div, abs_of_pos (sub_pos.mpr hab)] using hderabs
      have hmul := (le_div_iff₀ (sub_pos.mpr hab)).mp hdiv
      rw [hleft start (left_mem_Icc.mpr h.ordered.le),
        hleft finish (right_mem_Icc.mpr h.ordered.le)] at hmul
      calc
        (ρ / 4) * |θ finish - θ start| = (ρ / 4) * (θ start - θ finish) := by
          rw [abs_of_neg (sub_neg.mpr hab)]
          ring
        _ ≤ |z finish - z start| := by
          simpa only [abs_sub_comm] using hmul
  have hr0 : δ ≤ ratioAt N V (curve start) := (hstay start (left_mem_Icc.mpr h.ordered.le)).1
  have hr1 : δ ≤ ratioAt N V (curve finish) := (hstay finish (right_mem_Icc.mpr h.ordered.le)).1
  have hr0u : ratioAt N V (curve start) ≤ 1 / δ :=
    (hstay start (left_mem_Icc.mpr h.ordered.le)).2.1
  have hr1u : ratioAt N V (curve finish) ≤ 1 / δ :=
    (hstay finish (right_mem_Icc.mpr h.ordered.le)).2.1
  have hrecip (r : ℝ) (hr : δ ≤ r) (hru : r ≤ 1 / δ) :
      δ ≤ r⁻¹ ∧ r⁻¹ ≤ 1 / δ := by
    have hrpos : 0 < r := lt_of_lt_of_le hδ hr
    constructor
    · have hh := one_div_le_one_div_of_le hrpos hru
      simpa [one_div] using hh
    · simpa [one_div] using one_div_le_one_div_of_le hδ hr
  have hzstart : δ ≤ z start ∧ z start ≤ 1 / δ := by
    rw [hratio start (left_mem_Icc.mpr h.ordered.le)]
    exact hrecip _ hr0 hr0u
  have hzfinish : δ ≤ z finish ∧ z finish ≤ 1 / δ := by
    rw [hratio finish (right_mem_Icc.mpr h.ordered.le)]
    exact hrecip _ hr1 hr1u
  have hzdiff : |z finish - z start| ≤ 1 / δ := by
    rw [abs_le]
    constructor <;> linarith [hzstart.1, hzstart.2, hzfinish.1, hzfinish.2]
  have hθeq : logLength P V curve start finish = |θ finish - θ start| := rfl
  rw [hθeq]
  calc
    |θ finish - θ start| ≤ |z finish - z start| / (ρ / 4) := by
      have hρ4 : 0 < ρ / 4 := by positivity
      apply (le_div_iff₀ hρ4).2
      simpa [mul_comm] using hlength
    _ = (4 / ρ) * |z finish - z start| := by
      field_simp [ne_of_gt hρ]
    _ ≤ (4 / ρ) * (1 / δ) := by
      have hcoef : 0 ≤ 4 / ρ := by positivity
      exact mul_le_mul_of_nonneg_left hzdiff hcoef
    _ = 4 / (ρ * δ) := by field_simp [ne_of_gt hρ, ne_of_gt hδ]

end Hilbert16.PowerAnnuli
