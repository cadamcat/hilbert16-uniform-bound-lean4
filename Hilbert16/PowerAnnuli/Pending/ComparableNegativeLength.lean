import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.SwapBase
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# Comparable power-swap subarcs with negative amplitude are short

For `k < 0` the comparable state `z = U/(|k|T)` satisfies
`z_{log T} = -F - z ≤ -1/2`, so a subarc whose end ratios lie in `[δ, 1/δ]`
has logarithmic clock length at most `2/δ`.
Source: 10-terminal.tex:404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

private theorem comparable_negative_dynamics {ε : ℝ} (N : AnnulusData P ε)
    (hc : N.clockPower = 1) (hm : N.statePower = 0) (V : PolynomialVectorField)
    (hV : V.DegreeLE d) (curve : ℝ → Plane) (s : ℝ)
    (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hk : N.amplitude (A.parameter V) < 0)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    HasDerivAt (fun t => Real.log (chartAlong P V curve t).1)
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
        (chartAlong P V curve s).1) s ∧
    HasDerivAt (fun t => (chartAlong P V curve t).2 /
        ((chartAlong P V curve t).1 * |N.amplitude (A.parameter V)|))
      ((-N.factor.value (A.parameter V)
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
  have hk0 : k ≠ 0 := ne_of_lt hk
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
        (-F - u / (τ * |k|)) * (c / τ) := by
    rw [abs_of_neg hk]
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

/- Proof sketch. Put `θ t = log T(t)` and `z t = U(t) / (|k| T(t))`, where
`(T(t), U(t)) = chartAlong P V curve t` and `k = N.amplitude (A.parameter V) < 0`.
Differentiating the chart and using `P.field_identity` with `N.identity` gives
`θ' = clockVelocity / T` and `z' = (-F - z) θ'`. Reparametrization by `θ`
produces a function `W` with `W (θ t) = z t` and `W' (θ t) = -F(t) - z(t)`.
The factor bound and `ε ≤ 1/2` give `F(t) > 1/2`, while `z(t) > 0`, so the
mean value theorem gives `|Δθ| ≤ 2 |Δz|`. Since `ratioAt = z⁻¹`, comparable
end ratios put both endpoint values of `z` in `[δ, 1/δ]`, hence
`|Δz| ≤ 1/δ`. -/
theorem comparable_negative_length {ε : ℝ} (hε : ε ≤ 1 / 2) (N : AnnulusData P ε)
    (hc : N.clockPower = 1) (hm : N.statePower = 0) {δ : ℝ} (hδ : 0 < δ)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) (hk : N.amplitude (A.parameter V) < 0)
    (hcl : comparableClass δ (ratioAt N V (curve start)) (ratioAt N V (curve finish))) :
    logLength P V curve start finish ≤ 2 / δ := by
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
  have hk0 : k ≠ 0 := ne_of_lt hk
  have hθ : ∀ t ∈ Icc start finish, HasDerivAt θ (θ' t) t := by
    intro t ht
    simpa [θ, θ'] using
      (comparable_negative_dynamics N hc hm V h.degree curve t (h.solution t) hk
        (h.admissible t ht)).1
  have hθ0 : ∀ t ∈ Icc start finish, θ' t ≠ 0 := by
    intro t ht
    dsimp [θ']
    apply div_ne_zero
    · exact P.clock_nonzero _ (h.admissible t ht)
    · exact (P.positive_clock _ (h.admissible t ht)).ne'
  have hz : ∀ t ∈ Icc start finish,
      HasDerivAt z ((-F t - z t) * θ' t) t := by
    intro t ht
    simpa [z, F, θ', k, mul_comm] using
      (comparable_negative_dynamics N hc hm V h.degree curve t (h.solution t) hk
        (h.admissible t ht)).2
  have hF : ∀ t ∈ Icc start finish, 1 / 2 < F t := by
    intro t ht
    have hb := N.bounds _ (h.admissible t ht)
    simp only [append_castAdd_param] at hb
    obtain ⟨-, -, hb⟩ := hb
    have hb' : |F t - 1| < ε := by simpa [F, chartAlong] using hb
    have hlow := (abs_lt.mp hb').1
    linarith
  have hzpos : ∀ t ∈ Icc start finish, 0 < z t := by
    intro t ht
    dsimp [z]
    apply div_pos (N.positive_state _ (h.admissible t ht))
    exact mul_pos (abs_pos.mpr hk0) (P.positive_clock _ (h.admissible t ht))
  set G : ℝ → ℝ := fun t => -F t - z t
  have hG : ∀ t ∈ Icc start finish, G t < -1 / 2 := by
    intro t ht
    dsimp [G]
    linarith [hF t ht, hzpos t ht]
  obtain ⟨W, hmono, hleft, hder⟩ :=
    clock_reparam_Icc (θ := θ) (v := z) (θ' := θ') (G := G) h.ordered hθ hθ0 hz
  have hθcont : ContinuousOn θ (Icc start finish) := by
    intro t ht
    exact (hθ t ht).continuousAt.continuousWithinAt
  have hlength : |θ finish - θ start| ≤ 2 * |z finish - z start| := by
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
        have hd : HasDerivAt W (G t) x := by simpa [htx] using hder t ⟨hts.1.le, hts.2.le⟩
        have hdval : deriv W x = G t := hd.deriv
        simpa [hdval] using hd
      obtain ⟨c, hc, hcslope⟩ := exists_hasDerivAt_eq_slope W (deriv W) hab hWcont hWder
      have hcpre : ∃ t ∈ Icc start finish, θ t = c :=
        intermediate_value_Icc h.ordered.le hθcont ⟨hc.1.le, hc.2.le⟩
      obtain ⟨t, ht, htc⟩ := hcpre
      have hderneg : deriv W c < -1 / 2 := by
        calc
          deriv W c = deriv W (θ t) := by rw [htc]
          _ = G t := (hder t ht).deriv
          _ < -1 / 2 := hG t ht
      have hslope : (W (θ finish) - W (θ start)) /
          (θ finish - θ start) < -1 / 2 := by
        rw [← hcslope]
        exact hderneg
      have hmul : W (θ finish) - W (θ start) < -1 / 2 * (θ finish - θ start) :=
        (div_lt_iff₀ (sub_pos.mpr hab)).mp hslope
      rw [hleft finish (right_mem_Icc.mpr h.ordered.le),
        hleft start (left_mem_Icc.mpr h.ordered.le)] at hmul
      rw [abs_of_pos (sub_pos.mpr hab), abs_of_neg (by linarith : z finish - z start < 0)]
      linarith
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
        have hd : HasDerivAt W (G t) x := by simpa [htx] using hder t ⟨hts.1.le, hts.2.le⟩
        have hdval : deriv W x = G t := hd.deriv
        simpa [hdval] using hd
      obtain ⟨c, hc, hcslope⟩ := exists_hasDerivAt_eq_slope W (deriv W) hab hWcont hWder
      have hcpre : ∃ t ∈ Icc start finish, θ t = c :=
        intermediate_value_Icc' h.ordered.le hθcont ⟨hc.1.le, hc.2.le⟩
      obtain ⟨t, ht, htc⟩ := hcpre
      have hderneg : deriv W c < -1 / 2 := by
        calc
          deriv W c = deriv W (θ t) := by rw [htc]
          _ = G t := (hder t ht).deriv
          _ < -1 / 2 := hG t ht
      have hslope : (W (θ start) - W (θ finish)) /
          (θ start - θ finish) < -1 / 2 := by
        rw [← hcslope]
        exact hderneg
      have hmul : W (θ start) - W (θ finish) < -1 / 2 * (θ start - θ finish) :=
        (div_lt_iff₀ (sub_pos.mpr hab)).mp hslope
      rw [hleft start (left_mem_Icc.mpr h.ordered.le),
        hleft finish (right_mem_Icc.mpr h.ordered.le)] at hmul
      rw [abs_of_neg (sub_neg.mpr hab), abs_of_pos (by linarith : 0 < z finish - z start)]
      linarith
  have hr0 : δ ≤ ratioAt N V (curve start) := by
    exact le_trans hcl.1 (min_le_left _ _)
  have hr1 : δ ≤ ratioAt N V (curve finish) := by
    exact le_trans hcl.1 (min_le_right _ _)
  have hr0u : ratioAt N V (curve start) ≤ 1 / δ :=
    le_trans (le_max_left _ _) hcl.2
  have hr1u : ratioAt N V (curve finish) ≤ 1 / δ :=
    le_trans (le_max_right _ _) hcl.2
  have hrecip (r : ℝ) (hr : δ ≤ r) (hru : r ≤ 1 / δ) :
      δ ≤ r⁻¹ ∧ r⁻¹ ≤ 1 / δ := by
    have hrpos : 0 < r := lt_of_lt_of_le hδ hr
    constructor
    · have hh := one_div_le_one_div_of_le hrpos hru
      simpa [one_div] using hh
    · simpa [one_div] using one_div_le_one_div_of_le hδ hr
  have hzstart : δ ≤ z start ∧ z start ≤ 1 / δ := by
    have hratio : z start = (ratioAt N V (curve start))⁻¹ := by
      dsimp [z, ratioAt, swapRatio, k, chartAlong]
      have hτ := P.positive_clock _ (h.admissible start (left_mem_Icc.mpr h.ordered.le))
      have hu := N.positive_state _ (h.admissible start (left_mem_Icc.mpr h.ordered.le))
      simp only [append_castAdd_param]
      field_simp [hτ.ne', hu.ne', abs_pos.mpr hk0]
    rw [hratio]
    exact hrecip _ hr0 hr0u
  have hzfinish : δ ≤ z finish ∧ z finish ≤ 1 / δ := by
    have hratio : z finish = (ratioAt N V (curve finish))⁻¹ := by
      dsimp [z, ratioAt, swapRatio, k, chartAlong]
      have hτ := P.positive_clock _ (h.admissible finish (right_mem_Icc.mpr h.ordered.le))
      have hu := N.positive_state _ (h.admissible finish (right_mem_Icc.mpr h.ordered.le))
      simp only [append_castAdd_param]
      field_simp [hτ.ne', hu.ne', abs_pos.mpr hk0]
    rw [hratio]
    exact hrecip _ hr1 hr1u
  have hzdiff : |z finish - z start| ≤ 1 / δ := by
    rw [abs_le]
    constructor <;> linarith [hzstart.1, hzstart.2, hzfinish.1, hzfinish.2]
  have hθeq : logLength P V curve start finish = |θ finish - θ start| := rfl
  rw [hθeq]
  calc
    |θ finish - θ start| ≤ 2 * |z finish - z start| := hlength
    _ ≤ 2 * (1 / δ) := by nlinarith [hzdiff]
    _ = 2 / δ := by ring

end Hilbert16.PowerAnnuli
