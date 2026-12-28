import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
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
# State ratios of power-swap subarcs with negative amplitude

For `k < 0` the state `U` decreases in the clock `T`, and
`dU/dT = k F` with `F ≤ 3/2` bounds the drop by `(3/2) |k| T ≤ 2 M U` at the
end with larger clock when the ratio `|k| T / U` is at most `M` there.
Source: 10-terminal.tex:378-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

private theorem decreasing_gap_bound {f : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hderiv : ∀ x ∈ Set.Icc a b, ∃ d, -C ≤ d ∧ d ≤ 0 ∧ HasDerivAt f d x) :
    0 ≤ f a - f b ∧ f a - f b ≤ C * (b - a) := by
  have hcont : ContinuousOn f (Set.Icc a b) := by
    intro x hx
    obtain ⟨d, -, -, hdx⟩ := hderiv x hx
    exact hdx.continuousAt.continuousWithinAt
  have hopen : ∀ x ∈ Set.Ioo a b, HasDerivAt f (deriv f x) x := by
    intro x hx
    obtain ⟨d, -, -, hdx⟩ := hderiv x ⟨hx.1.le, hx.2.le⟩
    exact hdx.congr_deriv hdx.deriv.symm
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab hcont hopen
  obtain ⟨d, hdlo, hdhi, hdx⟩ := hderiv c ⟨hc.1.le, hc.2.le⟩
  have hs : (f b - f a) / (b - a) = d := by
    rw [← hslope]
    exact hdx.deriv
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hdivlo : -C ≤ (f b - f a) / (b - a) := by rw [hs]; exact hdlo
  have hdivhi : (f b - f a) / (b - a) ≤ 0 := by rw [hs]; exact hdhi
  have hlow : -C * (b - a) ≤ f b - f a := (le_div_iff₀ hpos).mp hdivlo
  have hhigh : f b - f a ≤ 0 := by simpa using (div_le_iff₀ hpos).mp hdivhi
  constructor <;> nlinarith

private theorem swapNegative_clock_derivatives {ε : ℝ} (N : AnnulusData P ε)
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
  obtain ⟨hτd, hud⟩ := chartAlong_hasDerivAt P V hV curve s hsol hs
  set x := Fin.append (A.parameter V) (planeCoordinates (curve s)) with hx
  have hp : (fun j => x (Fin.castAdd 2 j)) = A.parameter V := by
    rw [hx]
    funext j
    simp
  have hid := N.identity x hs
  simp only at hid
  rw [hp, Prod.mk.eta, hm, hc] at hid
  simp only [Rat.cast_one, zpow_zero, mul_one] at hid
  have hfi := P.field_identity (A.parameter V) (curve s) hs
  simp only at hfi
  rw [← hx, A.recovery V hV, hid] at hfi
  have hτx : (chartAlong P V curve s).1 = (P.coordinate x).1 := rfl
  have hux : (chartAlong P V curve s).2 = (P.coordinate x).2 := rfl
  constructor
  · simpa [clockAt, chartAlong] using hτd
  · have hτpos : 0 < (chartAlong P V curve s).1 := by
      rw [hτx]
      exact P.positive_clock x hs
    have hstate : HasDerivAt (fun t => stateAt P V (curve t))
        (fderiv ℝ (fun w : Plane => (P.coordinate (Fin.append (A.parameter V)
          (planeCoordinates w))).2) (curve s) (V.toFun (curve s))) s := by
      simpa [stateAt, chartAlong] using hud
    have hfi' : (chartAlong P V curve s).1 *
        fderiv ℝ (fun w : Plane => (P.coordinate (Fin.append (A.parameter V)
          (planeCoordinates w))).2) (curve s) (V.toFun (curve s)) =
        P.clockVelocity x * (N.amplitude (A.parameter V) * (chartAlong P V curve s).1 *
          N.factor.value (A.parameter V)
            (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
              (chartAlong P V curve s).2) 0) := by
      simpa [hτx, hux, mul_assoc] using hfi
    have hderivEq : fderiv ℝ (fun w : Plane =>
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates w))).2)
        (curve s) (V.toFun (curve s)) =
        N.amplitude (A.parameter V) *
          N.factor.value (A.parameter V)
            (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
              (chartAlong P V curve s).2) 0 * P.clockVelocity x := by
      field_simp [hτpos.ne'] at hfi'
      nlinarith [hfi']
    convert hstate using 1
    rw [hderivEq]
    simp [clockAt, stateAt, chartAlong, mul_assoc]

/- Proof sketch. `swap_clock_dynamics` on `Icc start finish` (using `h.solution`,
`h.admissible`, `h.degree`) and `TerminalAnnuli.clock_reparam_Icc` with
`θ = clockAt P V ∘ curve`, `v = stateAt P V ∘ curve`, `G = k F` give `W` with
`W (T t) = U t`, `W' = k F ∈ [-(3/2)|k|, -(1/2)|k|]` (from `(N.bounds _ hx).2.2`,
`ε ≤ 1/2`) on the clock image. Let `a, b` be the ends with smaller and larger
clock. Mean value: `0 ≤ U_a - U_b ≤ (3/2)|k| (T_b - T_a) ≤ (3/2) |k| T_b
= (3/2) r_b U_b ≤ 2 M U_b` (`ratioAt = |k| T / U`). Hence both quotients
of the end states lie in `[(1 + 2M)⁻¹, 1 + 2M]`. -/
theorem swap_negative_state_ratio {ε : ℝ} (hε : ε ≤ 1 / 2) (N : AnnulusData P ε)
    (hc : N.clockPower = 1) (hm : N.statePower = 0) {M : ℝ} (hM : 0 ≤ M)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) (hk : N.amplitude (A.parameter V) < 0)
    (hs : ratioAt N V (curve start) ≤ M) (hf : ratioAt N V (curve finish) ≤ M) :
    (1 + 2 * M)⁻¹ ≤ stateAt P V (curve finish) / stateAt P V (curve start) ∧
      stateAt P V (curve finish) / stateAt P V (curve start) ≤ 1 + 2 * M := by
  let θ : ℝ → ℝ := fun t => clockAt P V (curve t)
  let v : ℝ → ℝ := fun t => stateAt P V (curve t)
  let θ' : ℝ → ℝ := fun t =>
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve t)))
  let F : ℝ → ℝ := fun t => N.factor.value (A.parameter V)
    (N.profiles.value (A.parameter V) (clockAt P V (curve t)) (stateAt P V (curve t))) 0
  let G : ℝ → ℝ := fun t => N.amplitude (A.parameter V) * F t
  have hreg : ∀ t ∈ Set.Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve t)) ∈ P.region := h.admissible
  have hθ : ∀ t ∈ Set.Icc start finish, HasDerivAt θ (θ' t) t := by
    intro t ht
    have hd := swapNegative_clock_derivatives N hc hm V h.degree curve t
      (h.solution t) (hreg t ht)
    simpa [θ, θ'] using hd.1
  have hθ0 : ∀ t ∈ Set.Icc start finish, θ' t ≠ 0 := by
    intro t ht
    exact P.clock_nonzero _ (hreg t ht)
  have hv : ∀ t ∈ Set.Icc start finish, HasDerivAt v (G t * θ' t) t := by
    intro t ht
    have hd := swapNegative_clock_derivatives N hc hm V h.degree curve t
      (h.solution t) (hreg t ht)
    simpa [v, G, F, θ', mul_assoc] using hd.2
  obtain ⟨W, hmono, hWleft, hWderiv⟩ :=
    clock_reparam_Icc h.ordered hθ hθ0 hv
  have hθcont : ContinuousOn θ (Set.Icc start finish) := by
    intro t ht
    exact (hθ t ht).continuousAt.continuousWithinAt
  have hclock_ne : θ start ≠ θ finish := by
    intro heq
    rcases hmono with hmono | hanti
    · exact (ne_of_lt (hmono (left_mem_Icc.mpr h.ordered.le)
        (right_mem_Icc.mpr h.ordered.le) h.ordered)) heq
    · exact (ne_of_gt (hanti (left_mem_Icc.mpr h.ordered.le)
        (right_mem_Icc.mpr h.ordered.le) h.ordered)) heq
  let Tlo := min (θ start) (θ finish)
  let Thi := max (θ start) (θ finish)
  have hTlohi : Tlo < Thi := by
    rcases lt_or_gt_of_ne hclock_ne with hforward | hbackward
    · simpa [Tlo, Thi, min_eq_left hforward.le, max_eq_right hforward.le] using hforward
    · simpa [Tlo, Thi, min_eq_right hbackward.le, max_eq_left hbackward.le] using hbackward
  have hclockRange : ∀ x ∈ Set.Icc Tlo Thi, ∃ t ∈ Set.Icc start finish, θ t = x := by
    intro x hx
    rcases lt_or_gt_of_ne hclock_ne with hforward | hbackward
    · have hleft : θ start ≤ x := by simpa [Tlo, hforward.le] using hx.1
      have hright : x ≤ θ finish := by simpa [Thi, hforward.le] using hx.2
      obtain ⟨t, ht, htx⟩ := intermediate_value_Icc h.ordered.le hθcont ⟨hleft, hright⟩
      exact ⟨t, ht, htx⟩
    · have hleft : θ finish ≤ x := by simpa [Tlo, hbackward.le] using hx.1
      have hright : x ≤ θ start := by simpa [Thi, hbackward.le] using hx.2
      obtain ⟨t, ht, htx⟩ := intermediate_value_Icc' h.ordered.le hθcont ⟨hleft, hright⟩
      exact ⟨t, ht, htx⟩
  have hWbounds : ∀ x ∈ Set.Icc Tlo Thi,
      ∃ d, -((3 / 2 : ℝ) * |N.amplitude (A.parameter V)|) ≤ d ∧ d ≤ 0 ∧
        HasDerivAt W d x := by
    intro x hx
    obtain ⟨t, ht, htx⟩ := hclockRange x hx
    have hfactor := (N.bounds _ (hreg t ht)).2.2
    have hfactor' : |F t - 1| < ε := by
      simpa [F, clockAt, stateAt, TerminalAnnuli.append_castAdd_param] using hfactor
    have hfactorLow : 0 < F t := by
      have h := (abs_lt.mp hfactor').1
      linarith [hε]
    have hfactorHigh : F t ≤ 3 / 2 := by
      have h := (abs_lt.mp hfactor').2
      linarith [hε]
    have hderivW := hWderiv t ht
    have hkabs : |N.amplitude (A.parameter V)| = -N.amplitude (A.parameter V) :=
      abs_of_neg hk
    refine ⟨G t, ?_, ?_, ?_⟩
    · calc
        -((3 / 2 : ℝ) * |N.amplitude (A.parameter V)|) =
            N.amplitude (A.parameter V) * (3 / 2 : ℝ) := by rw [hkabs]; ring
        _ ≤ N.amplitude (A.parameter V) * F t :=
            mul_le_mul_of_nonpos_left hfactorHigh hk.le
    · exact mul_nonpos_of_nonpos_of_nonneg hk.le hfactorLow.le
    · simpa [G, F, htx] using hderivW
  have hgap := decreasing_gap_bound (f := W) (C := (3 / 2 : ℝ) *
    |N.amplitude (A.parameter V)|) hTlohi hWbounds
  have hstatePos : ∀ t ∈ Set.Icc start finish, 0 < v t := by
    intro t ht
    simpa [v, stateAt] using N.positive_state _ (hreg t ht)
  have hclockPos : ∀ t ∈ Set.Icc start finish, 0 < θ t := by
    intro t ht
    simpa [θ, clockAt] using P.positive_clock _ (hreg t ht)
  rcases lt_or_gt_of_ne hclock_ne with hforward | hbackward
  · have hWa := hWleft start (left_mem_Icc.mpr h.ordered.le)
    have hWb := hWleft finish (right_mem_Icc.mpr h.ordered.le)
    have hUa : 0 < v start := hstatePos start (left_mem_Icc.mpr h.ordered.le)
    have hUb : 0 < v finish := hstatePos finish (right_mem_Icc.mpr h.ordered.le)
    have hta : 0 < θ start := hclockPos start (left_mem_Icc.mpr h.ordered.le)
    have htb : 0 < θ finish := hclockPos finish (right_mem_Icc.mpr h.ordered.le)
    have hratio : |N.amplitude (A.parameter V)| * θ finish / v finish ≤ M := by
      simpa [ratioAt, swapRatio, θ, v, clockAt, stateAt,
        TerminalAnnuli.append_castAdd_param, abs_of_neg hk] using hf
    have hratioMul : |N.amplitude (A.parameter V)| * θ finish ≤ M * v finish :=
      (div_le_iff₀ hUb).mp hratio
    have hdiff : v start - v finish ≤ 2 * M * v finish := by
      have hgap' : v start - v finish ≤
          (3 / 2 : ℝ) * |N.amplitude (A.parameter V)| * (θ finish - θ start) := by
        simpa [Tlo, Thi, min_eq_left hforward.le, max_eq_right hforward.le, hWa, hWb,
          θ, mul_assoc] using hgap.2
      calc
        v start - v finish ≤
            (3 / 2 : ℝ) * |N.amplitude (A.parameter V)| * (θ finish - θ start) := hgap'
        _ ≤ (3 / 2 : ℝ) * |N.amplitude (A.parameter V)| * θ finish := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (3 / 2 : ℝ) * M * v finish := by
          have := mul_le_mul_of_nonneg_left hratioMul (by norm_num : (0 : ℝ) ≤ 3 / 2)
          nlinarith
        _ ≤ 2 * M * v finish := by
          nlinarith [mul_nonneg hM hUb.le]
    have hUorder : v finish ≤ v start := by
      have hgap' : 0 ≤ v start - v finish := by
        simpa [Tlo, Thi, min_eq_left hforward.le, max_eq_right hforward.le, hWa, hWb] using hgap.1
      linarith
    have hUloBound : v start ≤ (1 + 2 * M) * v finish := by nlinarith [hdiff]
    constructor
    · have hCpos : 0 < 1 + 2 * M := by linarith
      have hlow : (1 + 2 * M)⁻¹ ≤ v finish / v start := by
        rw [le_div_iff₀ hUa]
        calc
          (1 + 2 * M)⁻¹ * v start ≤ (1 + 2 * M)⁻¹ * ((1 + 2 * M) * v finish) :=
            mul_le_mul_of_nonneg_left hUloBound (inv_nonneg.mpr hCpos.le)
          _ = v finish := by field_simp [hCpos.ne']
      simpa [θ, v] using hlow
    · have hC : 1 ≤ 1 + 2 * M := by linarith
      have hq : v finish / v start ≤ 1 := by
        apply (div_le_iff₀ hUa).2
        simpa using hUorder
      have hq' : v finish / v start ≤ 1 + 2 * M := le_trans hq hC
      simpa [θ, v] using hq'
  · have hWa := hWleft finish (right_mem_Icc.mpr h.ordered.le)
    have hWb := hWleft start (left_mem_Icc.mpr h.ordered.le)
    have hUlo : 0 < v finish := hstatePos finish (right_mem_Icc.mpr h.ordered.le)
    have hUhi : 0 < v start := hstatePos start (left_mem_Icc.mpr h.ordered.le)
    have hTloPos : 0 < θ finish := hclockPos finish (right_mem_Icc.mpr h.ordered.le)
    have hThiPos : 0 < θ start := hclockPos start (left_mem_Icc.mpr h.ordered.le)
    have hratio : |N.amplitude (A.parameter V)| * θ start / v start ≤ M := by
      simpa [ratioAt, swapRatio, θ, v, clockAt, stateAt,
        TerminalAnnuli.append_castAdd_param, abs_of_neg hk] using hs
    have hratioMul : |N.amplitude (A.parameter V)| * θ start ≤ M * v start :=
      (div_le_iff₀ hUhi).mp hratio
    have hdiff : v finish - v start ≤ 2 * M * v start := by
      have hgap' : v finish - v start ≤
          (3 / 2 : ℝ) * |N.amplitude (A.parameter V)| * (θ start - θ finish) := by
        simpa [Tlo, Thi, min_eq_right hbackward.le, max_eq_left hbackward.le, hWa, hWb,
          θ, mul_assoc] using hgap.2
      calc
        v finish - v start ≤
            (3 / 2 : ℝ) * |N.amplitude (A.parameter V)| * (θ start - θ finish) := hgap'
        _ ≤ (3 / 2 : ℝ) * |N.amplitude (A.parameter V)| * θ start := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (3 / 2 : ℝ) * M * v start := by
          have := mul_le_mul_of_nonneg_left hratioMul (by norm_num : (0 : ℝ) ≤ 3 / 2)
          nlinarith
        _ ≤ 2 * M * v start := by
          nlinarith [mul_nonneg hM hUhi.le]
    have hUorder : v start ≤ v finish := by
      have hgap' : 0 ≤ v finish - v start := by
        simpa [Tlo, Thi, min_eq_right hbackward.le, max_eq_left hbackward.le, hWa, hWb] using hgap.1
      linarith
    constructor
    · have hC : 1 ≤ 1 + 2 * M := by linarith
      have hq : 1 ≤ v finish / v start := (one_le_div hUhi).2 hUorder
      have hCinv : (1 + 2 * M)⁻¹ ≤ 1 := by
        exact inv_le_one_of_one_le₀ hC
      have hq' : (1 + 2 * M)⁻¹ ≤ v finish / v start := le_trans hCinv hq
      simpa [θ, v] using hq'
    · have hCpos : 0 < 1 + 2 * M := by linarith
      have hq : v finish / v start ≤ 1 + 2 * M := (div_le_iff₀ hUhi).2 (by nlinarith [hdiff])
      simpa [θ, v] using hq

end Hilbert16.PowerAnnuli
