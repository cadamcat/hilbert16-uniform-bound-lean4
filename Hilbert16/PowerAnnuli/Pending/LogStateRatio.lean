import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.Pending.LogPowerDynamics
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# State ratios of logarithmic-power subarcs of bounded weight

With `d log u / dT = A F`, `F ≤ 3/2`, the logarithmic state moves by at most
`(3/2) |A| |T_f - T_s| ≤ (3/2) W` when the weight `|A| T` is at most `W` at
both ends.
Source: 10-terminal.tex:430-468.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/- Proof sketch. `log_power_dynamics` and `clock_reparam_Icc` (θ = clock, v = log state,
G = A F) give `W'` with `|W'| ≤ (3/2) |A|` on the clock image (`(N.bounds _ hx).2.2`,
`ε ≤ 1/2`). Mean value: `|log U_f - log U_s| ≤ (3/2) |A| |T_f - T_s|
≤ (3/2) max (|A| T_s) (|A| T_f) ≤ (3/2) W` (`weightAt N V z = |A| T`, clocks
positive). Exponentiate: the quotient lies in `[exp (-2W), exp (2W)]`. -/
private theorem log_power_dynamics_proved {ε : ℝ} (N : AnnulusData P ε)
    (hc : N.clockPower = 1) (hm : N.statePower = 1) (V : PolynomialVectorField)
    (hV : V.DegreeLE d) (curve : ℝ → Plane) (s : ℝ)
    (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    HasDerivAt (fun t => (chartAlong P V curve t).1)
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))) s ∧
    HasDerivAt (fun t => Real.log (chartAlong P V curve t).2)
      (N.amplitude (A.parameter V) *
        N.factor.value (A.parameter V)
          (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
            (chartAlong P V curve s).2) 0 *
        P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))) s := by
  obtain ⟨hτd, hud⟩ := chartAlong_hasDerivAt P V hV curve s hsol hs
  set x := Fin.append (A.parameter V) (planeCoordinates (curve s)) with hx
  have hτpos : 0 < (chartAlong P V curve s).1 := P.positive_clock x hs
  have hupos : 0 < (chartAlong P V curve s).2 := N.positive_state x hs
  refine ⟨hτd, ?_⟩
  have hlog := hud.log hupos.ne'
  convert hlog using 1
  have hp : (fun j => x (Fin.castAdd 2 j)) = A.parameter V := by
    rw [hx]
    funext j
    simp
  have hid := N.identity x hs
  simp only at hid
  rw [hp, Prod.mk.eta, hm, hc] at hid
  simp only [Rat.cast_one, Real.rpow_eq_pow, Real.rpow_one, zpow_one] at hid
  have hfi := P.field_identity (A.parameter V) (curve s) hs
  simp only at hfi
  rw [← hx, A.recovery V hV] at hfi
  have hτx : (chartAlong P V curve s).1 = (P.coordinate x).1 := rfl
  have hux : (chartAlong P V curve s).2 = (P.coordinate x).2 := rfl
  rw [hux] at hupos
  rw [hτx] at hτpos
  have hstateDeriv :
      (fderiv ℝ (fun w : Plane =>
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates w))).2) (curve s))
          (V.toFun (curve s)) =
        N.amplitude (A.parameter V) *
          N.factor.value (A.parameter V)
            (N.profiles.value (A.parameter V) (P.coordinate x).1 (P.coordinate x).2) 0 *
          P.clockVelocity x * (P.coordinate x).2 := by
    apply mul_left_cancel₀ hτpos.ne'
    calc
      (P.coordinate x).1 *
          (fderiv ℝ (fun w : Plane =>
            (P.coordinate (Fin.append (A.parameter V) (planeCoordinates w))).2) (curve s))
              (V.toFun (curve s)) =
        P.clockVelocity x * P.scalar (A.parameter V) (P.coordinate x) := hfi
      _ = (P.coordinate x).1 *
          (N.amplitude (A.parameter V) *
            N.factor.value (A.parameter V)
              (N.profiles.value (A.parameter V) (P.coordinate x).1 (P.coordinate x).2) 0 *
            P.clockVelocity x * (P.coordinate x).2) := by rw [hid]; ring
  rw [hτx, hux]
  rw [hstateDeriv]
  field_simp [hupos.ne']

theorem log_state_ratio {ε : ℝ} (hε : ε ≤ 1 / 2) (N : AnnulusData P ε)
    (hc : N.clockPower = 1) (hm : N.statePower = 1) {W : ℝ} (hW : 0 ≤ W)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hs : weightAt N V (curve start) ≤ W) (hf : weightAt N V (curve finish) ≤ W) :
    Real.exp (-(2 * W)) ≤ stateAt P V (curve finish) / stateAt P V (curve start) ∧
      stateAt P V (curve finish) / stateAt P V (curve start) ≤ Real.exp (2 * W) := by
  let θ : ℝ → ℝ := fun t => clockAt P V (curve t)
  let v : ℝ → ℝ := fun t => Real.log (stateAt P V (curve t))
  let θ' : ℝ → ℝ := fun t =>
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve t)))
  let G : ℝ → ℝ := fun t => N.amplitude (A.parameter V) *
    N.factor.value (A.parameter V)
      (N.profiles.value (A.parameter V) (clockAt P V (curve t))
        (stateAt P V (curve t))) 0
  have hdyn (t : ℝ) (ht : t ∈ Icc start finish) :
      HasDerivAt θ (θ' t) t ∧ θ' t ≠ 0 ∧ HasDerivAt v (G t * θ' t) t := by
    have hd := log_power_dynamics_proved N hc hm V h.degree curve t (h.solution t)
      (h.admissible t ht)
    refine ⟨?_, P.clock_nonzero _ (h.admissible t ht), ?_⟩
    · simpa [θ, θ', clockAt, chartAlong] using hd.1
    · simpa [v, G, θ', clockAt, stateAt, chartAlong] using hd.2
  have hfactor_error (t : ℝ) (ht : t ∈ Icc start finish) :
      |N.factor.value (A.parameter V)
        (N.profiles.value (A.parameter V) (clockAt P V (curve t))
          (stateAt P V (curve t))) 0 - 1| < ε := by
    have hb := N.bounds (Fin.append (A.parameter V) (planeCoordinates (curve t)))
      (h.admissible t ht)
    simp only [append_castAdd_param] at hb
    simpa [clockAt, stateAt] using hb.2.2
  have hfactor_abs (t : ℝ) (ht : t ∈ Icc start finish) :
      |N.factor.value (A.parameter V)
        (N.profiles.value (A.parameter V) (clockAt P V (curve t))
          (stateAt P V (curve t))) 0| ≤ 3 / 2 := by
    let F := N.factor.value (A.parameter V)
      (N.profiles.value (A.parameter V) (clockAt P V (curve t))
        (stateAt P V (curve t))) 0
    have herr := hfactor_error t ht
    have herr' := abs_lt.mp herr
    have hlo : -(3 / 2 : ℝ) ≤ F := by linarith [hε, herr'.1]
    have hhi : F ≤ 3 / 2 := by linarith [hε, herr'.2]
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hG_abs (t : ℝ) (ht : t ∈ Icc start finish) :
      |G t| ≤ (3 / 2 : ℝ) * |N.amplitude (A.parameter V)| := by
    simp only [G, abs_mul]
    calc
      |N.amplitude (A.parameter V)| *
          |N.factor.value (A.parameter V)
            (N.profiles.value (A.parameter V) (clockAt P V (curve t))
              (stateAt P V (curve t))) 0| ≤
          |N.amplitude (A.parameter V)| * (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (hfactor_abs t ht) (abs_nonneg _)
      _ = (3 / 2 : ℝ) * |N.amplitude (A.parameter V)| := by ring
  obtain ⟨g, _, hgleft, hgder⟩ :=
    clock_reparam_Icc (θ := θ) (v := v) (θ' := θ') (G := G) h.ordered
      (fun t ht => (hdyn t ht).1)
      (fun t ht => (hdyn t ht).2.1)
      (fun t ht => (hdyn t ht).2.2)
  have hstartI : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfinishI : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  let τs := θ start
  let τf := θ finish
  have hθcont : ContinuousOn θ (Icc start finish) := by
    intro t ht
    exact (hdyn t ht).1.continuousAt.continuousWithinAt
  have hrange (q : ℝ) (hq : q ∈ uIcc τs τf) :
      ∃ t ∈ Icc start finish, θ t = q := by
    rcases le_total τs τf with hst | hts
    · rw [uIcc_of_le hst] at hq
      exact intermediate_value_Icc h.ordered.le hθcont hq
    · rw [uIcc_of_ge hts] at hq
      exact intermediate_value_Icc' h.ordered.le hθcont hq
  let C := (3 / 2 : ℝ) * |N.amplitude (A.parameter V)|
  have hderWithin : ∀ q ∈ uIcc τs τf,
      HasDerivWithinAt g (deriv g q) (uIcc τs τf) q := by
    intro q hq
    obtain ⟨t, ht, htq⟩ := hrange q hq
    have hd := hgder t ht
    have hdq : HasDerivAt g (G t) q := by simpa [htq] using hd
    have hdw : HasDerivWithinAt g (G t) (uIcc τs τf) q := hdq.hasDerivWithinAt
    rw [← hdq.deriv] at hdw
    exact hdw
  have hderBound : ∀ q ∈ uIcc τs τf, ‖deriv g q‖ ≤ C := by
    intro q hq
    obtain ⟨t, ht, htq⟩ := hrange q hq
    have hd := hgder t ht
    have hdq : HasDerivAt g (G t) q := by simpa [htq] using hd
    rw [Real.norm_eq_abs, hdq.deriv]
    simpa [C] using hG_abs t ht
  have hmeanNorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := deriv g) (s := uIcc τs τf) hderWithin hderBound
    (convex_uIcc τs τf) left_mem_uIcc right_mem_uIcc
  have hmean : |g τf - g τs| ≤ C * |τf - τs| := by
    simpa only [Real.norm_eq_abs] using hmeanNorm
  have hgstart : g τs = Real.log (stateAt P V (curve start)) := by
    simpa [τs, v] using hgleft start hstartI
  have hgfinish : g τf = Real.log (stateAt P V (curve finish)) := by
    simpa [τf, v] using hgleft finish hfinishI
  have hlogdiff :
      |Real.log (stateAt P V (curve finish)) - Real.log (stateAt P V (curve start))| ≤
        (3 / 2 : ℝ) * W := by
    have hmean' :
        |Real.log (stateAt P V (curve finish)) - Real.log (stateAt P V (curve start))| ≤
          ((3 / 2 : ℝ) * |N.amplitude (A.parameter V)|) * |τf - τs| := by
      simpa [C, hgfinish, hgstart] using hmean
    have hτs : 0 < τs := by
      exact P.positive_clock _ (h.admissible start hstartI)
    have hτf : 0 < τf := by
      exact P.positive_clock _ (h.admissible finish hfinishI)
    have hτdist : |τf - τs| ≤ max τs τf := by
      by_cases hst : τs ≤ τf
      · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
        exact le_trans (by linarith) (le_max_right τs τf)
      · have hts : τf ≤ τs := le_of_not_ge hst
        rw [abs_of_nonpos (sub_nonpos.mpr hts)]
        exact le_trans (by linarith) (le_max_left τs τf)
    have hws : |N.amplitude (A.parameter V)| * τs ≤ W := by
      simpa [weightAt, logPowerWeight, τs, θ, clockAt, append_castAdd_param] using hs
    have hwf : |N.amplitude (A.parameter V)| * τf ≤ W := by
      simpa [weightAt, logPowerWeight, τf, θ, clockAt, append_castAdd_param] using hf
    have hweight : |N.amplitude (A.parameter V)| * |τf - τs| ≤ W := by
      calc
        |N.amplitude (A.parameter V)| * |τf - τs| ≤
            |N.amplitude (A.parameter V)| * max τs τf :=
          mul_le_mul_of_nonneg_left hτdist (abs_nonneg _)
        _ ≤ W := by
          rcases le_total τs τf with hst | hts
          · rw [max_eq_right hst]
            exact hwf
          · rw [max_eq_left hts]
            exact hws
    calc
      _ ≤ ((3 / 2 : ℝ) * |N.amplitude (A.parameter V)|) * |τf - τs| := hmean'
      _ = (3 / 2 : ℝ) * (|N.amplitude (A.parameter V)| * |τf - τs|) := by ring
      _ ≤ (3 / 2 : ℝ) * W :=
        mul_le_mul_of_nonneg_left hweight (by norm_num)
  have hlogdiff' :
      |Real.log (stateAt P V (curve finish)) - Real.log (stateAt P V (curve start))| ≤
        2 * W := by
    have hscale : (3 / 2 : ℝ) * W ≤ 2 * W := by nlinarith [hW]
    exact hlogdiff.trans hscale
  have hlog_bounds := abs_le.mp hlogdiff'
  have hstartPos := N.positive_state _ (h.admissible start hstartI)
  have hfinishPos := N.positive_state _ (h.admissible finish hfinishI)
  have hratio_exp :
      stateAt P V (curve finish) / stateAt P V (curve start) =
        Real.exp (Real.log (stateAt P V (curve finish)) -
          Real.log (stateAt P V (curve start))) := by
    calc
      _ = Real.exp (Real.log (stateAt P V (curve finish))) /
          Real.exp (Real.log (stateAt P V (curve start))) := by
        rw [Real.exp_log (show 0 < stateAt P V (curve finish) by exact hfinishPos),
          Real.exp_log (show 0 < stateAt P V (curve start) by exact hstartPos)]
      _ = _ := (Real.exp_sub _ _).symm
  constructor
  · rw [hratio_exp]
    exact Real.exp_le_exp.mpr hlog_bounds.1
  · rw [hratio_exp]
    exact Real.exp_le_exp.mpr hlog_bounds.2

end Hilbert16.PowerAnnuli
