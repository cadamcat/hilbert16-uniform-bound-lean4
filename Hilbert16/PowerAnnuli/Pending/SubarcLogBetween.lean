import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Pending.UnitClockDynamics
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# Clock and state stay between their end values along a subarc

For annulus data with time power one the logarithmic clock is strictly
monotone along a subarc, and the logarithmic state is a monotone function
of it (its derivative `A T u^(m-1) F` has the fixed sign of `A`); so both
stay between their values at the two ends.
Source: 10-terminal.tex:362-428.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

private theorem unit_clock_dynamics_local {ε : ℝ} (N : AnnulusData P ε)
    (hc : N.clockPower = 1) (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (s : ℝ)
    (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    HasDerivAt (fun t => Real.log (clockAt P V (curve t)))
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
        clockAt P V (curve s)) s ∧
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
        clockAt P V (curve s) ≠ 0 ∧
    HasDerivAt (fun t => Real.log (stateAt P V (curve t)))
      (coefAt N V (curve s) *
        N.factor.value (A.parameter V)
          (N.profiles.value (A.parameter V)
            (clockAt P V (curve s)) (stateAt P V (curve s))) 0 *
        (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
          clockAt P V (curve s))) s := by
  obtain ⟨hτd, hud⟩ := chartAlong_hasDerivAt P V hV curve s hsol hs
  set x := Fin.append (A.parameter V) (planeCoordinates (curve s)) with hx
  have hτpos : 0 < (chartAlong P V curve s).1 := P.positive_clock x hs
  have hupos : 0 < (chartAlong P V curve s).2 := N.positive_state x hs
  have hcv : P.clockVelocity x ≠ 0 := P.clock_nonzero x hs
  refine ⟨?_, ?_, ?_⟩
  · simpa [clockAt, chartAlong] using hτd.log hτpos.ne'
  · simpa [clockAt, chartAlong] using div_ne_zero hcv hτpos.ne'
  · change HasDerivAt (fun t => Real.log (chartAlong P V curve t).2)
      (coefAt N V (curve s) *
        N.factor.value (A.parameter V)
          (N.profiles.value (A.parameter V)
            (clockAt P V (curve s)) (stateAt P V (curve s))) 0 *
        (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
          clockAt P V (curve s))) s
    have hlog := hud.log hupos.ne'
    convert hlog using 1
    have hp : (fun j : Fin a => x (Fin.castAdd 2 j)) = A.parameter V := by
      rw [hx]
      funext j
      simp
    have hid := N.identity x hs
    simp only at hid
    rw [hp, Prod.mk.eta, hc] at hid
    simp only [Rat.cast_one] at hid
    have hfi := P.field_identity (A.parameter V) (curve s) hs
    simp only at hfi
    rw [← hx, A.recovery V hV, hid] at hfi
    have hτx : (chartAlong P V curve s).1 = (P.coordinate x).1 := rfl
    have hux : (chartAlong P V curve s).2 = (P.coordinate x).2 := rfl
    have hrpow : Real.rpow (P.coordinate x).1 (1 : ℝ) = (P.coordinate x).1 :=
      Real.rpow_one _
    rw [hrpow] at hfi
    rw [hux] at hupos
    rw [hτx] at hτpos
    simp only [clockAt, stateAt]
    rw [← hx]
    have hpow : (P.coordinate x).2 ^ (N.statePower - 1) * (P.coordinate x).2 =
        (P.coordinate x).2 ^ N.statePower := by
      rw [zpow_sub_one₀ hupos.ne']
      field_simp
    rw [← hpow] at hfi
    rw [hux]
    field_simp
    simp only [coefAt, clockAt, stateAt]
    rw [← hx]
    nlinarith [hfi]

/- Proof sketch. With `θ t = log T(t) - log T_s`, `v t = log U(t) - log U_s`,
`θ' t = c/T`, `G t = coefAt N V (curve t) * F t` (`F t` the factor value at the profiles),
`unit_clock_dynamics` gives `θ' ≠ 0`, `θ'`-derivatives, `v' = G θ'`;
`TerminalAnnuli.clock_reparam_Icc h.ordered` gives `W` with `W (θ t) = v t`,
`HasDerivAt W (G t) (θ t)` and θ strictly monotone or antitone on `Icc start finish`, so
`θ t ∈ uIcc 0 (θ finish)` and `|θ t| ≤ |θ finish|`. The sign of `G t` is the sign of
`N.amplitude (A.parameter V)` (`coefAt = A T U^(m-1)`, `T, U > 0`; `F t > 0` from
`(N.bounds _ hx).2.2` and `ε ≤ 1`). By `intermediate_value_uIcc` every point of
`uIcc 0 (θ finish)` is some `θ t`, so `W` has derivative of fixed sign on that interval;
`monotoneOn_of_hasDerivWithinAt_nonneg` / `antitoneOn_of_hasDerivWithinAt_nonpos` give
`W` monotone there, hence `v t = W (θ t)` lies between `W 0 = 0` and `W (θ finish) = v finish`. -/
theorem subarc_log_between {ε : ℝ} (hε : ε ≤ 1) (N : AnnulusData P ε) (hc : N.clockPower = 1)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) (t : ℝ) (ht : t ∈ Icc start finish) :
    |Real.log (clockAt P V (curve t)) - Real.log (clockAt P V (curve start))| ≤
        |Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))| ∧
      |Real.log (stateAt P V (curve t)) - Real.log (stateAt P V (curve start))| ≤
        |Real.log (stateAt P V (curve finish)) - Real.log (stateAt P V (curve start))| := by
  classical
  have hV := h.degree
  have hreg := h.admissible
  set p := A.parameter V
  set θ : ℝ → ℝ := fun s =>
    Real.log (clockAt P V (curve s)) - Real.log (clockAt P V (curve start))
  set v : ℝ → ℝ := fun s =>
    Real.log (stateAt P V (curve s)) - Real.log (stateAt P V (curve start))
  set θ' : ℝ → ℝ := fun s =>
    P.clockVelocity (Fin.append p (planeCoordinates (curve s))) /
      clockAt P V (curve s)
  set G : ℝ → ℝ := fun s =>
    coefAt N V (curve s) * N.factor.value p
      (N.profiles.value p (clockAt P V (curve s)) (stateAt P V (curve s))) 0
  set ell := θ finish
  let orient : ℝ := if 0 ≤ N.amplitude p then 1 else -1
  have hAmp : 0 ≤ orient * N.amplitude p := by
    by_cases hA : 0 ≤ N.amplitude p
    · simp [orient, hA]
    · have hA' : N.amplitude p < 0 := lt_of_not_ge hA
      simp [orient, hA]
      nlinarith
  have horient : |orient| = 1 := by
    by_cases hA : 0 ≤ N.amplitude p <;> simp [orient, hA]
  have hstart : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfinish : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hdyn : ∀ s ∈ Icc start finish,
      HasDerivAt (fun x => Real.log (clockAt P V (curve x))) (θ' s) s ∧
      θ' s ≠ 0 ∧
      HasDerivAt (fun x => Real.log (stateAt P V (curve x))) (G s * θ' s) s := by
    intro s hs
    have hd := unit_clock_dynamics_local N hc V hV curve s (h.solution s) (hreg s hs)
    constructor
    · simpa [θ', p, G, coefAt] using hd.1
    · refine ⟨?_, ?_⟩
      · simpa [θ', p] using hd.2.1
      · simpa [θ', p, G, coefAt] using hd.2.2
  have hθd : ∀ s ∈ Icc start finish, HasDerivAt θ (θ' s) s := by
    intro s hs
    simpa [θ] using (hdyn s hs).1.sub_const (Real.log (clockAt P V (curve start)))
  have hθ0 : ∀ s ∈ Icc start finish, θ' s ≠ 0 := fun s hs => (hdyn s hs).2.1
  have hvd : ∀ s ∈ Icc start finish, HasDerivAt v (G s * θ' s) s := by
    intro s hs
    simpa [v] using (hdyn s hs).2.2.sub_const (Real.log (stateAt P V (curve start)))
  obtain ⟨W, hmono, hW, hWd⟩ := clock_reparam_Icc h.ordered hθd hθ0 hvd
  have hθstart : θ start = 0 := by simp [θ]
  have hvstart : v start = 0 := by simp [v]
  have hWstart : W 0 = 0 := by
    have h0 := hW start hstart
    rw [hθstart, hvstart] at h0
    exact h0
  have hWfinish : W ell = v finish := by
    have h0 := hW finish hfinish
    simpa [ell] using h0
  have hθc : ContinuousOn θ (uIcc start finish) := by
    rw [uIcc_of_le h.ordered.le]
    exact fun s hs => (hθd s hs).continuousAt.continuousWithinAt
  have hivt : ∀ s ∈ uIcc 0 ell, ∃ r ∈ Icc start finish, θ r = s := by
    intro s hs
    have hs' : s ∈ uIcc (θ start) (θ finish) := by
      rw [hθstart]
      exact hs
    obtain ⟨r, hr, hrs⟩ := intermediate_value_uIcc hθc hs'
    rw [uIcc_of_le h.ordered.le] at hr
    exact ⟨r, hr, hrs⟩
  have hθt : θ t ∈ uIcc 0 ell := by
    rcases hmono with hm | hm
    · have hellpos : 0 < ell := by
        have hlt := hm hstart hfinish h.ordered
        rw [hθstart] at hlt
        simpa [ell] using hlt
      have hm' := hm.monotoneOn
      have hleft := hm' hstart ht ht.1
      have hright := hm' ht hfinish ht.2
      rw [hθstart] at hleft
      rw [uIcc_of_le hellpos.le]
      exact ⟨hleft, by simpa [ell] using hright⟩
    · have hm' := hm.antitoneOn
      have hleft := hm' hstart ht ht.1
      have hright := hm' ht hfinish ht.2
      rw [hθstart] at hleft
      have hellneg : ell < 0 := by
        have hlt := hm hstart hfinish h.ordered
        rw [hθstart] at hlt
        simpa [ell] using hlt
      rw [uIcc_of_ge hellneg.le]
      exact ⟨by simpa [ell] using hright, hleft⟩
  have hGsign : ∀ s ∈ Icc start finish, 0 ≤ orient * G s := by
    intro s hs
    have hx := hreg s hs
    have hT : 0 < clockAt P V (curve s) := P.positive_clock _ hx
    have hU : 0 < stateAt P V (curve s) := N.positive_state _ hx
    have hpow : 0 < stateAt P V (curve s) ^ (N.statePower - 1) := zpow_pos hU _
    have hfactor : |N.factor.value p
        (N.profiles.value p (clockAt P V (curve s)) (stateAt P V (curve s))) 0 - 1| < ε := by
      simpa [p, clockAt, stateAt] using (N.bounds _ hx).2.2
    have hF : 0 < N.factor.value p
        (N.profiles.value p (clockAt P V (curve s)) (stateAt P V (curve s))) 0 := by
      rw [abs_lt] at hfactor
      nlinarith [hε]
    have hmul : 0 < clockAt P V (curve s) *
        stateAt P V (curve s) ^ (N.statePower - 1) *
        N.factor.value p (N.profiles.value p (clockAt P V (curve s))
          (stateAt P V (curve s))) 0 := by
      exact mul_pos (mul_pos hT hpow) hF
    rw [show orient * G s = (orient * N.amplitude p) *
        (clockAt P V (curve s) * stateAt P V (curve s) ^ (N.statePower - 1) *
          N.factor.value p (N.profiles.value p (clockAt P V (curve s))
            (stateAt P V (curve s))) 0) by
      simp [G, coefAt, clockAt, stateAt, p]
      ring]
    exact mul_nonneg hAmp hmul.le
  let tOf : ℝ → ℝ := fun s =>
    if hs : s ∈ uIcc 0 ell then Classical.choose (hivt s hs) else start
  have htOf (s : ℝ) (hs : s ∈ uIcc 0 ell) :
      tOf s ∈ Icc start finish ∧ θ (tOf s) = s := by
    simpa [tOf, hs] using Classical.choose_spec (hivt s hs)
  let f : ℝ → ℝ := fun s => orient * W s
  let f' : ℝ → ℝ := fun s => orient * G (tOf s)
  have hfd : ∀ s ∈ uIcc 0 ell, HasDerivAt f (f' s) s := by
    intro s hs
    have hts := htOf s hs
    have hd := (hWd (tOf s) hts.1).const_mul orient
    rw [hts.2] at hd
    simpa [f, f', tOf, hs] using hd
  have hfmono : MonotoneOn f (uIcc 0 ell) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_uIcc 0 ell) (f' := f') ?_ ?_ ?_
    · intro s hs
      exact (hfd s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hfd s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      simpa [f'] using hGsign (tOf s) (htOf s (interior_subset hs)).1
  have hf0 : f 0 = 0 := by simp [f, hWstart]
  have hfell : f ell = orient * v finish := by simp [f, hWfinish]
  have hfRange : f (θ t) ∈ uIcc (f 0) (f ell) := by
    rcases hmono with hm | hm
    · have hθtI : θ t ∈ Icc 0 ell := by
        have hellpos : 0 < ell := by
          have hlt := hm hstart hfinish h.ordered
          rw [hθstart] at hlt
          simpa [ell] using hlt
        simpa [uIcc_of_le hellpos.le] using hθt
      have hellpos : 0 < ell := by
        have hlt := hm hstart hfinish h.ordered
        rw [hθstart] at hlt
        simpa [ell] using hlt
      have h0I : (0 : ℝ) ∈ uIcc 0 ell := by
        rw [uIcc_of_le hellpos.le]
        exact left_mem_Icc.mpr hellpos.le
      have hellI : ell ∈ uIcc 0 ell := by
        rw [uIcc_of_le hellpos.le]
        exact right_mem_Icc.mpr hellpos.le
      have hleft := hfmono h0I hθt hθtI.1
      have hright := hfmono hθt hellI hθtI.2
      have hend := hfmono h0I hellI hellpos.le
      rw [uIcc_of_le hend]
      exact ⟨hleft, hright⟩
    · have hellneg : ell < 0 := by
        have hlt := hm hstart hfinish h.ordered
        rw [hθstart] at hlt
        simpa [ell] using hlt
      have hθtI : θ t ∈ Icc ell 0 := by
        simpa [uIcc_of_ge hellneg.le] using hθt
      have hellI : ell ∈ uIcc 0 ell := by
        rw [uIcc_of_ge hellneg.le]
        exact left_mem_Icc.mpr hellneg.le
      have h0I : (0 : ℝ) ∈ uIcc 0 ell := by
        rw [uIcc_of_ge hellneg.le]
        exact right_mem_Icc.mpr hellneg.le
      have hleft := hfmono hellI hθt hθtI.1
      have hright := hfmono hθt h0I hθtI.2
      have hend := hfmono hellI h0I hellneg.le
      rw [uIcc_of_ge hend]
      exact ⟨hleft, hright⟩
  have hscaled : |orient * v t| ≤ |orient * v finish| := by
    have habs := abs_sub_left_of_mem_uIcc hfRange
    calc
      |orient * v t| = |f (θ t) - f 0| := by simp [f, hW t ht, hf0]
      _ ≤ |f ell - f 0| := habs
      _ = |orient * v finish| := by simp [hfell, hf0]
  have hstate : |v t| ≤ |v finish| := by
    simpa [abs_mul, horient] using hscaled
  constructor
  · simpa [θ, ell] using abs_sub_left_of_mem_uIcc hθt
  · simpa [v] using hstate

end Hilbert16.PowerAnnuli
