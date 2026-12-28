import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.BoxKernels.ChartDerivative
import Hilbert16.BoxKernels.NozeroLength
import Hilbert16.Challenge
/-!
# Normalized clock for a zero-power nozero passage

Along a solution the chart state changes at the rate
`clockVelocity / τ * scalar`. When the clock power vanishes, that rate is
`clockVelocity / τ * amplitude * factor`. The logarithmic clock is strictly
monotone, so `Δ = log τ_finish − log τ_start` is nonzero. The normalized
coordinate `s = (log τ − log τ_start) / Δ` therefore runs from `0` to `1`,
and the state derivative is the ordinary field `amplitude * Δ * factor`
times `s'`.
Source: 09-subdivision.tex:148–158; 10-terminal.tex:146–173.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Along a solution, the chart state changes at rate `clockVelocity / τ * scalar`. -/
theorem chartState_scalar_hasDerivAt (P : ScalarIdentityPiece A) (p : Space a)
    {curve : ℝ → Plane} {t : ℝ}
    (hcurve : HasDerivAt curve ((A.field p).toFun (curve t)) t)
    (hroom : Fin.append p (planeCoordinates (curve t)) ∈ P.region) :
    HasDerivAt
      (fun s => (P.coordinate (Fin.append p (planeCoordinates (curve s)))).2)
      (P.clockVelocity (Fin.append p (planeCoordinates (curve t))) /
        (P.coordinate (Fin.append p (planeCoordinates (curve t)))).1 *
        P.scalar p (P.coordinate (Fin.append p (planeCoordinates (curve t)))))
      t := by
  let x := Fin.append p (planeCoordinates (curve t))
  let τ := (P.coordinate x).1
  let vel := P.clockVelocity x
  let deriv := fderiv ℝ (fun w : Plane =>
    (P.coordinate (Fin.append p (planeCoordinates w))).2) (curve t) ((A.field p).toFun (curve t))
  have hstate := chartState_hasDerivAt P p hcurve hroom
  have hτ : 0 < τ := P.positive_clock x hroom
  have hbal : τ * deriv = vel * P.scalar p (P.coordinate x) := by
    simpa [x, τ, vel, deriv] using P.field_identity p (curve t) hroom
  have hd : deriv = vel / τ * P.scalar p (P.coordinate x) := by
    have hdiv : deriv = vel * P.scalar p (P.coordinate x) / τ := by
      calc
        deriv = τ * deriv / τ := (mul_div_cancel_left₀ _ hτ.ne').symm
        _ = vel * P.scalar p (P.coordinate x) / τ := congrArg (fun s => s / τ) hbal
    rw [hdiv]
    exact (div_mul_eq_mul_div vel τ (P.scalar p (P.coordinate x))).symm
  simpa [x, τ, vel, deriv, hd] using hstate

/-- For clock power zero, the chart state changes at rate
`clockVelocity / τ * amplitude * factor`. -/
theorem nozero_zero_power_state_hasDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0) (p : Space a)
    {curve : ℝ → Plane} {t : ℝ}
    (hcurve : HasDerivAt curve ((A.field p).toFun (curve t)) t)
    (hroom : Fin.append p (planeCoordinates (curve t)) ∈ P.region) :
    HasDerivAt
      (fun s => (P.coordinate (Fin.append p (planeCoordinates (curve s)))).2)
      (P.clockVelocity (Fin.append p (planeCoordinates (curve t))) /
          (P.coordinate (Fin.append p (planeCoordinates (curve t)))).1 *
        N.amplitude p *
        N.factor.value p
          (N.profiles.value p
            (P.coordinate (Fin.append p (planeCoordinates (curve t)))).1 1)
          (P.coordinate (Fin.append p (planeCoordinates (curve t)))).2)
      t := by
  have hstate := chartState_scalar_hasDerivAt P p hcurve hroom
  let x := Fin.append p (planeCoordinates (curve t))
  have hraw := N.identity x hroom
  dsimp only at hraw
  have hp : (fun j : Fin a => x (Fin.castAdd 2 j)) = p := by
    ext j
    simp [x, Fin.append_left]
  rw [hp] at hraw
  have hscalar : P.scalar p (P.coordinate x) =
      N.amplitude p *
        N.factor.value p (N.profiles.value p (P.coordinate x).1 1) (P.coordinate x).2 := by
    simpa [hpow, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one, Prod.eta] using hraw
  have hcoeff :
      P.clockVelocity x / (P.coordinate x).1 * P.scalar p (P.coordinate x) =
        P.clockVelocity x / (P.coordinate x).1 * N.amplitude p *
          N.factor.value p (N.profiles.value p (P.coordinate x).1 1) (P.coordinate x).2 := by
    rw [hscalar, mul_assoc]
  simpa [x, hcoeff] using hstate

/-- The logarithm of the chart clock has derivative `clockVelocity / τ`. -/
theorem chartClock_log_hasDerivAt (P : ScalarIdentityPiece A) (p : Space a)
    {curve : ℝ → Plane} {t : ℝ}
    (hcurve : HasDerivAt curve ((A.field p).toFun (curve t)) t)
    (hroom : Fin.append p (planeCoordinates (curve t)) ∈ P.region) :
    HasDerivAt
      (fun s => Real.log (P.coordinate (Fin.append p (planeCoordinates (curve s)))).1)
      (P.clockVelocity (Fin.append p (planeCoordinates (curve t))) /
        (P.coordinate (Fin.append p (planeCoordinates (curve t)))).1)
      t := by
  have hτ := chartClock_hasDerivAt P p hcurve hroom
  exact hτ.log (P.positive_clock _ hroom).ne'

/-- On an actual subarc the chart clock logarithm changes. -/
theorem nozero_clock_log_ne (P : ScalarIdentityPiece A)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (subarc : ScalarSubarc P V curve start finish) :
    Real.log (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).1 ≠
      Real.log (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve start)))).1 := by
  let p := A.parameter V
  have hrecovery : A.field p = V := A.recovery V subarc.degree
  let point : ℝ → Space (a + 2) := fun s => Fin.append p (planeCoordinates (curve s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let vel : ℝ → ℝ := fun s => P.clockVelocity (point s)
  have hx (s : ℝ) (hs : s ∈ Icc start finish) : point s ∈ P.region :=
    subarc.admissible s hs
  have hcurve (s : ℝ) : HasDerivAt curve ((A.field p).toFun (curve s)) s := by
    simpa [hrecovery] using subarc.solution s
  have hlog (s : ℝ) (hs : s ∈ Icc start finish) :
      HasDerivAt (fun u => Real.log (τ u)) (vel s / τ s) s := by
    simpa [point, τ, vel] using chartClock_log_hasDerivAt P p (hcurve s) (hx s hs)
  have hcont : ContinuousOn (fun u => Real.log (τ u)) (Icc start finish) :=
    fun s hs => (hlog s hs).continuousAt.continuousWithinAt
  have hvelcont : ContinuousOn vel (Icc start finish) := by
    simpa [vel, point] using
      (chartClockVelocity_continuousOn P p).comp'
        (fun s hs => (hcurve s).continuousAt.continuousWithinAt)
        (fun s hs => by simpa [point] using hx s hs)
  have hnevel : ∀ s ∈ Icc start finish, vel s ≠ 0 := fun s hs =>
    P.clock_nonzero (point s) (hx s hs)
  obtain ⟨σ, hσ, hsign⟩ := exists_sign_on_Icc subarc.ordered.le hvelcont hnevel
  have hunit : σ = 1 ∨ σ = -1 := by
    have hfac : (σ - 1) * (σ + 1) = 0 := by
      have : (σ - 1) * (σ + 1) = σ ^ 2 - 1 := by ring
      linarith [this, hσ]
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hstart : start ∈ Icc start finish := ⟨le_rfl, subarc.ordered.le⟩
  have hfinish : finish ∈ Icc start finish := ⟨subarc.ordered.le, le_rfl⟩
  rcases hunit with rfl | rfl
  · have hpos : ∀ s ∈ interior (Icc start finish),
        0 < deriv (fun u => Real.log (τ u)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Icc start finish := Ioo_subset_Icc_self hs
      rw [(hlog s hs').deriv]
      have habs : 0 < |vel s| := abs_pos.mpr (hnevel s hs')
      have hτs : 0 < τ s := P.positive_clock (point s) (hx s hs')
      have hvel : vel s = |vel s| := by simpa using hsign s hs'
      rw [hvel]
      exact div_pos habs hτs
    have hstrict := strictMonoOn_of_deriv_pos (convex_Icc start finish) hcont hpos
    simpa [τ, point, p] using (hstrict hstart hfinish subarc.ordered).ne.symm
  · have hneg : ∀ s ∈ interior (Icc start finish),
        deriv (fun u => Real.log (τ u)) s < 0 := by
      intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Icc start finish := Ioo_subset_Icc_self hs
      rw [(hlog s hs').deriv]
      have habs : 0 < |vel s| := abs_pos.mpr (hnevel s hs')
      have hτs : 0 < τ s := P.positive_clock (point s) (hx s hs')
      have hvel : vel s < 0 := by
        have hmul : -vel s = |vel s| := by simpa [neg_one_mul] using hsign s hs'
        linarith [habs]
      exact div_neg_of_neg_of_pos hvel hτs
    have hstrict := strictAntiOn_of_deriv_neg (convex_Icc start finish) hcont hneg
    simpa [τ, point, p] using (hstrict hstart hfinish subarc.ordered).ne

/-- The normalized logarithmic clock runs from `0` to `1`, and the chart state
has derivative `amplitude * Δ * factor * s'`. -/
theorem nozero_zero_power_normalized_hasDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (subarc : ScalarSubarc P V curve start finish) (t : ℝ) (ht : t ∈ Icc start finish) :
    let point : ℝ → Space (a + 2) := fun s =>
      Fin.append (A.parameter V) (planeCoordinates (curve s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
    let Δ : ℝ := Real.log (τ finish) - Real.log (τ start)
    let ratio : ℝ → ℝ := fun s => (Real.log (τ s) - Real.log (τ start)) / Δ
    let factor : ℝ → ℝ := fun s =>
      N.factor.value (A.parameter V) (N.profiles.value (A.parameter V) (τ s) 1) (z s)
    Δ ≠ 0 ∧ ratio start = 0 ∧ ratio finish = 1 ∧
      HasDerivAt ratio (P.clockVelocity (point t) / τ t / Δ) t ∧
      HasDerivAt z
        (N.amplitude (A.parameter V) * Δ * factor t *
          (P.clockVelocity (point t) / τ t / Δ)) t := by
  let p := A.parameter V
  have hrecovery : A.field p = V := A.recovery V subarc.degree
  let point : ℝ → Space (a + 2) := fun s => Fin.append p (planeCoordinates (curve s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
  let Δ : ℝ := Real.log (τ finish) - Real.log (τ start)
  let ratio : ℝ → ℝ := fun s => (Real.log (τ s) - Real.log (τ start)) / Δ
  let factor : ℝ → ℝ := fun s =>
    N.factor.value p (N.profiles.value p (τ s) 1) (z s)
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr <| by
    simpa [τ, point, p] using nozero_clock_log_ne P subarc
  have hcurve : HasDerivAt curve ((A.field p).toFun (curve t)) t := by
    simpa [hrecovery] using subarc.solution t
  have hroom : point t ∈ P.region := subarc.admissible t ht
  have hlog := chartClock_log_hasDerivAt P p hcurve hroom
  have hratio : HasDerivAt ratio (P.clockVelocity (point t) / τ t / Δ) t := by
    have hsub := hlog.sub_const (Real.log (τ start))
    have hdiv := hsub.div_const Δ
    simpa [ratio, τ, point, Δ] using hdiv
  have hstart : ratio start = 0 := by simp [ratio]
  have hfinish : ratio finish = 1 := by
    unfold ratio
    exact div_self hΔ
  have hstate := nozero_zero_power_state_hasDerivAt N hpow p hcurve hroom
  have hcoeff :
      N.amplitude p * Δ * factor t * (P.clockVelocity (point t) / τ t / Δ) =
        P.clockVelocity (point t) / τ t * N.amplitude p * factor t := by
    have hcancel : Δ * (P.clockVelocity (point t) / τ t / Δ) =
        P.clockVelocity (point t) / τ t := by
      simpa [div_eq_mul_inv, mul_assoc] using mul_div_cancel₀
        (P.clockVelocity (point t) / τ t) hΔ
    calc
      N.amplitude p * Δ * factor t * (P.clockVelocity (point t) / τ t / Δ)
          = N.amplitude p * factor t * (Δ * (P.clockVelocity (point t) / τ t / Δ)) := by ring
      _ = N.amplitude p * factor t * (P.clockVelocity (point t) / τ t) := by rw [hcancel]
      _ = P.clockVelocity (point t) / τ t * N.amplitude p * factor t := by ring
  have hz : HasDerivAt z
      (N.amplitude p * Δ * factor t * (P.clockVelocity (point t) / τ t / Δ)) t := by
    simpa [z, point, τ, factor, hcoeff] using hstate
  refine ⟨hΔ, hstart, hfinish, hratio, hz⟩

/-- The signed coefficient `amplitude * Δ` has absolute value at most the
bin width over the factor margin. -/
theorem nozero_zero_power_signed_coefficient_bound {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0) (c h : ℝ) (hc : 0 < c)
    (hnozero : ∀ x ∈ P.region,
      c ≤ |N.factor.value (chartParameter x)
        (N.profiles.value (chartParameter x) (P.coordinate x).1 1) (P.coordinate x).2|)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (subarc : ScalarSubarc P V curve start finish)
    (hbin : |(P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).2 -
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve start)))).2| ≤ h) :
    |N.amplitude (A.parameter V) *
        (Real.log (P.coordinate
          (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).1 -
          Real.log (P.coordinate
            (Fin.append (A.parameter V) (planeCoordinates (curve start)))).1)| ≤
      h / c := by
  let p := A.parameter V
  have hx := subarc.admissible start ⟨le_rfl, subarc.ordered.le⟩
  have hB : 0 < N.amplitude p := by
    have hraw := N.amplitude_positive _ hx
    simpa [p, chartParameter, chartParameter_append, Fin.append_left] using hraw
  have hbound := nozero_zero_power_log_bound N hpow c h hc hnozero subarc hbin
  calc
    |N.amplitude p *
        (Real.log (P.coordinate (Fin.append p (planeCoordinates (curve finish)))).1 -
          Real.log (P.coordinate (Fin.append p (planeCoordinates (curve start)))).1)|
      = |N.amplitude p| *
          |Real.log (P.coordinate (Fin.append p (planeCoordinates (curve finish)))).1 -
            Real.log (P.coordinate (Fin.append p (planeCoordinates (curve start)))).1| :=
        abs_mul _ _
    _ = N.amplitude p *
          |Real.log (P.coordinate (Fin.append p (planeCoordinates (curve finish)))).1 -
            Real.log (P.coordinate (Fin.append p (planeCoordinates (curve start)))).1| := by
        rw [abs_of_pos hB]
    _ ≤ h / c := hbound

#print axioms chartState_scalar_hasDerivAt
#print axioms nozero_zero_power_state_hasDerivAt
#print axioms chartClock_log_hasDerivAt
#print axioms nozero_clock_log_ne
#print axioms nozero_zero_power_normalized_hasDerivAt
#print axioms nozero_zero_power_signed_coefficient_bound

end Hilbert16.BoxKernels
