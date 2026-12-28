import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.TerminalModels.BoxDisplacement
/-!
# Logarithmic derivatives of a prepared scalar chart

Along a solution, the chart clock has derivative equal to the chart clock
velocity, and the chart state changes at the rate fixed by the scalar
identity. In a nozero box, a passage whose state stays in a bin of width `h`
therefore has integrated clock weight at most `h` over the factor margin.
Source: 09-subdivision.tex:148–158; 10-terminal.tex:145–158.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set MeasureTheory
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Parameter block of a point in the prepared scalar chart. -/
def chartParameter {a : ℕ} (x : Space (a + 2)) : Space a :=
  fun j => x (Fin.castAdd 2 j)

theorem chartParameter_append {a : ℕ} (p : Space a) (y : Space 2) :
    chartParameter (Fin.append p y) = p := by
  ext j
  simp [chartParameter, Fin.append_left]

theorem chartClock_hasDerivAt (P : ScalarIdentityPiece A) (p : Space a)
    {curve : ℝ → Plane} {t : ℝ}
    (hcurve : HasDerivAt curve ((A.field p).toFun (curve t)) t)
    (hroom : Fin.append p (planeCoordinates (curve t)) ∈ P.region) :
    HasDerivAt (fun s => (P.coordinate (Fin.append p (planeCoordinates (curve s)))).1)
      (P.clockVelocity (Fin.append p (planeCoordinates (curve t)))) t := by
  let coord : Plane → Plane := fun w => P.coordinate (Fin.append p (planeCoordinates w))
  have hAt : AnalyticAt ℝ (fun w : Plane => (coord w).1) (curve t) := by
    simpa only [Function.comp_def] using
      (analyticAt_fst.comp (P.coordinate_analytic p (curve t) hroom))
  have hderiv := hAt.differentiableAt.hasFDerivAt.comp_hasDerivAt t hcurve
  have hvel := P.clock_velocity p (curve t) hroom
  simpa only [Function.comp_def, coord, hvel] using! hderiv

theorem chartState_hasDerivAt (P : ScalarIdentityPiece A) (p : Space a)
    {curve : ℝ → Plane} {t : ℝ}
    (hcurve : HasDerivAt curve ((A.field p).toFun (curve t)) t)
    (hroom : Fin.append p (planeCoordinates (curve t)) ∈ P.region) :
    HasDerivAt (fun s => (P.coordinate (Fin.append p (planeCoordinates (curve s)))).2)
      (fderiv ℝ (fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).2)
        (curve t) ((A.field p).toFun (curve t))) t := by
  let coord : Plane → Plane := fun w => P.coordinate (Fin.append p (planeCoordinates w))
  have hAt : AnalyticAt ℝ (fun w : Plane => (coord w).2) (curve t) := by
    simpa only [Function.comp_def] using
      (analyticAt_snd.comp (P.coordinate_analytic p (curve t) hroom))
  simpa only [Function.comp_def, coord] using!
    (hAt.differentiableAt.hasFDerivAt.comp_hasDerivAt t hcurve)

/-- The chart clock velocity is the continuous derivative of an analytic coordinate. -/
theorem chartClockVelocity_continuousOn (P : ScalarIdentityPiece A) (p : Space a) :
    ContinuousOn (fun z : Plane => P.clockVelocity (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
  let fiber : Set Plane := {z | Fin.append p (planeCoordinates z) ∈ P.region}
  let clock : Plane → ℝ := fun z => (P.coordinate (Fin.append p (planeCoordinates z))).1
  have hA : AnalyticOnNhd ℝ clock fiber := fun z hz => by
    simpa only [Function.comp_def] using
      (analyticAt_fst.comp (P.coordinate_analytic p z hz))
  have hc : ContDiffOn ℝ 1 clock fiber :=
    hA.contDiffOn (P.region_fiber_open p).uniqueDiffOn
  have hd := hc.continuousOn_fderiv_of_isOpen (P.region_fiber_open p) le_rfl
  have hF : ContinuousOn (A.field p).toFun fiber :=
    (Hilbert16.Flows.PolynomialVectorField.contDiff (A.field p)).continuous.continuousOn
  refine (hd.clm_apply hF).congr ?_
  intro z hz
  simpa [clock] using! (P.clock_velocity p z hz)

/-- A real number of square one is a unit sign. -/
private theorem abs_eq_one_of_sq_eq_one {u : ℝ} (hu : u ^ 2 = 1) : |u| = 1 := by
  have hfac : (u - 1) * (u + 1) = 0 := by
    have : (u - 1) * (u + 1) = u ^ 2 - 1 := by ring
    linarith [this, hu]
  rcases mul_eq_zero.mp hfac with h | h
  · rw [show u = 1 by linarith]
    norm_num
  · rw [show u = -1 by linarith]
    norm_num

/-- A continuous nonvanishing scalar on a compact interval has constant sign,
recorded as a unit `σ` with `σ f = |f|`. -/
theorem exists_sign_on_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hne : ∀ t ∈ Icc a b, f t ≠ 0) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ t ∈ Icc a b, σ * f t = |f t| := by
  obtain ⟨t₀, ht₀⟩ := (isConnected_Icc hab).nonempty
  have hconn := (isConnected_Icc hab).isPreconnected
  rcases lt_or_gt_of_ne (hne t₀ ht₀) with hneg | hpos
  · refine ⟨-1, by norm_num, fun t ht => ?_⟩
    have htneg : f t < 0 := by
      by_contra hn
      obtain ⟨u, hu, hfu⟩ := hconn.intermediate_value ht₀ ht hf
        (show (0 : ℝ) ∈ Icc (f t₀) (f t) from ⟨hneg.le, le_of_not_gt hn⟩)
      exact hne u hu hfu
    rw [neg_one_mul, abs_of_neg htneg]
  · refine ⟨1, by norm_num, fun t ht => ?_⟩
    have htpos : 0 < f t := by
      by_contra hn
      obtain ⟨u, hu, hfu⟩ := hconn.intermediate_value ht ht₀ hf
        (show (0 : ℝ) ∈ Icc (f t) (f t₀) from ⟨le_of_not_gt hn, hpos.le⟩)
      exact hne u hu hfu
    rw [one_mul, abs_of_pos htpos]

theorem continuousAt_complexify {n : ℕ} (x : Space n) : ContinuousAt complexify x :=
  (continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)).continuousAt

theorem continuousAt_boundedRealValue {n : ℕ} (g : BoundedAnalyticField n)
    {x : Space n} (hx : complexify x ∈ g.domain) : ContinuousAt g.realValue x := by
  have h := Complex.continuous_re.continuousAt.comp
    (((g.analytic (complexify x) hx).continuousAt).comp (continuousAt_complexify x))
  simp only [Function.comp_def] at h
  refine h.congr ?_
  filter_upwards with y
  unfold BoundedAnalyticField.realValue complexify
  rfl

theorem continuousAt_scalarProfiles_value {n : ℕ} (X : ScalarProfiles n) (p : Space n)
    {τ : ℝ} (hτ : 0 < τ) : ContinuousAt (fun s => X.value p s 1) τ := by
  rw [continuousAt_pi]
  intro j
  have hmul : ContinuousAt
      (((fun _ : ℝ => X.coefficient j p) * fun s => s ^ (X.clockPower j : ℝ)) *
        fun _ : ℝ => (1 : ℝ) ^ (X.statePower j : ℝ)) τ :=
    (continuousAt_const.mul
      (Real.continuousAt_rpow_const τ _ (Or.inl hτ.ne'))).mul continuousAt_const
  simp only [ScalarProfiles.value, Real.rpow_eq_pow]
  refine hmul.congr ?_
  filter_upwards with s
  simp [Pi.mul_apply]

/-- A nozero passage contained in a state bin of width `h` integrates the
nonnegative clock weight by at most `h` over the factor margin.
Source: 10-terminal.tex:149–158. -/
theorem nozero_box_log_integral {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (c h : ℝ) (hc : 0 < c)
    (hnozero : ∀ x ∈ P.region,
      c ≤ |N.factor.value (chartParameter x)
        (N.profiles.value (chartParameter x) (P.coordinate x).1 1) (P.coordinate x).2|)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (subarc : ScalarSubarc P V curve start finish)
    (hbin : |(P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).2 -
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve start)))).2| ≤ h) :
    (∫ t in start..finish,
      |P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve t)))| /
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve t)))).1 *
        N.amplitude (A.parameter V) *
        Real.rpow (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve t)))).1
          (N.clockPower : ℝ)) ≤ h / c := by
  let p := A.parameter V
  have hrecovery : A.field p = V := A.recovery V subarc.degree
  let x : ℝ → Space (a + 2) := fun t => Fin.append p (planeCoordinates (curve t))
  let τ : ℝ → ℝ := fun t => (P.coordinate (x t)).1
  let z : ℝ → ℝ := fun t => (P.coordinate (x t)).2
  let vel : ℝ → ℝ := fun t => P.clockVelocity (x t)
  let fval : ℝ → ℝ := fun t => N.factor.value p (N.profiles.value p (τ t) 1) (z t)
  have hx (t : ℝ) (ht : t ∈ Icc start finish) : x t ∈ P.region :=
    subarc.admissible t ht
  have hp (t : ℝ) : chartParameter (x t) = p := chartParameter_append p _
  have hpfun (t : ℝ) : (fun j : Fin a => (x t) (Fin.castAdd 2 j)) = p := by
    rw [← hp t]
    unfold chartParameter
    rfl
  have hτpos (t : ℝ) (ht : t ∈ Icc start finish) : 0 < τ t := P.positive_clock (x t) (hx t ht)
  have hcurve (t : ℝ) : HasDerivAt curve ((A.field p).toFun (curve t)) t := by
    simpa [hrecovery] using subarc.solution t
  have hτderiv (t : ℝ) (ht : t ∈ Icc start finish) :
      HasDerivAt τ (vel t) t := by
    simpa [τ, vel, x] using chartClock_hasDerivAt P p (hcurve t) (hx t ht)
  have hzderiv (t : ℝ) (ht : t ∈ Icc start finish) :
      HasDerivAt z (fderiv ℝ (fun w : Plane =>
        (P.coordinate (Fin.append p (planeCoordinates w))).2) (curve t)
          ((A.field p).toFun (curve t))) t := by
    simpa [z, x] using chartState_hasDerivAt P p (hcurve t) (hx t ht)
  have hτcont : ContinuousOn τ (Icc start finish) :=
    fun t ht => (hτderiv t ht).continuousAt.continuousWithinAt
  have hzcont : ContinuousOn z (Icc start finish) :=
    fun t ht => (hzderiv t ht).continuousAt.continuousWithinAt
  have hvelcont : ContinuousOn vel (Icc start finish) := by
    simpa [vel, x] using
      (chartClockVelocity_continuousOn P p).comp'
        (fun t ht => (hcurve t).continuousAt.continuousWithinAt)
        (fun t ht => by simpa [x] using hx t ht)
  have hB : 0 < N.amplitude p := by
    have hstart := N.amplitude_positive (x start) (hx start ⟨le_rfl, subarc.ordered.le⟩)
    simpa [hpfun start, x] using hstart
  have hfcont : ContinuousOn fval (Icc start finish) := by
    intro t ht
    have hτt : ContinuousAt τ t := (hτderiv t ht).continuousAt
    have hzt : ContinuousAt z t := (hzderiv t ht).continuousAt
    have hX : ContinuousAt (fun s => N.profiles.value p (τ s) 1) t := by
      simpa only [Function.comp_def] using
        ((continuousAt_scalarProfiles_value N.profiles p (hτpos t ht)).comp hτt)
    have hargs1 : ContinuousAt (fun s => Fin.append (N.factor.ordinary p)
        (N.profiles.value p (τ s) 1)) t := by
      simpa only [Function.comp_def] using
        ((Fin.continuous_append _ _).continuousAt.comp (continuousAt_const.prodMk hX))
    have hlast : ContinuousAt (fun s => fun _ : Fin 1 => z s) t :=
      continuousAt_pi.mpr fun _ => hzt
    have hargs : ContinuousAt (fun s => N.factor.arguments p
        (N.profiles.value p (τ s) 1) (z s)) t := by
      have happ := (Fin.continuous_append _ _).continuousAt.comp (hargs1.prodMk hlast)
      simpa only [Function.comp_def, ScalarFactor.arguments] using happ
    have hinball : complexify (N.factor.arguments p (N.profiles.value p (τ t) 1) (z t)) ∈
        Metric.ball N.factor.center N.factor.radius := by
      simpa [hpfun t, τ, z] using N.room (x t) (hx t ht)
    have hradius : N.factor.radius ≤ 2 * N.factor.radius := by
      nlinarith [N.factor.radius_positive]
    have hindom := N.factor.larger_room (Metric.ball_subset_ball hradius hinball)
    have hreal := continuousAt_boundedRealValue N.factor.field hindom
    have hcomp : ContinuousAt (fun s => N.factor.field.realValue
        (N.factor.arguments p (N.profiles.value p (τ s) 1) (z s))) t :=
      ContinuousAt.comp (g := N.factor.field.realValue)
        (f := fun s => N.factor.arguments p (N.profiles.value p (τ s) 1) (z s))
        (x := t) hreal hargs
    simpa only [Function.comp_def, fval, ScalarFactor.value] using hcomp.continuousWithinAt
  have hnevel : ∀ t ∈ Icc start finish, vel t ≠ 0 := fun t ht =>
    P.clock_nonzero (x t) (hx t ht)
  have hnef : ∀ t ∈ Icc start finish, fval t ≠ 0 := by
    intro t ht hzero
    have hbound := hnozero (x t) (hx t ht)
    rw [hp t] at hbound
    have : c ≤ |fval t| := by simpa [fval, τ, z, x] using hbound
    have hle : c ≤ 0 := by simpa [hzero] using this
    exact not_le_of_gt hc hle
  obtain ⟨σc, hσc, hvelsign⟩ :=
    exists_sign_on_Icc subarc.ordered.le hvelcont hnevel
  obtain ⟨σf, hσf, hfsign⟩ :=
    exists_sign_on_Icc subarc.ordered.le hfcont hnef
  let σ : ℝ := σc * σf
  have hσunit : |σ| = 1 := by
    rw [abs_mul, abs_eq_one_of_sq_eq_one hσc, abs_eq_one_of_sq_eq_one hσf, one_mul]
  let weight : ℝ → ℝ := fun t =>
    |vel t| / τ t * N.amplitude p * Real.rpow (τ t) (N.clockPower : ℝ)
  let signed : ℝ → ℝ := fun t => σc * fval t
  have hwcont : ContinuousOn weight (Icc start finish) := by
    intro t ht
    have habs : ContinuousWithinAt (fun s => |vel s|) (Icc start finish) t := by
      simpa only [Function.comp_def] using
        (continuous_abs.continuousAt.comp_continuousWithinAt (hvelcont t ht))
    have hτt : ContinuousWithinAt τ (Icc start finish) t := hτcont t ht
    have hquot : ContinuousWithinAt (fun s => |vel s| / τ s) (Icc start finish) t :=
      habs.div hτt (hτpos t ht).ne'
    have hamp : ContinuousWithinAt (fun s => |vel s| / τ s * N.amplitude p)
        (Icc start finish) t :=
      hquot.mul continuousWithinAt_const
    have hpow : ContinuousWithinAt (fun s => (τ s) ^ (N.clockPower : ℝ))
        (Icc start finish) t := by
      simpa only [Function.comp_def] using
        ((Real.continuousAt_rpow_const (τ t) (N.clockPower : ℝ)
          (Or.inl (hτpos t ht).ne')).comp_continuousWithinAt hτt)
    have hprod : ContinuousWithinAt
        ((fun s => |vel s| / τ s * N.amplitude p) * fun s => (τ s) ^ (N.clockPower : ℝ))
        (Icc start finish) t :=
      hamp.mul hpow
    refine hprod.congr ?_ ?_
    · intro s hs
      simp [Pi.mul_apply, weight, Real.rpow_eq_pow]
    · simp [Pi.mul_apply, weight, Real.rpow_eq_pow]
  have hscont : ContinuousOn signed (Icc start finish) :=
    hfcont.const_smul σc
  have hwpos : ∀ t ∈ Icc start finish, 0 ≤ weight t := by
    intro t ht
    have hnum : 0 ≤ |vel t| / τ t := div_nonneg (abs_nonneg _) (hτpos t ht).le
    have hpow : 0 ≤ Real.rpow (τ t) (N.clockPower : ℝ) :=
      (Real.rpow_pos_of_pos (hτpos t ht) _).le
    exact mul_nonneg (mul_nonneg hnum hB.le) hpow
  have hsq : σc * σc = 1 := by simpa [pow_two] using hσc
  have hfactor : ∀ t ∈ Icc start finish, c ≤ σ * signed t := by
    intro t ht
    have hfabs : σf * fval t = |fval t| := hfsign t ht
    have hbound : c ≤ |fval t| := by
      have hraw := hnozero (x t) (hx t ht)
      rw [hp t] at hraw
      simpa [fval, τ, z, x] using hraw
    have hsign : σ * signed t = |fval t| := by
      calc
        σ * signed t = (σc * σf) * (σc * fval t) := by rfl
        _ = σf * ((σc * σc) * fval t) := by ring
        _ = σf * fval t := by rw [hsq, one_mul]
        _ = |fval t| := hfabs
    exact hbound.trans_eq hsign.symm
  have hsolution : ∀ t ∈ Icc start finish, HasDerivAt z (weight t * signed t) t := by
    intro t ht
    have hstate := hzderiv t ht
    have hτne : τ t ≠ 0 := (hτpos t ht).ne'
    have hbal : τ t *
        fderiv ℝ (fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).2)
          (curve t) ((A.field p).toFun (curve t)) =
        vel t * P.scalar p (P.coordinate (x t)) := by
      simpa [τ, vel, x] using P.field_identity p (curve t) (hx t ht)
    have hscalar : P.scalar p (P.coordinate (x t)) =
        N.amplitude p * Real.rpow (τ t) (N.clockPower : ℝ) * fval t := by
      have hraw := N.identity (x t) (hx t ht)
      dsimp only at hraw
      rw [hpfun t] at hraw
      simpa [τ, z, fval, Prod.eta] using hraw
    have hvelabs : vel t = σc * |vel t| := by
      have hmul : σc * vel t = |vel t| := hvelsign t ht
      calc
        vel t = (σc * σc) * vel t := by rw [hsq, one_mul]
        _ = σc * (σc * vel t) := by ring
        _ = σc * |vel t| := by rw [hmul]
    have hd : fderiv ℝ (fun w : Plane =>
        (P.coordinate (Fin.append p (planeCoordinates w))).2) (curve t)
          ((A.field p).toFun (curve t)) =
        weight t * signed t := by
      have hdiv : fderiv ℝ (fun w : Plane =>
          (P.coordinate (Fin.append p (planeCoordinates w))).2) (curve t)
            ((A.field p).toFun (curve t)) =
          vel t * P.scalar p (P.coordinate (x t)) / τ t := by
        calc
          fderiv ℝ (fun w : Plane =>
              (P.coordinate (Fin.append p (planeCoordinates w))).2) (curve t)
                ((A.field p).toFun (curve t))
            = τ t * fderiv ℝ (fun w : Plane =>
                (P.coordinate (Fin.append p (planeCoordinates w))).2) (curve t)
                  ((A.field p).toFun (curve t)) / τ t := by
              exact (mul_div_cancel_left₀ _ hτne).symm
          _ = vel t * P.scalar p (P.coordinate (x t)) / τ t :=
              congrArg (fun s => s / τ t) hbal
      rw [hdiv, hscalar, hvelabs]
      simp only [weight, signed]
      field_simp [hτne]
    simpa [hd] using hstate
  have hdisp := Hilbert16.TerminalModels.nozero_integrated_displacement
    z weight signed start finish c h σ subarc.ordered.le hc hσunit hwcont hscont hwpos hfactor
    hsolution (by simpa [z, x] using hbin)
  simpa [weight, vel, τ, x, p] using hdisp

#print axioms chartClock_hasDerivAt
#print axioms chartState_hasDerivAt
#print axioms chartClockVelocity_continuousOn
#print axioms exists_sign_on_Icc
#print axioms nozero_box_log_integral

end Hilbert16.BoxKernels
