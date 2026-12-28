import Mathlib.Topology.Order.IntermediateValue
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.BoxKernels.ChartDerivative
import Hilbert16.BoxKernels.NozeroNormalized
import Hilbert16.Challenge
/-!
# Normalized clock ratio on a nozero subarc

The ratio `s = (log τ - log τ(start)) / (log τ(finish) - log τ(start))`
is a strictly increasing bijection from the subarc onto `[0, 1]`. Its
derivative `clockVelocity / τ / Δ` stays positive.
Source: 10-terminal.tex:146–173.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The normalized logarithmic ratio of an actual subarc increases from `0`
to `1`, and every intermediate value is attained exactly once. -/
theorem nozero_clock_ratio_strictMono {P : ScalarIdentityPiece A}
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (subarc : ScalarSubarc P V curve start finish) :
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append (A.parameter V) (planeCoordinates (curve s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let Δ : ℝ := Real.log (τ finish) - Real.log (τ start)
    let ratio : ℝ → ℝ := fun s => (Real.log (τ s) - Real.log (τ start)) / Δ
    Δ ≠ 0 ∧ ratio start = 0 ∧ ratio finish = 1 ∧
      StrictMonoOn ratio (Icc start finish) ∧
      (∀ t ∈ Ioo start finish, 0 < P.clockVelocity (point t) / τ t / Δ) ∧
      Icc (0 : ℝ) 1 ⊆ ratio '' Icc start finish := by
  let p := A.parameter V
  have hrecovery : A.field p = V := A.recovery V subarc.degree
  let point : ℝ → Space (a + 2) := fun s => Fin.append p (planeCoordinates (curve s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let Δ : ℝ := Real.log (τ finish) - Real.log (τ start)
  let ratio : ℝ → ℝ := fun s => (Real.log (τ s) - Real.log (τ start)) / Δ
  let vel : ℝ → ℝ := fun s => P.clockVelocity (point s)
  let slope : ℝ → ℝ := fun s => vel s / τ s / Δ
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr <| by
    simpa [Δ, τ, point, p] using nozero_clock_log_ne P subarc
  have hstart : ratio start = 0 := by simp [ratio]
  have hfinish : ratio finish = 1 := by
    unfold ratio
    exact div_self hΔ
  have hadm (s : ℝ) (hs : s ∈ Icc start finish) : point s ∈ P.region :=
    subarc.admissible s hs
  have hcurve (s : ℝ) : HasDerivAt curve ((A.field p).toFun (curve s)) s := by
    simpa [hrecovery] using subarc.solution s
  have hratio (s : ℝ) (hs : s ∈ Icc start finish) : HasDerivAt ratio (slope s) s := by
    have hlog := chartClock_log_hasDerivAt P p (hcurve s) (hadm s hs)
    have hsub := hlog.sub_const (Real.log (τ start))
    have hdiv := hsub.div_const Δ
    simpa [ratio, slope, vel, τ, point, Δ] using hdiv
  have hcont : ContinuousOn ratio (Icc start finish) :=
    fun s hs => (hratio s hs).continuousAt.continuousWithinAt
  have hvelcont : ContinuousOn vel (Icc start finish) := by
    simpa [vel, point] using
      (chartClockVelocity_continuousOn P p).comp'
        (fun s _hs => (hcurve s).continuousAt.continuousWithinAt)
        (fun s hs => by simpa [point] using hadm s hs)
  have hτcont : ContinuousOn τ (Icc start finish) := by
    intro s hs
    have hτderiv : HasDerivAt τ (vel s) s := by
      simpa [τ, vel, point] using chartClock_hasDerivAt P p (hcurve s) (hadm s hs)
    exact hτderiv.continuousAt.continuousWithinAt
  have hτne : ∀ s ∈ Icc start finish, τ s ≠ 0 := fun s hs =>
    (P.positive_clock (point s) (hadm s hs)).ne'
  have hquot : ContinuousOn (fun s => vel s / τ s) (Icc start finish) := by
    have hdiv := hvelcont.div hτcont hτne
    refine hdiv.congr fun s hs => ?_
    simp [Pi.div_apply]
  have hslopecont : ContinuousOn slope (Icc start finish) := by
    have hdiv : ContinuousOn ((fun s => vel s / τ s) / fun _ : ℝ => Δ) (Icc start finish) :=
      hquot.div (continuousOn_const : ContinuousOn (fun _ : ℝ => Δ) (Icc start finish))
        (fun _ _ => hΔ)
    refine hdiv.congr fun s _hs => ?_
    simp [slope, Pi.div_apply]
  have hne : ∀ s ∈ Icc start finish, slope s ≠ 0 := by
    intro s hs
    apply div_ne_zero
    · exact div_ne_zero (P.clock_nonzero (point s) (hadm s hs)) (hτne s hs)
    · exact hΔ
  obtain ⟨σ, hσ, hsign⟩ := exists_sign_on_Icc subarc.ordered.le hslopecont hne
  have hunit : σ = 1 ∨ σ = -1 := by
    have hfac : (σ - 1) * (σ + 1) = 0 := by
      have : (σ - 1) * (σ + 1) = σ ^ 2 - 1 := by ring
      linarith [this, hσ]
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hpos : ∀ t ∈ Ioo start finish, 0 < slope t := by
    intro t ht
    have ht' : t ∈ Icc start finish := Ioo_subset_Icc_self ht
    have habs : 0 < |slope t| := abs_pos.mpr (hne t ht')
    rcases hunit with rfl | rfl
    · have hvel : slope t = |slope t| := by simpa using hsign t ht'
      linarith
    · exfalso
      have hderivneg : ∀ s ∈ interior (Icc start finish), deriv ratio s < 0 := by
        intro s hs
        rw [interior_Icc] at hs
        have hs' : s ∈ Icc start finish := Ioo_subset_Icc_self hs
        rw [(hratio s hs').deriv]
        have hmul : -slope s = |slope s| := by simpa [neg_one_mul] using hsign s hs'
        have hneg' : slope s < 0 := by linarith [abs_pos.mpr (hne s hs')]
        exact hneg'
      have hanti := strictAntiOn_of_deriv_neg (convex_Icc start finish) hcont hderivneg
      have hlt := hanti ⟨le_rfl, subarc.ordered.le⟩ ⟨subarc.ordered.le, le_rfl⟩ subarc.ordered
      linarith [hstart, hfinish, hlt]
  have hderivpos : ∀ s ∈ interior (Icc start finish), 0 < deriv ratio s := by
    intro s hs
    rw [interior_Icc] at hs
    rw [(hratio s (Ioo_subset_Icc_self hs)).deriv]
    exact hpos s hs
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc start finish) hcont hderivpos
  have himage : Icc (0 : ℝ) 1 ⊆ ratio '' Icc start finish := by
    simpa [hstart, hfinish] using intermediate_value_Icc subarc.ordered.le hcont
  refine ⟨hΔ, hstart, hfinish, hmono, ?_, himage⟩
  intro t ht
  simpa [slope, vel] using hpos t ht

/-- Each normalized time has a unique physical preimage on the subarc. -/
theorem exists_nozero_clock_ratio_inverse {P : ScalarIdentityPiece A}
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (subarc : ScalarSubarc P V curve start finish) :
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append (A.parameter V) (planeCoordinates (curve s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let Δ : ℝ := Real.log (τ finish) - Real.log (τ start)
    let ratio : ℝ → ℝ := fun s => (Real.log (τ s) - Real.log (τ start)) / Δ
    ∃ φ : ℝ → ℝ, ∀ s, s ∈ Icc (0 : ℝ) 1 →
      φ s ∈ Icc start finish ∧ ratio (φ s) = s ∧
        ∀ t ∈ Icc start finish, ratio t = s → t = φ s := by
  let point : ℝ → Space (a + 2) :=
    fun s => Fin.append (A.parameter V) (planeCoordinates (curve s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let Δ : ℝ := Real.log (τ finish) - Real.log (τ start)
  let ratio : ℝ → ℝ := fun s => (Real.log (τ s) - Real.log (τ start)) / Δ
  have hfacts := nozero_clock_ratio_strictMono (P := P) subarc
  have hmono : StrictMonoOn ratio (Icc start finish) := by
    simpa [point, τ, Δ, ratio] using hfacts.2.2.2.1
  have himage : Icc (0 : ℝ) 1 ⊆ ratio '' Icc start finish := by
    simpa [point, τ, Δ, ratio] using hfacts.2.2.2.2.2
  let φ : ℝ → ℝ := fun s =>
    if hs : s ∈ Icc (0 : ℝ) 1 then Classical.choose (himage hs) else start
  refine ⟨φ, ?_⟩
  intro s hs
  have hspec := Classical.choose_spec (himage hs)
  have hφ : φ s = Classical.choose (himage hs) := dite_eq_left hs
  refine ⟨?_, ?_, ?_⟩
  · rw [hφ]
    exact hspec.1
  · rw [hφ]
    exact hspec.2
  · intro t ht hteq
    rw [hφ]
    exact hmono.injOn ht hspec.1 (hteq.trans hspec.2.symm)

#print axioms nozero_clock_ratio_strictMono
#print axioms exists_nozero_clock_ratio_inverse

end Hilbert16.BoxKernels
