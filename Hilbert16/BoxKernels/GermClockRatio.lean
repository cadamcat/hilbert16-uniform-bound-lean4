import Mathlib.Topology.Order.IntermediateValue
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.ChartDerivative
import Hilbert16.BoxKernels.GermChartDerivative
import Hilbert16.BoxKernels.GermLogRatio
import Hilbert16.Challenge
/-!
# Normalized clock ratio along an endpoint germ

The ratio `s = (log τ - log τ(0)) / (log τ(T) - log τ(0))` is a strictly
increasing bijection from the germ interval `[0, T]` onto `[0, 1]`. Its
derivative `clockVelocity / τ / Δ` stays positive.
Source: 09-subdivision.tex:148–158; 10-terminal.tex:146–173.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The normalized logarithmic ratio of a germ interval increases from `0`
to `1`, and every intermediate value is attained exactly once. -/
theorem germ_clock_ratio_strictMono (P : ScalarIdentityPiece A) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region) :
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append p (planeCoordinates (G.flow x s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let Δ : ℝ :=
      Real.log (τ (G.time x)) - Real.log (τ 0)
    let ratio : ℝ → ℝ := fun s => (Real.log (τ s) - Real.log (τ 0)) / Δ
    Δ ≠ 0 ∧ ratio 0 = 0 ∧ ratio (G.time x) = 1 ∧
      StrictMonoOn ratio (Icc (0 : ℝ) (G.time x)) ∧
      (∀ t ∈ Ioo (0 : ℝ) (G.time x),
        0 < P.clockVelocity (point t) / τ t / Δ) ∧
      Icc (0 : ℝ) 1 ⊆ ratio '' Icc (0 : ℝ) (G.time x) := by
  let T := G.time x
  have hT : 0 < T := G.time_positive x hx
  let point : ℝ → Space (a + 2) :=
    fun s => Fin.append p (planeCoordinates (G.flow x s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let Δ : ℝ := Real.log (τ T) - Real.log (τ 0)
  let ratio : ℝ → ℝ := fun s => (Real.log (τ s) - Real.log (τ 0)) / Δ
  let vel : ℝ → ℝ := fun s => P.clockVelocity (point s)
  let slope : ℝ → ℝ := fun s => vel s / τ s / Δ
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr <| by
    simpa [Δ, τ, point, T] using germ_clock_log_ne P p G hp hx hroom
  have hstart : ratio 0 = 0 := by simp [ratio]
  have hfinish : ratio T = 1 := by
    unfold ratio
    exact div_self hΔ
  have hcurve (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      HasDerivAt (G.flow x) ((A.field p).toFun (G.flow x s)) s := by
    have hto : (A.field p).toFun (G.flow x s) = V.toFun (G.flow x s) :=
      congrArg (fun W => W.toFun (G.flow x s)) hp
    have hsol := G.solution x hx s hs
    rwa [← hto] at hsol
  have hratio (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : HasDerivAt ratio (slope s) s := by
    have hlog := germ_clock_log_hasDerivAt P p G hp hx hs (hroom s hs)
    have hsub := hlog.sub_const (Real.log (τ 0))
    have hdiv := hsub.div_const Δ
    simpa [ratio, slope, vel, τ, point, Δ, T] using hdiv
  have hcont : ContinuousOn ratio (Icc (0 : ℝ) T) :=
    fun s hs => (hratio s hs).continuousAt.continuousWithinAt
  have hvelcont : ContinuousOn vel (Icc (0 : ℝ) T) := by
    simpa [vel, point] using
      (chartClockVelocity_continuousOn P p).comp'
        (fun s hs => (hcurve s hs).continuousAt.continuousWithinAt)
        (fun s hs => by simpa [point] using hroom s hs)
  have hτcont : ContinuousOn τ (Icc (0 : ℝ) T) := by
    intro s hs
    have hτderiv : HasDerivAt τ (vel s) s := by
      simpa [τ, vel, point] using chartClock_hasDerivAt P p (hcurve s hs) (hroom s hs)
    exact hτderiv.continuousAt.continuousWithinAt
  have hτne : ∀ s ∈ Icc (0 : ℝ) T, τ s ≠ 0 := fun s hs =>
    (P.positive_clock (point s) (hroom s hs)).ne'
  have hquot : ContinuousOn (fun s => vel s / τ s) (Icc (0 : ℝ) T) := by
    have hdiv := hvelcont.div hτcont hτne
    refine hdiv.congr fun s hs => ?_
    simp [Pi.div_apply]
  have hslopecont : ContinuousOn slope (Icc (0 : ℝ) T) := by
    have hdiv : ContinuousOn ((fun s => vel s / τ s) / fun _ : ℝ => Δ)
        (Icc (0 : ℝ) T) :=
      hquot.div (continuousOn_const : ContinuousOn (fun _ : ℝ => Δ) (Icc (0 : ℝ) T))
        (fun _ _ => hΔ)
    refine hdiv.congr fun s _hs => ?_
    simp [slope, Pi.div_apply]
  have hne : ∀ s ∈ Icc (0 : ℝ) T, slope s ≠ 0 := by
    intro s hs
    apply div_ne_zero
    · exact div_ne_zero (P.clock_nonzero (point s) (hroom s hs)) (hτne s hs)
    · exact hΔ
  obtain ⟨σ, hσ, hsign⟩ := exists_sign_on_Icc hT.le hslopecont hne
  have hunit : σ = 1 ∨ σ = -1 := by
    have hfac : (σ - 1) * (σ + 1) = 0 := by
      have : (σ - 1) * (σ + 1) = σ ^ 2 - 1 := by ring
      linarith [this, hσ]
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hpos : ∀ t ∈ Ioo (0 : ℝ) T, 0 < slope t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
    have habs : 0 < |slope t| := abs_pos.mpr (hne t ht')
    rcases hunit with rfl | rfl
    · have hvel : slope t = |slope t| := by simpa using hsign t ht'
      linarith
    · exfalso
      have hderivneg : ∀ s ∈ interior (Icc (0 : ℝ) T), deriv ratio s < 0 := by
        intro s hs
        rw [interior_Icc] at hs
        have hs' : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs
        rw [(hratio s hs').deriv]
        have hmul : -slope s = |slope s| := by simpa [neg_one_mul] using hsign s hs'
        have hneg' : slope s < 0 := by linarith [abs_pos.mpr (hne s hs')]
        exact hneg'
      have hanti := strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) T) hcont hderivneg
      have hlt := hanti ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
      linarith [hstart, hfinish, hlt]
  have hderivpos : ∀ s ∈ interior (Icc (0 : ℝ) T), 0 < deriv ratio s := by
    intro s hs
    rw [interior_Icc] at hs
    rw [(hratio s (Ioo_subset_Icc_self hs)).deriv]
    exact hpos s hs
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) T) hcont hderivpos
  have himage : Icc (0 : ℝ) 1 ⊆ ratio '' Icc (0 : ℝ) T := by
    simpa [hstart, hfinish] using intermediate_value_Icc hT.le hcont
  refine ⟨hΔ, hstart, hfinish, hmono, ?_, himage⟩
  intro t ht
  simpa [slope, vel, T] using hpos t ht

/-- Each normalized time has a unique physical preimage on the germ interval. -/
theorem exists_germ_clock_ratio_inverse (P : ScalarIdentityPiece A) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region) :
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append p (planeCoordinates (G.flow x s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let Δ : ℝ :=
      Real.log (τ (G.time x)) - Real.log (τ 0)
    let ratio : ℝ → ℝ := fun s => (Real.log (τ s) - Real.log (τ 0)) / Δ
    ∃ φ : ℝ → ℝ, ∀ s, s ∈ Icc (0 : ℝ) 1 →
      φ s ∈ Icc (0 : ℝ) (G.time x) ∧ ratio (φ s) = s ∧
        ∀ t ∈ Icc (0 : ℝ) (G.time x), ratio t = s → t = φ s := by
  let point : ℝ → Space (a + 2) :=
    fun s => Fin.append p (planeCoordinates (G.flow x s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let Δ : ℝ := Real.log (τ (G.time x)) - Real.log (τ 0)
  let ratio : ℝ → ℝ := fun s => (Real.log (τ s) - Real.log (τ 0)) / Δ
  have hfacts := germ_clock_ratio_strictMono P p G hp hx hroom
  have hmono : StrictMonoOn ratio (Icc (0 : ℝ) (G.time x)) := by
    simpa [point, τ, Δ, ratio] using hfacts.2.2.2.1
  have himage : Icc (0 : ℝ) 1 ⊆ ratio '' Icc (0 : ℝ) (G.time x) := by
    simpa [point, τ, Δ, ratio] using hfacts.2.2.2.2.2
  let φ : ℝ → ℝ := fun s =>
    if hs : s ∈ Icc (0 : ℝ) 1 then Classical.choose (himage hs) else 0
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

#print axioms germ_clock_ratio_strictMono
#print axioms exists_germ_clock_ratio_inverse

end Hilbert16.BoxKernels
