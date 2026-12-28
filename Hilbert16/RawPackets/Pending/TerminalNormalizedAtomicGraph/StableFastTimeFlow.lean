import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.TerminalModels.RealFactorCharts
import Hilbert16.TerminalModels.StableRealField
/-! # Analytic fixed fast-time segments of stable passages -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- Inverse damping and the original ordinary parameters, followed by
normalized fast time and state. -/
abbrev StableFastTimePoint (S : StableSpec) :=
  (ℝ × Space S.ordinaryDimension) × ℝ × ℝ

def stableFastTimeArgument (S : StableSpec) (A : ℝ) (w : StableFastTimePoint S) :
    Space (2 + S.ordinaryDimension) :=
  stableSlowArgument w.1.2 (A * w.1.1 * w.2.1) w.2.2

def stableFastTimeDomain (S : StableSpec) (A : ℝ) : Set (StableFastTimePoint S) :=
  {w | complexify (stableFastTimeArgument S A w) ∈ S.field.domain ∧
    |w.2.2| < S.stateRadius}

def stableFastTimeField (S : StableSpec) (A : ℝ) (w : StableFastTimePoint S) : ℝ :=
  -A * w.2.2 + A * w.1.1 * S.field.realValue (stableFastTimeArgument S A w)

theorem stableFastTimeArgument_analytic (S : StableSpec) (A : ℝ)
    (w : StableFastTimePoint S) : AnalyticAt ℝ (stableFastTimeArgument S A) w := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    · change AnalyticAt ℝ (fun u : StableFastTimePoint S => A * u.1.1 * u.2.1) w
      exact (analyticAt_const.mul (analyticAt_fst.comp analyticAt_fst)).mul
        (analyticAt_fst.comp analyticAt_snd)
    · change AnalyticAt ℝ (fun u : StableFastTimePoint S => u.2.2) w
      exact analyticAt_snd.comp analyticAt_snd
  · simp only [stableFastTimeArgument, stableSlowArgument, Fin.append_right]
    change AnalyticAt ℝ (fun u : StableFastTimePoint S => u.1.2 j) w
    exact ((ContinuousLinearMap.proj j : Space S.ordinaryDimension →L[ℝ] ℝ).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)

theorem stableFastTimeDomain_open (S : StableSpec) (A : ℝ) :
    IsOpen (stableFastTimeDomain S A) := by
  have harg : Continuous (stableFastTimeArgument S A) :=
    continuous_iff_continuousAt.mpr fun w => (stableFastTimeArgument_analytic S A w).continuousAt
  have hc := (complexifyLinear (2 + S.ordinaryDimension)).continuous.comp harg
  have hv : Continuous (fun w : StableFastTimePoint S => |w.2.2|) := by fun_prop
  exact (S.field.domain_open.preimage hc).inter (isOpen_lt hv continuous_const)

theorem stableFastTimeField_analytic (S : StableSpec) (A : ℝ) :
    AnalyticOnNhd ℝ (stableFastTimeField S A) (stableFastTimeDomain S A) := by
  intro w hw
  have hr : AnalyticAt ℝ (fun u : StableFastTimePoint S => u.1.1) w :=
    analyticAt_fst.comp analyticAt_fst
  have hz : AnalyticAt ℝ (fun u : StableFastTimePoint S => u.2.2) w :=
    analyticAt_snd.comp analyticAt_snd
  have hg : AnalyticAt ℝ (fun u => S.field.realValue (stableFastTimeArgument S A u)) w :=
    (bounded_field_real_analytic S.field _ hw.1).comp (stableFastTimeArgument_analytic S A w)
  exact (analyticAt_const.mul hz).add ((analyticAt_const.mul hr).mul hg)

/-- A fixed fast-time segment extends analytically to inverse damping zero.
Its reference transfer is the exact contraction of the input state. The
ordinary family is constructed around the actual limiting input and field
parameters, which need not lie in a small canonical input ball.
Source: 07-regular.tex:41–45,119–129;
10-terminal.tex:890–945,973–1029. -/
theorem stable_fixed_fast_time_flow (S : StableSpec) (A : ℝ) (hA : 0 ≤ A)
    (v : ℝ) (η : Space S.ordinaryDimension) (hv : |v| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    ∃ (U : Set ((ℝ × Space S.ordinaryDimension) × ℝ))
      (Φ : ((ℝ × Space S.ordinaryDimension) × ℝ) × ℝ → ℝ),
      IsOpen U ∧ ((0, η), v) ∈ U ∧
      AnalyticOnNhd ℝ Φ (U ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ w ∈ U, Φ (w, 0) = w.2) ∧
      (∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        (w.1, t, Φ (w, t)) ∈ stableFastTimeDomain S A ∧
        HasDerivAt (fun s => Φ (w, s))
          (stableFastTimeField S A (w.1, t, Φ (w, t))) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Φ (((0, η), v), t) = v * Real.exp (-A * t) := by
  let z : ℝ → ℝ := fun t => v * Real.exp (-A * t)
  have hroom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((0, η), t, z t) ∈ stableFastTimeDomain S A := by
    have he : Real.exp (-A * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hz : |z t| < S.stateRadius := by
      dsimp only [z]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (abs_nonneg v) he).trans_lt hv
    refine ⟨?_, hz⟩
    simpa [stableFastTimeArgument] using stableSlowArgument_room S η hη 0 (z t)
      (by constructor <;> norm_num) hz
  have hderiv (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt z (stableFastTimeField S A ((0, η), t, z t)) t := by
    have hd := (((hasDerivAt_id t).const_mul (-A)).exp).const_mul v
    convert hd using 1 <;> dsimp [z, stableFastTimeField] <;> ring
  obtain ⟨U, δ, Φ, hopen, hcontains, hδ, hanalytic, hinitial, hode, hreference⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along (stableFastTimeDomain_open S A)
      (stableFastTimeField_analytic S A) (0, η) z hroom hderiv
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-δ) (1 + δ) := fun _ ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨U, Φ, hopen, ?_, hanalytic.mono (Set.prod_mono le_rfl hsub), hinitial,
    fun w hw t ht => hode w hw t (hsub ht), ?_⟩
  · simpa [z] using hcontains
  · intro t ht
    simpa [z] using hreference t ht

end Hilbert16.RawPackets
