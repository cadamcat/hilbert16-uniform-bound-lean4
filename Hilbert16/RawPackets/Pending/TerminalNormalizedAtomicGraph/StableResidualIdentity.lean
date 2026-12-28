import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.TerminalModels.RealFactorCharts
import Hilbert16.TerminalModels.StableKernel
import Hilbert16.TerminalModels.StableRealField
/-! # Exact independent reconstruction from residual stable flows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.TerminalModels

theorem stableResidualShift_real_slow {p : ℕ} (η : Space p) (δ t z : ℝ) :
    stableResidualShift (stableSlowArgument (stableResidualParameter η δ) t z) = δ := by
  simp [stableResidualShift, stableSlowArgument, stableResidualParameter]

theorem stableResidualArgument_real_slow {p : ℕ} (η : Space p) (δ t z : ℝ) :
    stableResidualArgument (stableSlowArgument (stableResidualParameter η δ) t z) =
      stableSlowArgument η (δ + (1 - δ) * t) z := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · fin_cases i <;> simp only [stableResidualArgument, Fin.append_left,
      Matrix.cons_val_zero, Matrix.cons_val_one, stableResidualShift_real_slow] <;> rfl
  · simp [stableResidualArgument, stableSlowArgument, stableResidualParameter]

theorem StableResidualField.real_field {S : StableSpec} {η₀ : Space S.ordinaryDimension}
    (b : StableResidualField S η₀) (η : Space S.ordinaryDimension) (δ t z : ℝ)
    (hx : complexify (stableSlowArgument (stableResidualParameter η δ) t z) ∈ b.field.domain) :
    b.field.realValue (stableSlowArgument (stableResidualParameter η δ) t z) =
      (1 - δ) * S.field.realValue (stableSlowArgument η (δ + (1 - δ) * t) z) := by
  let w : Space (2 + (S.ordinaryDimension + 1)) :=
    stableSlowArgument (stableResidualParameter η δ) t z
  have hb : b.field.realValue w = (stableResidualForcing S (complexify w)).re :=
    congrArg Complex.re (congrFun b.value (complexify w))
  have hr : (stableResidualForcing S (complexify w)).re =
      (1 - stableResidualShift w) * S.field.realValue (stableResidualArgument w) :=
    congrArg Complex.re (stableResidualForcing_real S w (b.source_domain hx))
  calc b.field.realValue w = (stableResidualForcing S (complexify w)).re := hb
    _ = (1 - stableResidualShift w) * S.field.realValue (stableResidualArgument w) := hr
    _ = (1 - δ) * S.field.realValue (stableSlowArgument η (δ + (1 - δ) * t) z) := by
      dsimp only [w]
      rw [stableResidualShift_real_slow, stableResidualArgument_real_slow]

def stableResidualODEArgument {p : ℕ} (η : Space p) (δ : ℝ) (w : ℝ × ℝ) :
    Space (2 + p) := stableSlowArgument η (δ + (1 - δ) * w.1) w.2

theorem stableResidualODEArgument_analytic {p : ℕ} (η : Space p) (δ : ℝ) (w : ℝ × ℝ) :
    AnalyticAt ℝ (stableResidualODEArgument η δ) w := by
  have ht : AnalyticAt ℝ (fun u : ℝ × ℝ => (δ + (1 - δ) * u.1, u.2)) w :=
    (analyticAt_const.add (analyticAt_const.mul analyticAt_fst)).prod analyticAt_snd
  exact (analyticAt_stableSlowArgument η _).comp ht

/-- Equality of the residual and original flows holds for the old independent
arguments. The new clock and shift stay independent in the residual family;
their exact relation is used only in this reconstruction identity.
Source: 10-terminal.tex:890–945,973–1029; 07-regular.tex:41–45. -/
theorem stable_residual_flow_identity {a d : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) {η₀ : Space S.ordinaryDimension}
    (b : StableResidualField S η₀) {J : ScalarKernel d}
    (D : StableCertificate J b.spec) (x : Space a) (hx : x ∈ K.domain)
    (y : Space d) (hy : y ∈ J.domain) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hclock : (D.layout y).1 = (1 - δ) * (C.layout x).1)
    (hparameter : (D.layout y).2.2 = stableResidualParameter (C.layout x).2.2 δ)
    (hinitial : (D.layout y).2.1 = K.solution x δ) :
    ∀ t ∈ Icc (0 : ℝ) 1, J.solution y t = K.solution x (δ + (1 - δ) * t) := by
  let η := (C.layout x).2.2
  let F : ℝ × ℝ → ℝ := fun w => -(D.layout y).1 * w.2 +
    (1 - δ) * S.field.realValue (stableResidualODEArgument η δ w)
  let O : Set (ℝ × ℝ) :=
    {w | complexify (stableResidualODEArgument η δ w) ∈ S.field.domain}
  let z : ℝ → ℝ := fun t => K.solution x (δ + (1 - δ) * t)
  have hF : AnalyticOnNhd ℝ F O := by
    intro w hw
    exact (analyticAt_const.mul analyticAt_snd).add
      (analyticAt_const.mul ((bounded_field_real_analytic S.field _ hw).comp
        (stableResidualODEArgument_analytic η δ w)))
  have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      δ + (1 - δ) * t ∈ Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [ht.1, ht.2, mul_nonneg (by linarith : 0 ≤ 1 - δ) ht.1]
  have hnewroom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      complexify (stableSlowArgument (stableResidualParameter η δ) t (J.solution y t)) ∈
        b.field.domain := by
    have hparam := ((D.admitted y).mp hy).2.2.trans D.parameterSlack_small
    have hstate := D.trajectory_room y hy t ht
    have hr := stableSlowArgument_room b.spec (D.layout y).2.2 hparam t (J.solution y t) ht hstate
    rw [hparameter] at hr
    exact hr
  have hnew (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (J.solution y) (F (t, J.solution y t)) t := by
    have hd := J.solution_derivative y hy t ht
    have hf : J.field (y, t, J.solution y t) = -(D.layout y).1 * J.solution y t +
        b.spec.field.realValue (stableSlowArgument (D.layout y).2.2 t (J.solution y t)) := by
      simpa only [stableSlowArgument_nested] using
        D.field_identity y t (J.solution y t) (J.solution_room y hy t ht) hy
    rw [hparameter] at hf
    change J.field (y, t, J.solution y t) = -(D.layout y).1 * J.solution y t +
      b.field.realValue (stableSlowArgument (stableResidualParameter η δ) t (J.solution y t)) at hf
    rw [b.real_field η δ t _ (hnewroom t ht)] at hf
    simpa only [F, stableResidualODEArgument, η, hf] using hd
  have hold (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt z (F (t, z t)) t := by
    have hscale : HasDerivAt (fun s : ℝ => δ + (1 - δ) * s) (1 - δ) t := by
      simpa using ((hasDerivAt_id t).const_mul (1 - δ)).const_add δ
    have hd := (K.solution_derivative x hx _ (htime t ht)).comp t hscale
    have hf : K.field (x, δ + (1 - δ) * t, z t) = -(C.layout x).1 * z t +
        S.field.realValue (stableSlowArgument η (δ + (1 - δ) * t) (z t)) := by
      simpa only [η, stableSlowArgument_nested] using
        C.field_identity x (δ + (1 - δ) * t) (z t)
          (K.solution_room x hx _ (htime t ht)) hx
    convert hd using 1
    · rfl
    · dsimp only [F, stableResidualODEArgument, η]
      rw [hclock, hf]
      ring
  have hinit : J.solution y 0 = z 0 := by
    calc J.solution y 0 = J.input y := J.solution_initial y hy
      _ = (D.layout y).2.1 := D.input_identity y hy
      _ = K.solution x δ := hinitial
      _ = z 0 := by simp only [z, mul_zero, add_zero]
  apply Hilbert16.Flows.eqOn_Icc_of_analytic_right hF
    (HasDerivAt.continuousOn hnew) _
    (fun t ht => (hnew t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (HasDerivAt.continuousOn hold)
    (fun t ht => (hold t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hinit
  intro t ht
  change complexify (stableResidualODEArgument η δ (t, J.solution y t)) ∈ S.field.domain
  have harg := b.source_domain (hnewroom t ht)
  change stableResidualArgument (complexify _) ∈ S.field.domain at harg
  simpa only [stableResidualArgument_complexify, stableResidualArgument_real_slow,
    stableResidualODEArgument] using harg

end Hilbert16.RawPackets
