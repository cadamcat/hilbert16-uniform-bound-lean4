import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.ODEDependence
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
import Hilbert16.TerminalModels.AnalyticKernels
/-! # Scalar analytic dependence with independent initial-state arguments -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

def scalarInput (a : ℕ) (x : Space (a + 1)) : Space a × Space 1 :=
  (Fin.init x, fun _ => x (Fin.last a))

def scalarState (a : ℕ) (x : Space (a + 1) × ℝ × ℝ) : Space a × ℝ × Space 1 :=
  (Fin.init x.1, x.2.1, fun _ => x.2.2)

theorem scalarInput_analytic {a : ℕ} (x : Space (a + 1)) :
    AnalyticAt ℝ (scalarInput a) x := by
  apply AnalyticAt.prod
  · exact AnalyticAt.pi fun j =>
      (ContinuousLinearMap.proj j.castSucc : Space (a + 1) →L[ℝ] ℝ).analyticAt x
  · exact AnalyticAt.pi fun _ =>
      (ContinuousLinearMap.proj (Fin.last a) : Space (a + 1) →L[ℝ] ℝ).analyticAt x

theorem scalarState_analytic {a : ℕ} (x : Space (a + 1) × ℝ × ℝ) :
    AnalyticAt ℝ (scalarState a) x := by
  apply AnalyticAt.prod
  · exact AnalyticAt.pi fun j =>
      ((ContinuousLinearMap.proj j.castSucc : Space (a + 1) →L[ℝ] ℝ).analyticAt x.1).comp
        analyticAt_fst
  · exact (analyticAt_fst.comp analyticAt_snd).prod
      (AnalyticAt.pi fun _ => analyticAt_snd.comp analyticAt_snd)

/-- Analytic dependence supplies a scalar family with the initial state kept
as its own final independent coordinate. -/
theorem exists_analytic_scalar_flow (a : ℕ)
    (D : Set (Space a × ℝ × Space 1)) (hD : IsOpen D)
    (f : Space a × ℝ × Space 1 → Space 1) (hf : AnalyticOnNhd ℝ f D)
    (p₀ : Space a) (z : ℝ → ℝ)
    (hroom : ∀ t ∈ Icc (0 : ℝ) 1, (p₀, t, fun _ : Fin 1 => z t) ∈ D)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt z (f (p₀, t, fun _ : Fin 1 => z t) 0) t) :
    ∃ F : AnalyticScalarFlow (a + 1),
      Fin.snoc p₀ (z 0) ∈ F.domain ∧
      F.input = (fun x => x (Fin.last a)) ∧
      F.stateDomain = scalarState a ⁻¹' D ∧
      F.field = (fun x => f (scalarState a x) 0) := by
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun (s : ℝ) (_ : Fin 1) => z s)
        (f (p₀, t, fun _ : Fin 1 => z t)) t := by
    intro t ht
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    exact hz t ht
  obtain ⟨U, Φ, hU, hbase, hΦ, hinitial, hode⟩ :=
    Packages.analytic_ode_dependence_proof a 1 D hD f hf p₀
      (fun t _ => z t) hroom hpath
  have hone (y : Space 1) : (fun _ : Fin 1 => y 0) = y := by
    funext j
    fin_cases j
    rfl
  let F : AnalyticScalarFlow (a + 1) := {
    domain := scalarInput a ⁻¹' U
    domain_open := hU.preimage (continuous_iff_continuousAt.mpr
      (fun x => (scalarInput_analytic x).continuousAt))
    stateDomain := scalarState a ⁻¹' D
    stateDomain_open := hD.preimage (continuous_iff_continuousAt.mpr
      (fun x => (scalarState_analytic x).continuousAt))
    field := fun x => f (scalarState a x) 0
    field_analytic := by
      intro x hx
      exact analyticAt_pi_iff.mp ((hf _ hx).comp (scalarState_analytic x)) 0
    input := fun x => x (Fin.last a)
    input_analytic :=
      (ContinuousLinearMap.proj (Fin.last a) : Space (a + 1) →L[ℝ] ℝ).analyticOnNhd _
    solution := fun x t => Φ (scalarInput a x, t) 0
    initial := by
      intro x hx
      exact congrFun (hinitial _ _ hx) 0
    room := by
      intro x hx t ht
      change (Fin.init x, t, fun _ : Fin 1 => Φ (scalarInput a x, t) 0) ∈ D
      rw [hone]
      exact (hode _ _ hx t ht).1
    derivative := by
      intro x hx t ht
      have h := hasDerivAt_pi.mp (hode _ _ hx t ht).2 0
      simpa only [scalarInput, scalarState, hone] using h
    endpoint_analytic := by
      intro x hx
      have hmap : AnalyticAt ℝ (fun y => (scalarInput a y, (1 : ℝ))) x :=
        (scalarInput_analytic x).prod analyticAt_const
      have hcomp : AnalyticAt ℝ (fun y : Space (a + 1) => Φ (scalarInput a y, 1)) x :=
        AnalyticAt.comp (g := Φ) (f := fun y : Space (a + 1) => (scalarInput a y, (1 : ℝ)))
          (hΦ (scalarInput a x, 1) ⟨hx, by norm_num⟩) hmap
      exact analyticAt_pi_iff.mp hcomp 0 }
  refine ⟨F, ?_, rfl, rfl, rfl⟩
  change scalarInput a (Fin.snoc p₀ (z 0)) ∈ U
  simpa [scalarInput] using hbase

#print axioms exists_analytic_scalar_flow

end Hilbert16.TerminalModels
