import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.ComplexifiedSeries
import Hilbert16.TerminalModels.StableRealField
/-! # Bounded holomorphic extensions of actual real analytic germs -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Filter Set Metric
open scoped Topology

/-- Complexifying the actual multilinear coefficients gives a bounded
holomorphic field whose real restriction equals the original function
throughout the admitted real domain. -/
theorem bounded_holomorphic_real_germ {n : ℕ} (f : Space n → ℝ) (c : Space n)
    (hf : AnalyticAt ℝ f c) :
    ∃ g : BoundedAnalyticField n, complexify c ∈ g.domain ∧
      ∀ x : Space n, complexify x ∈ g.domain → g.realValue x = f x := by
  have hshift : AnalyticAt ℝ (fun x : Space n => f (c + x)) 0 := by
    apply AnalyticAt.comp (g := f) (f := fun x : Space n => c + x)
    · simpa only [add_zero] using hf
    · exact analyticAt_const.add analyticAt_id
  obtain ⟨p, hp⟩ := hshift
  obtain ⟨hcomplex, hreal⟩ := complexifiedSeries_realizes p hp
  let F : ComplexSpace n → ℂ := fun z => (complexifiedSeries p).sum (z - complexify c)
  have hF : AnalyticAt ℂ F (complexify c) := by
    apply AnalyticAt.comp (g := (complexifiedSeries p).sum)
      (f := fun z : ComplexSpace n => z - complexify c)
    · simpa only [sub_self] using hcomplex
    · exact analyticAt_id.sub analyticAt_const
  have ht : Tendsto (fun x : Space n => x - c) (𝓝 c) (𝓝 0) := by
    simpa only [Pi.sub_apply, id_eq, sub_self] using!
      (continuous_id.sub continuous_const : Continuous (fun x : Space n => x - c)).tendsto c
  have hrealF : ∀ᶠ x in 𝓝 c, F (complexify x) = (f x : ℂ) := by
    filter_upwards [ht.eventually hreal] with x hx
    have hsub : complexify x - complexify c = complexify (x - c) := by
      ext j
      simp only [complexify, Pi.sub_apply, Complex.ofReal_sub]
    have hadd : c + (x - c) = x := by abel
    change (complexifiedSeries p).sum (complexify x - complexify c) = _
    rw [hsub]
    simpa only [hadd] using hx
  obtain ⟨ρ, hρ, hidentity⟩ := Metric.nhds_basis_ball.mem_iff.mp hrealF
  let A : Set (ComplexSpace n) := {z | AnalyticAt ℂ F z}
  let V := ball (complexify c) ρ ∩ A
  let B := ‖F (complexify c)‖ + 1
  let U := V ∩ F ⁻¹' ball 0 B
  have hA : IsOpen A := isOpen_analyticAt ℂ F
  have hV : IsOpen V := isOpen_ball.inter hA
  have hcont : ContinuousOn F V := fun z hz => hz.2.continuousAt.continuousWithinAt
  have hU : IsOpen U := hcont.isOpen_inter_preimage hV isOpen_ball
  have hrealU (x : Space n) (hx : complexify x ∈ U) : F (complexify x) = (f x : ℂ) := by
    apply hidentity
    simpa only [mem_ball, dist_eq_norm, norm_complexify_sub] using hx.1.1
  let g : BoundedAnalyticField n := {
    domain := U
    domain_open := hU
    value := F
    analytic := fun z hz => hz.1.2
    bound := B
    bound_positive := by dsimp only [B]; positivity
    bounded := fun z hz => (by simpa only [mem_preimage, mem_ball, dist_zero_right]
      using hz.2 : ‖F z‖ < B).le
    real_values := fun x hx => by
      change (F (complexify x)).im = 0
      rw [hrealU x hx, Complex.ofReal_im] }
  refine ⟨g, ?_, ?_⟩
  · refine ⟨⟨mem_ball_self hρ, hF⟩, ?_⟩
    change dist (F (complexify c)) 0 < B
    rw [dist_zero_right]
    dsimp only [B]
    linarith
  · intro x hx
    change (F (complexify x)).re = f x
    rw [hrealU x hx, Complex.ofReal_re]

/-- Shrinking the complex field also retains any prescribed real germ
property throughout its admitted independent real domain. -/
theorem bounded_holomorphic_real_germ_with_properties {n : ℕ}
    (f : Space n → ℝ) (c : Space n) (hf : AnalyticAt ℝ f c)
    (P : Space n → Prop) (hP : ∀ᶠ x in 𝓝 c, P x) :
    ∃ g : BoundedAnalyticField n, complexify c ∈ g.domain ∧
      ∀ x : Space n, complexify x ∈ g.domain → g.realValue x = f x ∧ P x := by
  obtain ⟨g, hc, hreal⟩ := bounded_holomorphic_real_germ f c hf
  obtain ⟨ρ, hρ, hinside⟩ := Metric.nhds_basis_ball.mem_iff.mp hP
  let b : BoundedAnalyticField n := {
    domain := g.domain ∩ ball (complexify c) ρ
    domain_open := g.domain_open.inter isOpen_ball
    value := g.value
    analytic := fun z hz => g.analytic z hz.1
    bound := g.bound
    bound_positive := g.bound_positive
    bounded := fun z hz => g.bounded z hz.1
    real_values := fun x hx => g.real_values x hx.1 }
  refine ⟨b, ⟨hc, mem_ball_self hρ⟩, ?_⟩
  intro x hx
  refine ⟨hreal x hx.1, hinside ?_⟩
  simpa only [mem_ball, dist_eq_norm, norm_complexify_sub] using hx.2

#print axioms bounded_holomorphic_real_germ
#print axioms bounded_holomorphic_real_germ_with_properties

end Hilbert16.TerminalModels
