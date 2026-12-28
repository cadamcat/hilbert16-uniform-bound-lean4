import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
/-! # The readings of a retest on a connected room about an anchor

A retest in the same stage reads the old chart near each anchor of the new one.
Both sides of each reading are real analytic: the values of the slots on the
real domain, the current scales through their real scale functions, and the
old sides through the linear projection of the retention. Two analytic
functions which agree near a point agree on every preconnected set of their
common domain which contains it, so the readings hold on every preconnected
room about the anchor which lies in the real domain of the new chart and is
carried into the real domain of the old chart.
Source: `04-calculus.tex:1112–1114,1121–1135`, `05-elimination.tex:256–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source}

namespace Retention

/-- The projection of a retention is analytic. -/
theorem project_analytic (p : Retention E D) :
    AnalyticOnNhd ℝ p.project (univ : Set (Space (D.n + D.k))) := by
  rw [p.project_eq]
  exact fun x _ => ContinuousLinearMap.analyticAt _ x

/-- A retest in the same stage reads the old chart on every preconnected room
about a late anchor of the new chart which lies in the new real domain and is
carried into the old one. -/
theorem SameStage.reads_on {p : Retention E D} {sub : ℕ → ℕ} (h : p.SameStage sub) :
    ∀ᶠ a in atTop, ∀ S : Set (Space (D.n + D.k)), IsPreconnected S → D.anchors.point a ∈ S →
      S ⊆ D.field.core.realDomain → S ⊆ p.project ⁻¹' E.field.core.realDomain →
      ∀ x ∈ S, p.reads x := by
  obtain ⟨_, _, _, ⟨r, hr, tail⟩, _⟩ := h
  have proj := p.project_analytic
  filter_upwards [tail, D.anchors.ordinary_converges.eventually (ball_mem_nhds _ hr)]
    with a ha hord S hS h₀ hD hE
  obtain ⟨ε, hε, near⟩ := ha
  have c₁ : Continuous fun x : Space (D.n + D.k) => D.field.ordinaryInput x :=
    continuous_pi fun i => continuous_apply _
  have c₂ : Continuous fun x : Space (D.n + D.k) => D.field.freeInput x :=
    continuous_pi fun i => continuous_apply _
  have nhd : {x : Space (D.n + D.k) | dist (D.field.ordinaryInput x) D.b < r ∧
      dist (D.field.freeInput x) (D.field.freeInput (D.anchors.point a)) < ε} ∈
      𝓝 (D.anchors.point a) :=
    ((isOpen_lt (c₁.dist continuous_const) continuous_const).inter
      (isOpen_lt (c₂.dist continuous_const) continuous_const)).mem_nhds
      ⟨mem_ball.mp hord, show dist _ _ < ε by rw [dist_self]; exact hε⟩
  intro x hx
  refine ⟨hE hx, fun i => ?_, fun i => ?_⟩
  · have hF : AnalyticOnNhd ℝ (fun y => D.field.core.realScaleFunction y (p.node i)) S := fun y hy =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D.m => ℝ) (p.node i)).analyticAt _).comp
        (D.field.core.realScale_analytic y (hD hy))
    have hG : AnalyticOnNhd ℝ (fun y => E.field.core.realScaleFunction (p.project y) i) S := fun y hy =>
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin E.m => ℝ) i).analyticAt _).comp
        (E.field.core.realScale_analytic _ (hE hy))).comp (proj y trivial)
    have hFG : (fun y => D.field.core.realScaleFunction y (p.node i)) =ᶠ[𝓝 (D.anchors.point a)]
        fun y => E.field.core.realScaleFunction (p.project y) i := by
      filter_upwards [nhd] with y hy
      obtain ⟨inD, inE, _, scales, _⟩ := near y hy.1 hy.2
      have e := scales i
      rw [congrFun (RealPacketField.scale_eq_real D.field y inD) (p.node i),
        congrFun (RealPacketField.scale_eq_real E.field _ inE) i] at e
      exact e
    have eq := hF.eqOn_of_preconnected_of_eventuallyEq hG hS h₀ hFG hx
    rw [congrFun (RealPacketField.scale_eq_real D.field x (hD hx)) (p.node i),
      congrFun (RealPacketField.scale_eq_real E.field _ (hE hx)) i]
    exact eq
  · have hf : AnalyticOnNhd ℝ (D.slots (p.slot i)).value S := fun y hy =>
      (D.slots (p.slot i)).analytic y (by rw [D.history.slot_domain]; exact hD hy)
    have hg : AnalyticOnNhd ℝ ((E.slots i).value ∘ p.project) S := fun y hy =>
      ((E.slots i).analytic _ (by rw [E.history.slot_domain]; exact hE hy)).comp (proj y trivial)
    have hfg : (D.slots (p.slot i)).value =ᶠ[𝓝 (D.anchors.point a)] (E.slots i).value ∘ p.project := by
      filter_upwards [nhd] with y hy
      exact (near y hy.1 hy.2).2.2.2.2 i
    exact hf.eqOn_of_preconnected_of_eventuallyEq hg hS h₀ hfg hx

end Retention

#print axioms Retention.project_analytic
#print axioms Retention.SameStage.reads_on

end Hilbert16.CleanRoom
