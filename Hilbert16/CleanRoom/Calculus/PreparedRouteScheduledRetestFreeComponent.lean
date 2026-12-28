import Mathlib.Topology.Connected.LocallyConnected
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
/-! # Continuation of the paired readings on the common free domain -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : ScheduledPreparedEndpoint source}
  (p : ScheduledPreparedRetention E D)

/-- Continue the real identities from a neighborhood of one admitted
point through a preconnected part of the common real product.
Source: `04-calculus.tex:1121–1135`, `05-elimination.tex:233–245,439–506`. -/
theorem atPoint_on_preconnected_of_germ {x₀ : Space (D.n + D.k)} {U : Set (Space (D.n + D.k))}
    (connected : IsPreconnected U) (anchor : x₀ ∈ U)
    (target : U ⊆ D.field.core.realDomain) (original : MapsTo p.project U E.field.core.realDomain)
    (germ : ∀ᶠ x in 𝓝 x₀, p.AtPoint x) :
    ∀ x ∈ U, p.AtPoint x := by
  have roots : EqOn D.chain.rootMap.map (E.chain.rootMap.map ∘ p.project) U := by
    apply (D.chain.rootMap.analytic.mono target).eqOn_of_preconnected_of_eventuallyEq
      (fun x hx => (E.chain.rootMap.analytic _ (original hx)).comp (p.project_analytic x))
      connected anchor
    exact germ.mono fun _ hx => hx.map
  have scaleAnalytic {V : ScheduledPreparedEndpoint source} {x : Space (V.n + V.k)}
      (hx : x ∈ V.field.core.realDomain) : AnalyticAt ℝ V.field.scale x := by
    apply (V.field.core.realScale_analytic x hx).congr
    filter_upwards [V.field.core.realDomain_open.mem_nhds hx] with y hy
    exact (RealPacketField.scale_eq_real _ _ hy).symm
  have scale (i : Fin E.m) :
      EqOn (fun y => D.field.scale y (p.node i)) (fun y => E.field.scale (p.project y) i) U := by
    have a₁ : AnalyticOnNhd ℝ (fun y => D.field.scale y (p.node i)) U := fun y hy =>
      ((ContinuousLinearMap.proj (p.node i) : Space D.m →L[ℝ] ℝ).analyticAt _).comp
        (scaleAnalytic (target hy))
    have a₂ : AnalyticOnNhd ℝ (fun y => E.field.scale (p.project y) i) U := fun y hy =>
      ((ContinuousLinearMap.proj i : Space E.m →L[ℝ] ℝ).analyticAt _).comp
        ((scaleAnalytic (original hy)).comp (p.project_analytic y))
    exact a₁.eqOn_of_preconnected_of_eventuallyEq a₂ connected anchor
      (germ.mono fun _ hy => hy.scale i)
  have values (i : Fin (E.d + 1)) :
      EqOn (D.slots (p.slot i)).value ((E.slots i).value ∘ p.project) U := by
    have a₁ : AnalyticOnNhd ℝ (D.slots (p.slot i)).value U := fun y hy =>
      (D.slots (p.slot i)).analytic _ ((D.chain.rawReady.2.2.2 _).symm.subset (target hy))
    have a₂ : AnalyticOnNhd ℝ ((E.slots i).value ∘ p.project) U := fun y hy =>
      ((E.slots i).analytic _ ((E.chain.rawReady.2.2.2 i).symm.subset (original hy))).comp (p.project_analytic y)
    exact a₁.eqOn_of_preconnected_of_eventuallyEq a₂ connected anchor
      (germ.mono fun _ hy => hy.value i)
  exact fun x hx => ⟨target hx, original hx, roots hx, fun i => scale i hx, fun i => values i hx⟩

theorem SameStage.atPoint_near_anchors {clock : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}
    (same : p.SameStage clock compare) :
    ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a), p.AtPoint x := by
  obtain ⟨r, hr, room⟩ := same.common
  filter_upwards [room, D.anchors.ordinary_converges.eventually (ball_mem_nhds _ hr)] with a access near
  obtain ⟨ε, hε, localRoom⟩ := access
  have ordinary : Continuous (D.field.ordinaryInput) := continuous_pi fun _ => continuous_apply _
  have free : Continuous (D.field.freeInput) := continuous_pi fun _ => continuous_apply _
  filter_upwards [ordinary.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds near),
    free.continuousAt.tendsto.eventually (ball_mem_nhds _ hε)] with y hy hfree
  exact localRoom y (mem_ball.mp hy) (mem_ball.mp hfree)

def freeDomain : Set (Space D.k) :=
  D.field.core.freeDomain ∩ (coordinateSelector (𝕜 := ℝ) p.free) ⁻¹' E.field.core.freeDomain

theorem freeDomain_open : IsOpen p.freeDomain :=
  D.field.core.freeDomain_open.inter
    (E.field.core.freeDomain_open.preimage (coordinateSelector (𝕜 := ℝ) p.free).continuous)

/-- Once the corrected free tuple is in the same component, all
retained identities hold on a common ordinary ball over that
component. In particular no thickness in the original free directions
is required for a displacement of inserted inputs.
Source: `04-calculus.tex:1121–1135`, `05-elimination.tex:96–98,387–400,495–506`. -/
theorem correctionRoom_of_component {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}
    (same : p.SameStage sub compare) (point : ℕ → Space (D.n + D.k))
    (inside : ∀ᶠ a in atTop, D.field.freeInput (point a) ∈
      connectedComponentIn p.freeDomain (D.field.freeInput (D.anchors.point a))) :
    p.CorrectionRoom point := by
  let ord := coordinateSelector (𝕜 := ℝ) p.ordinary
  have admissible : ∀ᶠ t in 𝓝 D.b, t ∈ D.field.core.ordinaryDomain ∧ ord t ∈ E.field.core.ordinaryDomain := by
    have tend := ord.continuous.tendsto D.b
    rw [show ord D.b = E.b from funext p.base] at tend
    have near : ∀ᶠ t in 𝓝 D.b, t ∈ D.field.core.ordinaryDomain :=
      D.field.core.ordinaryDomain_open.mem_nhds D.field.core.ordinary_contains
    exact near.and
      (tend.eventually (E.field.core.ordinaryDomain_open.mem_nhds E.field.core.ordinary_contains))
  obtain ⟨r, hr, ordRoom⟩ := Metric.mem_nhds_iff.mp admissible
  refine ⟨r, hr, ?_⟩
  filter_upwards [inside, D.anchors.ordinary_converges.eventually (ball_mem_nhds D.b hr),
    SameStage.atPoint_near_anchors p same] with a corrected near germ
  let y := D.anchors.point a
  let V := connectedComponentIn p.freeDomain (D.field.freeInput y)
  have oldOrd (x : Space (D.n + D.k)) :
      E.field.ordinaryInput (p.project x) = ord (D.field.ordinaryInput x) :=
    by
      funext i
      change p.project x (Fin.castAdd E.k i) = x (Fin.castAdd D.k (p.ordinary i))
      exact Fin.append_left _ _ i
  have oldFree (x : Space (D.n + D.k)) :
      E.field.freeInput (p.project x) = coordinateSelector (𝕜 := ℝ) p.free (D.field.freeInput x) :=
    by
      funext j
      change p.project x (Fin.natAdd E.n j) = x (Fin.natAdd D.n (p.free j))
      exact Fin.append_right _ _ j
  have initial : D.field.freeInput y ∈ V := by
    apply mem_connectedComponentIn
    refine ⟨((D.field.core.real_domain_product _).mp germ.self_of_nhds.target).2, ?_⟩
    change coordinateSelector (𝕜 := ℝ) p.free (D.field.freeInput y) ∈ E.field.core.freeDomain
    rw [← oldFree]
    exact ((E.field.core.real_domain_product _).mp germ.self_of_nhds.original).2
  have connected : IsPreconnected V := isPreconnected_connectedComponentIn
  refine ⟨V, p.freeDomain_open.connectedComponentIn, connected, initial, corrected, ?_⟩
  let W := productSet (ball D.b r) V
  have target : W ⊆ D.field.core.realDomain := by
    intro x hx
    exact (D.field.core.real_domain_product _).mpr
      ⟨(ordRoom hx.1).1, (connectedComponentIn_subset _ _ hx.2).1⟩
  have original : MapsTo p.project W E.field.core.realDomain := by
    intro x hx
    apply (E.field.core.real_domain_product _).mpr
    change E.field.ordinaryInput (p.project x) ∈ E.field.core.ordinaryDomain ∧
      E.field.freeInput (p.project x) ∈ E.field.core.freeDomain
    rw [oldOrd, oldFree]
    exact ⟨(ordRoom hx.1).2, (connectedComponentIn_subset _ _ hx.2).2⟩
  exact fun x hx hV => p.atPoint_on_preconnected_of_germ
    (product_preconnected (convex_ball D.b r).isPreconnected connected)
    ⟨near, initial⟩ target original germ x ⟨hx, hV⟩

#print axioms atPoint_on_preconnected_of_germ
#print axioms SameStage.atPoint_near_anchors
#print axioms correctionRoom_of_component

end Hilbert16.CleanRoom.ScheduledPreparedRetention
