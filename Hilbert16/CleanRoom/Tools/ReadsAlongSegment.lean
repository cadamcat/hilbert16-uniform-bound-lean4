import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
/-! # Readings along a segment of free inputs

A retained start reads its old chart at every point of a preconnected set inside
both real domains as soon as it reads near one of its points: the inputs, the
current scales and the slot values on both sides are analytic. In particular the
readings near a point extend along every segment of free inputs, with the ordinary
inputs fixed, which stays inside both free domains.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:84–98,256–281`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source}

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Readings near one point of a preconnected set inside both real domains extend
to the whole set. -/
theorem reads_on_preconnected (p : Retention E D) {U : Set (Space (D.n + D.k))}
    (conn : IsPreconnected U)
    (room : ∀ x ∈ U, x ∈ D.field.core.realDomain ∧ p.project x ∈ E.field.core.realDomain)
    {z : Space (D.n + D.k)} (hz : z ∈ U) (near : ∀ᶠ x in 𝓝 z, p.reads x) :
    ∀ x ∈ U, p.reads x := by
  let Pj : Space (D.n+D.k) →L[ℝ] Space (E.n+E.k) := coordinateSelector p.position
  have PjEq : (Pj : Space (D.n+D.k) → Space (E.n+E.k)) = p.project := p.project_eq.symm
  have projAn (x : Space (D.n+D.k)) : AnalyticAt ℝ p.project x := PjEq ▸ Pj.analyticAt x
  have localEq : ∀ᶠ x in 𝓝 z, x ∈ D.field.core.realDomain ∧ p.reads x :=
    Filter.Eventually.and (D.field.core.realDomain_open.mem_nhds (room z hz).1) near
  have current (i : Fin E.m) : EqOn
      (fun x => D.field.core.realScaleFunction x (p.node i))
      (fun x => E.field.core.realScaleFunction (p.project x) i) U := by
    have lhs : AnalyticOnNhd ℝ (fun x => D.field.core.realScaleFunction x (p.node i)) U := by
      intro x hx
      exact ((ContinuousLinearMap.proj (p.node i) : Space D.m →L[ℝ] ℝ).analyticAt _).comp
        (D.field.core.realScale_analytic x (room x hx).1)
    have rhs : AnalyticOnNhd ℝ (fun x => E.field.core.realScaleFunction (p.project x) i) U := by
      intro x hx
      exact ((ContinuousLinearMap.proj i : Space E.m →L[ℝ] ℝ).analyticAt _).comp
        ((E.field.core.realScale_analytic _ (room x hx).2).comp (projAn x))
    apply lhs.eqOn_of_preconnected_of_eventuallyEq rhs conn hz
    filter_upwards [localEq] with x eq
    have read := eq.2.2.1 i
    rwa [RealPacketField.scale_eq_real _ _ eq.1, RealPacketField.scale_eq_real _ _ eq.2.1] at read
  have slots (i : Fin (E.d+1)) : EqOn (D.slots (p.slot i)).value ((E.slots i).value ∘ p.project) U := by
    have lhs : AnalyticOnNhd ℝ (D.slots (p.slot i)).value U := by
      intro x hx
      exact (D.slots (p.slot i)).analytic x (by rw [D.history.ready.2.2.2]; exact (room x hx).1)
    have rhs : AnalyticOnNhd ℝ ((E.slots i).value ∘ p.project) U := by
      intro x hx
      exact ((E.slots i).analytic _ (by rw [E.history.ready.2.2.2]; exact (room x hx).2)).comp (projAn x)
    exact lhs.eqOn_of_preconnected_of_eventuallyEq rhs conn hz (localEq.mono fun _ eq => eq.2.2.2 i)
  intro x hx
  refine ⟨(room x hx).2, fun i => ?_, fun i => slots i hx⟩
  rw [RealPacketField.scale_eq_real _ _ (room x hx).1, RealPacketField.scale_eq_real _ _ (room x hx).2]
  exact current i hx

theorem project_ordinaryInput (p : Retention E D) (x : Space (D.n + D.k)) :
    E.field.ordinaryInput (p.project x) = fun j => D.field.ordinaryInput x (p.ordinary j) := by
  funext j
  simp [Retention.project, RealPacketField.ordinaryInput]

theorem project_freeInput (p : Retention E D) (x : Space (D.n + D.k)) :
    E.field.freeInput (p.project x) = fun j => D.field.freeInput x (p.free j) := by
  funext j
  simp [Retention.project, RealPacketField.freeInput]

/-- Readings near a point extend along a segment of free inputs, with the same
ordinary inputs, which stays inside the free domain of the start and whose retained
free inputs stay inside the free domain of the old chart. -/
theorem reads_of_free_segment (p : Retention E D) {x y : Space (D.n + D.k)}
    (near : ∀ᶠ z in 𝓝 x, p.reads z) (same : D.field.ordinaryInput y = D.field.ordinaryInput x)
    (ordinary : D.field.ordinaryInput x ∈ D.field.core.ordinaryDomain ∧
      E.field.ordinaryInput (p.project x) ∈ E.field.core.ordinaryDomain)
    (seg : segment ℝ (D.field.freeInput x) (D.field.freeInput y) ⊆
      {w | w ∈ D.field.core.freeDomain ∧ (fun j => w (p.free j)) ∈ E.field.core.freeDomain}) :
    p.reads y := by
  have room : ∀ u ∈ segment ℝ x y,
      u ∈ D.field.core.realDomain ∧ p.project u ∈ E.field.core.realDomain := by
    rintro u ⟨a, c, ha, hc, hac, rfl⟩
    have ord : D.field.ordinaryInput (a • x + c • y) = D.field.ordinaryInput x := by
      funext j
      have hj := congrFun same j
      simp only [RealPacketField.ordinaryInput, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      rw [hj, ← add_mul, hac, one_mul]
    have fr : D.field.freeInput (a • x + c • y) =
        a • D.field.freeInput x + c • D.field.freeInput y := by
      funext j
      simp [RealPacketField.freeInput]
    have inSeg : D.field.freeInput (a • x + c • y) ∈ segment ℝ (D.field.freeInput x) (D.field.freeInput y) := by
      rw [fr]
      exact ⟨a, c, ha, hc, hac, rfl⟩
    have good := seg inSeg
    refine ⟨(D.field.core.real_domain_product _).mpr ⟨?_, good.1⟩,
      (E.field.core.real_domain_product _).mpr ⟨?_, ?_⟩⟩
    · change D.field.ordinaryInput (a • x + c • y) ∈ D.field.core.ordinaryDomain
      rw [ord]
      exact ordinary.1
    · change E.field.ordinaryInput (p.project (a • x + c • y)) ∈ E.field.core.ordinaryDomain
      have o₂ := ordinary.2
      rw [project_ordinaryInput] at o₂
      rw [project_ordinaryInput, ord]
      exact o₂
    · change E.field.freeInput (p.project (a • x + c • y)) ∈ E.field.core.freeDomain
      rw [project_freeInput]
      exact good.2
  exact p.reads_on_preconnected (convex_segment x y).isPreconnected room (left_mem_segment ℝ x y) near y
    (right_mem_segment ℝ x y)

#print axioms reads_on_preconnected
#print axioms project_ordinaryInput
#print axioms project_freeInput
#print axioms reads_of_free_segment

end Hilbert16.CleanRoom.Retention
