import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Lifting an anchor correction through retained inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

open Classical in
private def extendCoordinates {a b : ℕ} (σ : Fin a ↪ Fin b) : Space a →L[ℝ] Space b :=
  ContinuousLinearMap.pi fun j =>
    if h : j ∈ range σ then ContinuousLinearMap.proj h.choose else 0

private theorem extendCoordinates_retained {a b : ℕ} (σ : Fin a ↪ Fin b) (x : Space a) (i : Fin a) :
    extendCoordinates σ x (σ i) = x i := by
  classical
  have hit : σ i ∈ range σ := ⟨i, rfl⟩
  rw [extendCoordinates, ContinuousLinearMap.pi_apply]
  rw [dite_eq_left hit, σ.injective hit.choose_spec] <;> rfl

private theorem extendCoordinates_new {a b : ℕ} (σ : Fin a ↪ Fin b) (x : Space a)
    {j : Fin b} (fresh : j ∉ range σ) : extendCoordinates σ x j = 0 := by
  classical
  rw [extendCoordinates, ContinuousLinearMap.pi_apply]
  rw [dite_eq_right fresh] <;> rfl

namespace Retention

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D)

/-- Put the exact correction on the retained old inputs and zero on the additional inputs.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:138–155,254–269,387–400`. -/
def liftCorrection (x : Space (E.n + E.k)) : Space (D.n + D.k) :=
  Fin.append (extendCoordinates p.ordinary (packetOrdinaryInput x))
    (extendCoordinates p.free.toEmbedding (packetFreeInput x))

theorem project_liftCorrection (x : Space (E.n + E.k)) : p.project (p.liftCorrection x) = x := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [project, liftCorrection, Fin.append_left, extendCoordinates_retained, packetOrdinaryInput]
  · simp only [project, liftCorrection, Fin.append_right, packetFreeInput]
    exact extendCoordinates_retained p.free.toEmbedding _ _

theorem liftCorrection_fixedOriginal (x : Space (E.n + E.k))
    (fixed : ∀ i, x (Fin.natAdd E.n (E.oldFree i)) = 0) (i : Fin k) :
    p.liftCorrection x (Fin.natAdd D.n (D.oldFree i)) = 0 := by
  rw [liftCorrection, Fin.append_right, ← p.oldFree i]
  exact (extendCoordinates_retained p.free.toEmbedding _ _).trans (fixed i)

theorem liftCorrection_addedOrdinary (x : Space (E.n + E.k))
    {i : Fin D.n} (added : i ∉ range p.ordinary) :
    p.liftCorrection x (Fin.castAdd D.k i) = 0 := by
  rw [liftCorrection, Fin.append_left]
  exact extendCoordinates_new p.ordinary _ added

theorem liftCorrection_addedFree (x : Space (E.n + E.k))
    {i : Fin D.k} (added : i ∉ range p.free) :
    p.liftCorrection x (Fin.natAdd D.n i) = 0 := by
  rw [liftCorrection, Fin.append_right]
  exact extendCoordinates_new p.free.toEmbedding _ added

/-- A correction of the ordinary inputs contributes zero to every refined free input. -/
theorem liftCorrection_preservesFree (x : Space (E.n + E.k))
    (fixed : ∀ i, x (Fin.natAdd E.n i) = 0) : packetFreeInput (p.liftCorrection x) = 0 := by
  have free : packetFreeInput (n := E.n) (k := E.k) x = 0 := funext fixed
  funext i
  change (p.liftCorrection x) (Fin.natAdd D.n i) = 0
  simp only [liftCorrection, Fin.append_right, free, map_zero, Pi.zero_apply]

theorem liftCorrection_tendsto {s : ℕ → Space (E.n + E.k)} (small : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun a => p.liftCorrection (s a)) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [liftCorrection, Fin.append_left, Pi.zero_apply]
    let L := (extendCoordinates p.ordinary).comp (coordinateSelector (Fin.castAdd E.k))
    have h := (L.continuous.tendsto 0).comp small
    rw [map_zero] at h
    exact tendsto_pi_nhds.mp h i
  · simp only [liftCorrection, Fin.append_right, Pi.zero_apply]
    let L := (extendCoordinates p.free.toEmbedding).comp (coordinateSelector (Fin.natAdd E.n))
    have h := (L.continuous.tendsto 0).comp small
    rw [map_zero] at h
    exact tendsto_pi_nhds.mp h i

/-- An ordinary correction of the retained inputs stays in the common chart on a cofinal
selection. Its actual refined points have a saturated regime and project to the corrected
old points. Source: `02-flags.tex:192–259`; `04-calculus.tex:1121–1133`;
`05-elimination.tex:254–269,387–400`. -/
theorem liftOrdinaryCorrection {sub : ℕ → ℕ} (same : p.SameStage sub)
    (offset : ℕ → Space (E.n + E.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n i) = 0) :
    let point (a : ℕ) := D.anchors.point a + p.liftCorrection (offset (sub a))
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt D.field.core (point ∘ s) ∧
      ∀ a, p.project (point (s a)) = E.anchors.point (sub (s a)) + offset (sub (s a)) := by
  let point (a : ℕ) := D.anchors.point a + p.liftCorrection (offset (sub a))
  have free (a : ℕ) : packetFreeInput (point a) = packetFreeInput (D.anchors.point a) := by
    have hz := p.liftCorrection_preservesFree (offset (sub a)) (fixed (sub a))
    funext j
    change D.anchors.point a (Fin.natAdd D.n j) + p.liftCorrection (offset (sub a)) (Fin.natAdd D.n j) = _
    rw [show p.liftCorrection (offset (sub a)) (Fin.natAdd D.n j) = 0 from congrFun hz j, add_zero] <;> rfl
  have projection : ∀ᶠ a in atTop,
      p.project (point a) = E.anchors.point (sub a) + offset (sub a) := by
    filter_upwards [same.2.1] with a ha
    have add (x y : Space (D.n + D.k)) : p.project (x + y) = p.project x + p.project y := by
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp only [project, Fin.append_left,
        Fin.append_right, Pi.add_apply]
    change p.project (D.anchors.point a + p.liftCorrection (offset (sub a))) = _
    rw [add, ha, p.project_liftCorrection]
  have perturbation := p.liftCorrection_tendsto (small.comp same.1.tendsto_atTop)
  have convergence : Tendsto (fun a => packetOrdinaryInput (point a)) atTop (𝓝 D.b) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have old := tendsto_pi_nhds.mp D.anchors.ordinary_converges i
    have shift := tendsto_pi_nhds.mp perturbation (Fin.castAdd D.k i)
    simpa only [point, packetOrdinaryInput, Pi.add_apply, Pi.zero_apply, add_zero, Function.comp_apply]
      using old.add shift
  obtain ⟨r, hr, room⟩ := same.2.2.2.1
  have inside : ∀ᶠ a in atTop, point a ∈ D.field.core.realDomain := by
    filter_upwards [room, convergence.eventually (Metric.ball_mem_nhds D.b hr)] with a ha close
    obtain ⟨ε, hε, checked⟩ := ha
    exact (checked (point a) (Metric.mem_ball.mp close) (by
      change dist (packetFreeInput (point a)) (packetFreeInput (D.anchors.point a)) < ε
      rw [free, dist_self]
      exact hε)).1
  obtain ⟨N, ready⟩ := eventually_atTop.mp (inside.and projection)
  let t (a : ℕ) := a + N
  have growing : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  have late (a : ℕ) : N ≤ t a := Nat.le_add_left _ _
  obtain ⟨s, strict, regime⟩ := regimeAt_of_free (reindex D.anchors t growing) D.field.core
    (point ∘ t) (fun a => (ready _ (late a)).1) (convergence.comp growing.tendsto_atTop)
    (fun a i => congrFun (free (t a)) i)
  exact ⟨t ∘ s, growing.comp strict, regime, fun a => (ready _ (late (s a))).2⟩

#print axioms Retention.liftOrdinaryCorrection

end Retention

end Hilbert16.CleanRoom
