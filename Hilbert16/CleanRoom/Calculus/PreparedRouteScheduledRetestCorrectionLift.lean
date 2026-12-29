import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
/-! # Lifting an anchor correction through retained inputs -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft Hilbert16.CleanRoom.PacketFormula

open Classical in
private def extendCoordinates {a b : ℕ} (σ : Fin a ↪ Fin b) : Space a →L[ℝ] Space b :=
  ContinuousLinearMap.pi fun j =>
    if h : j ∈ range σ then ContinuousLinearMap.proj h.choose else 0

private theorem extendCoordinates_retained {a b : ℕ} (σ : Fin a ↪ Fin b) (x : Space a) (i : Fin a) :
    extendCoordinates σ x (σ i) = x i := by
  classical
  have hit : σ i ∈ range σ := ⟨i, rfl⟩
  rw [extendCoordinates, ContinuousLinearMap.pi_apply]
  rw [dite_eq_left hit, σ.injective hit.choose_spec]
  rfl

private theorem extendCoordinates_new {a b : ℕ} (σ : Fin a ↪ Fin b) (x : Space a)
    {j : Fin b} (fresh : j ∉ range σ) : extendCoordinates σ x j = 0 := by
  classical
  rw [extendCoordinates, ContinuousLinearMap.pi_apply]
  rw [dite_eq_right fresh]
  rfl

namespace ScheduledPreparedRetention

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)

/-- Put the exact correction on the retained old inputs and zero on the additional inputs.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:138–155,254–269,387–400`. -/
def liftCorrection (x : Space (E.n + E.k)) : Space (D.n + D.k) :=
  Fin.append (extendCoordinates p.ordinary (packetOrdinaryInput x))
    (extendCoordinates p.free.toEmbedding (packetFreeInput x))

theorem project_liftCorrection (x : Space (E.n + E.k)) : p.project (p.liftCorrection x) = x := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [project, liftCorrection, Fin.append_left, extendCoordinates_retained, packetOrdinaryInput]
  · simp only [project, liftCorrection, Fin.append_right]
    exact extendCoordinates_retained p.free.toEmbedding _ _

theorem liftCorrection_fixedOriginal (x : Space (E.n + E.k))
    (fixed : ∀ i, x (Fin.natAdd E.n (E.oldFree i)) = 0) (i : Fin k) :
    p.liftCorrection x (Fin.natAdd D.n (D.oldFree i)) = 0 := by
  rw [liftCorrection, Fin.append_right, ← p.originalFree i]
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

theorem norm_liftCorrection_le (u : Space (E.n + E.k)) :
    ‖p.liftCorrection u‖ ≤ ‖u‖ := by
  classical
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · by_cases kept : i ∈ range p.ordinary
    · obtain ⟨l, rfl⟩ := kept
      have read := congrFun (p.project_liftCorrection u) (Fin.castAdd E.k l)
      simp only [project, Fin.append_left] at read
      rw [read]
      exact norm_le_pi_norm u _
    · rw [p.liftCorrection_addedOrdinary u kept, norm_zero]
      exact norm_nonneg _
  · by_cases kept : i ∈ range p.free
    · obtain ⟨l, rfl⟩ := kept
      have read := congrFun (p.project_liftCorrection u) (Fin.natAdd E.n l)
      simp only [project, Fin.append_right] at read
      rw [read]
      exact norm_le_pi_norm u _
    · rw [p.liftCorrection_addedFree u kept, norm_zero]
      exact norm_nonneg _

/-- A sufficiently small correction inside the admitted free room
gives a saturated regime after one cofinal selection. Its ordinary and
free inputs project to the prescribed corrected samples.
Source: `02-flags.tex:192–259`; `04-calculus.tex:1121–1137`;
`05-elimination.tex:138–155,254–269,387–400`. -/
theorem lift_admitted_correction {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}
    (same : p.SameStage sub compare) (offset : ℕ → Space (E.n + E.k))
    (small : Tendsto offset atTop (𝓝 0))
    (inside : p.CorrectionRoom (fun a => D.anchors.point a + p.liftCorrection (offset (sub a)))) :
    let point (a : ℕ) := D.anchors.point a + p.liftCorrection (offset (sub a))
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt D.field.core (point ∘ s) ∧
      ∀ a, p.project (point (s a)) = E.anchors.point (sub (s a)) + offset (sub (s a)) := by
  intro point
  have projection : ∀ᶠ a in atTop, p.project (point a) = E.anchors.point (sub a) + offset (sub a) := by
    filter_upwards [same.anchors] with a ha
    change p.project (D.anchors.point a + p.liftCorrection (offset (sub a))) = _
    rw [p.project_eq, map_add]
    simp only [← p.project_eq, ha, p.project_liftCorrection]
  have perturbation := p.liftCorrection_tendsto (small.comp same.strict.tendsto_atTop)
  have close : Tendsto (fun a => point a - D.anchors.point a) atTop (𝓝 0) := by
    simpa only [point, add_sub_cancel_left, Function.comp_apply] using perturbation
  have convergence := Hilbert16.EliminationCharts.packet_perturbation_ordinary D.anchors point close
  obtain ⟨r, hr, room⟩ := inside
  have admitted : ∀ᶠ a in atTop, point a ∈ D.field.core.realDomain := by
    filter_upwards [room, convergence.eventually (ball_mem_nhds D.b hr)] with a covered near
    obtain ⟨_, _, _, _, bound, checked⟩ := covered
    exact (checked (point a) (mem_ball.mp near) bound).target
  obtain ⟨N, ready⟩ := eventually_atTop.mp (admitted.and projection)
  let t (a : ℕ) := a + N
  have growing : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  have late (a : ℕ) := ready (t a) (Nat.le_add_left _ _)
  obtain ⟨s, strict, W, points⟩ := Hilbert16.EliminationCharts.packet_perturbation_regime
    (reindex D.anchors t growing) (point ∘ t) (fun a => (late a).1)
    (close.comp growing.tendsto_atTop)
  exact ⟨t ∘ s, growing.comp strict, ⟨W, funext points⟩, fun a => (late (s a)).2⟩

end ScheduledPreparedRetention

end Hilbert16.CleanRoom
