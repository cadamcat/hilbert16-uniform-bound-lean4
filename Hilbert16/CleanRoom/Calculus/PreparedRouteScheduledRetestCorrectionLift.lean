import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketPerturbationRegimes
import Hilbert16.EliminationCharts.PacketPerturbations
/-! # Lifting an anchor correction through retained inputs -/

set_option autoImplicit false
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

/-- Replace the retained independent ordinary coordinates of an
ambient reference. The other coordinates and the displacement bound
are read in the very same refined chart.
Source: `05-elimination.tex:256–281,319–332,439–477`. -/
theorem lift_center_reference (center : Space (D.n+D.k)) (lower : Space (E.n+E.k))
    (free : packetFreeInput lower = packetFreeInput (p.project center)) :
    let reference := center + p.liftCorrection (lower - p.project center)
    p.project reference = lower ∧ packetFreeInput reference = packetFreeInput center ∧
      dist reference center ≤ dist lower (p.project center) := by
  dsimp only
  let correction := lower - p.project center
  have fixed (i : Fin E.k) : correction (Fin.natAdd E.n i) = 0 :=
    sub_eq_zero.mpr (congrFun free i)
  refine ⟨?_, ?_, ?_⟩
  · change p.project (center + p.liftCorrection correction) = lower
    rw [p.project_eq, map_add]
    simp only [← p.project_eq, p.project_liftCorrection]
    funext j
    change p.project center j + (lower j - p.project center j) = lower j
    ring
  · funext i
    change center _ + p.liftCorrection correction (Fin.natAdd D.n i) = _
    rw [show p.liftCorrection correction (Fin.natAdd D.n i) = 0 from
      congrFun (p.liftCorrection_preservesFree correction fixed) i, add_zero]
    rfl
  · rw [dist_eq_norm, dist_eq_norm]
    change ‖center + p.liftCorrection correction - center‖ ≤ ‖correction‖
    rw [add_sub_cancel_left]
    exact p.norm_liftCorrection_le correction

/-- At the exact free inputs of the retained clock, transport the
matched comparison point into the common real room. The correction
moves only the required ordinary inputs, and the same literal formula
then reads the lower value at the comparison point.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:256–281,319–332,439–477`. -/
theorem replay_reference_on_common_room {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}
    (same : p.SameStage sub compare)
    (f : PacketFormula (E.d + 1) E.n E.m E.k)
    (center : ℕ → Space (D.n+D.k)) (lower : ℕ → Space (E.n+E.k))
    (clock : ℕ → ℕ) (cofinal : Tendsto clock atTop atTop)
    (ordinary : Tendsto (fun a => packetOrdinaryInput (center a)) atTop (𝓝 D.b))
    (centerFree : ∀ᶠ a in atTop, packetFreeInput (center a) = packetFreeInput (D.anchors.point (clock a)))
    (lowerFree : ∀ᶠ a in atTop, packetFreeInput (lower a) = packetFreeInput (E.anchors.point (sub (clock a))))
    (small : Tendsto (fun a => lower a - p.project (center a)) atTop (𝓝 0)) :
    let reference (a : ℕ) := center a + p.liftCorrection (lower a - p.project (center a))
    ∀ᶠ a in atTop, p.AtPoint (reference a) ∧ p.project (reference a) = lower a ∧
      packetFreeInput (reference a) = packetFreeInput (center a) ∧
      dist (reference a) (center a) ≤ dist (lower a) (p.project (center a)) ∧
      value D.slots (p.raise f) (reference a) = value E.slots f (lower a) := by
  let correction (a : ℕ) := lower a - p.project (center a)
  let reference (a : ℕ) := center a + p.liftCorrection (correction a)
  have projectFree (x : Space (D.n+D.k)) : packetFreeInput (p.project x) = packetFreeInput x ∘ p.free := by
    funext j
    simp only [packetFreeInput, project, Fin.append_right, Function.comp_apply]
  have compatible : ∀ᶠ a in atTop, packetFreeInput (lower a) = packetFreeInput (p.project (center a)) := by
    filter_upwards [cofinal.eventually same.anchors, centerFree, lowerFree] with a hit current old
    rw [old, ← hit]
    simp only [projectFree, current]
  have shift := p.liftCorrection_tendsto small
  have converge : Tendsto (fun a => packetOrdinaryInput (reference a)) atTop (𝓝 D.b) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have old := tendsto_pi_nhds.mp ordinary i
    have delta := tendsto_pi_nhds.mp shift (Fin.castAdd D.k i)
    simpa only [reference, packetOrdinaryInput, Pi.add_apply, Pi.zero_apply, add_zero]
      using old.add delta
  obtain ⟨r, hr, room⟩ := same.room
  filter_upwards [compatible, centerFree, cofinal.eventually room,
    converge.eventually (ball_mem_nhds D.b hr)] with a aligned frozen roomAt near
  obtain ⟨projected, free, distBound⟩ := p.lift_center_reference (center a) (lower a) aligned
  have common : ∀ᶠ x in 𝓝 (reference a), p.AtPoint x :=
    roomAt (reference a) (mem_ball.mp near) (free.trans frozen)
  have sameValue := (p.formula_germ common f).self_of_nhds
  exact ⟨common.self_of_nhds, projected, free, distBound, sameValue.trans (congrArg (value E.slots f) projected)⟩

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

/-- An ordinary correction of the retained inputs stays in the common chart on a cofinal
selection. Its actual refined points have a saturated regime and project to the corrected
old points. Source: `02-flags.tex:192–259`; `04-calculus.tex:1121–1133`;
`05-elimination.tex:254–269,387–400`. -/
theorem liftOrdinaryCorrection {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}
    (same : p.SameStage sub compare)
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
    rw [show p.liftCorrection (offset (sub a)) (Fin.natAdd D.n j) = 0 from congrFun hz j, add_zero]
    rfl
  exact p.lift_admitted_correction same offset small (p.correctionRoom_of_fixedFree same point free)

#print axioms ScheduledPreparedRetention.lift_admitted_correction
#print axioms ScheduledPreparedRetention.norm_liftCorrection_le
#print axioms ScheduledPreparedRetention.lift_center_reference
#print axioms ScheduledPreparedRetention.replay_reference_on_common_room
#print axioms ScheduledPreparedRetention.liftOrdinaryCorrection

/-- Lift the old correction on its matched clock, keeping every
additional ordinary and free input. A regime of these exact points and
the common correction room certify the actual corrected chart.
Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:138–155,254–269,387–400`. -/
theorem chronological_lifted_adjustment_zero {sub : ℕ → ℕ}
    (same : p.Chronological sub (fun _ _ g => g.zeroCoefficients))
    (offset : ℕ → Space (E.n + E.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (old : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a))
    (lifted : RegimeAt (D.slots 0).core (fun a => D.anchors.point a + p.liftCorrection (offset (sub a))))
    (inside : p.CorrectionRoom lifted.choose.point) :
    ∃ (out : ScheduledPreparedRetention (E.adjustCoordinates offset small fixed old)
        (D.adjustCoordinates (fun a => p.liftCorrection (offset (sub a)))
          (p.liftCorrection_tendsto (small.comp same.1.strict.tendsto_atTop))
          (fun a => p.liftCorrection_fixedOriginal (offset (sub a)) (fixed (sub a))) lifted)),
      p.sameInsertion out ∧ out.Chronological sub (fun _ _ g => g.zeroCoefficients) ∧
        ∀ a,
          (∀ i : Fin D.n, i ∉ range p.ordinary →
            lifted.choose.point a (Fin.castAdd D.k i) = D.anchors.point a (Fin.castAdd D.k i)) ∧
          (∀ i : Fin D.k, i ∉ range p.free →
            lifted.choose.point a (Fin.natAdd D.n i) = D.anchors.point a (Fin.natAdd D.n i)) := by
  let nextSmall := p.liftCorrection_tendsto (small.comp same.1.strict.tendsto_atTop)
  let nextFixed (a : ℕ) := p.liftCorrection_fixedOriginal (offset (sub a)) (fixed (sub a))
  have shift : ∀ᶠ a in atTop, p.project (p.liftCorrection (offset (sub a))) = offset (sub a) :=
    Eventually.of_forall fun a => p.project_liftCorrection (offset (sub a))
  refine ⟨p.adjustCoordinates small nextSmall fixed nextFixed old lifted,
    ⟨HEq.rfl, HEq.rfl, same.2.1, rfl⟩,
    p.chronological_adjustCoordinates_zero small nextSmall fixed nextFixed old lifted same shift inside, ?_⟩
  intro a
  rw [lifted.choose_spec]
  exact ⟨fun i added => add_eq_left.mpr (p.liftCorrection_addedOrdinary (offset (sub a)) added),
    fun i added => add_eq_left.mpr (p.liftCorrection_addedFree (offset (sub a)) added)⟩

#print axioms chronological_lifted_adjustment_zero

end ScheduledPreparedRetention

end Hilbert16.CleanRoom
