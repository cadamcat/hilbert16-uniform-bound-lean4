import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestCorrectionLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZeroLimits
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Moving retained free inputs on a common real product -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {sub : ℕ → ℕ}

/-- Only the displacement of the retained free inputs counts towards
the width of the free part of the common product.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:254–269,439–477`. -/
theorem free_displacement_le (x : Space (D.n + D.k)) (u : Space (E.n + E.k)) :
    dist (packetFreeInput (x + p.liftCorrection u)) (packetFreeInput x) ≤ ‖packetFreeInput u‖ := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  change ‖x (Fin.natAdd D.n i) + p.liftCorrection u (Fin.natAdd D.n i) - x (Fin.natAdd D.n i)‖ ≤ _
  rw [add_sub_cancel_left]
  by_cases kept : i ∈ range p.free
  · obtain ⟨j, rfl⟩ := kept
    have read := congrFun (p.project_liftCorrection u) (Fin.natAdd E.n j)
    simp only [project, Fin.append_right] at read
    rw [read]
    exact norm_le_pi_norm (packetFreeInput u) j
  · rw [p.liftCorrection_addedFree u kept, norm_zero]
    exact norm_nonneg _

/-- Choose the widths on the actual clock before specifying a
correction. The ordinary radius is common to the whole tail. The
positive free widths may shrink along this clock.
Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:254–269,387–400`. -/
theorem correction_width {compare : Fin (E.d + 1) → Prop} (same : p.SameStage sub compare) :
    ∃ width : ℕ → ℝ, (∀ a, 0 < width a) ∧ ∀ offset : ℕ → Space (E.n + E.k),
      (∀ᶠ a in atTop, ‖packetFreeInput (offset (sub a))‖ < width a) →
      p.CorrectionRoom (fun a => D.anchors.point a + p.liftCorrection (offset (sub a))) := by
  obtain ⟨r, hr, common⟩ := same.common
  obtain ⟨N, late⟩ := eventually_atTop.mp common
  let width (a : ℕ) := if h : N ≤ a then (late a h).choose else 1
  have positive (a : ℕ) : 0 < width a := by
    unfold width
    split
    · exact (late a ‹N ≤ a›).choose_spec.1
    · exact one_pos
  refine ⟨width, positive, fun offset small => ⟨r, hr, ?_⟩⟩
  filter_upwards [eventually_ge_atTop N, small] with a ha bound
  refine ⟨ball (D.field.freeInput (D.anchors.point a)) (width a), isOpen_ball,
    (convex_ball _ _).isPreconnected, mem_ball_self (positive a),
    (p.free_displacement_le _ _).trans_lt bound, ?_⟩
  rw [show width a = (late a ha).choose from dite_eq_left ha]
  exact (late a ha).choose_spec.2

/-- A displacement of retained coordinates fixing the original free
inputs lifts to both charts on a common selection. It fixes every
inserted input and preserves the leading comparison at each position.
Source: `04-calculus.tex:1121–1137`; `05-elimination.tex:138–155,254–269,387–400`. -/
theorem replay_admitted_correction {compare : SlotComparison source}
    (formation : Route.ScheduledPreparedFormationOn source)
    (same : p.Chronological sub compare) (offset : ℕ → Space (E.n + E.k))
    (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (inside : p.CorrectionRoom (fun a => D.anchors.point a + p.liftCorrection (offset (sub a))))
    (old : RegimeAt E.field.core (fun a => E.anchors.point a + offset a)) :
    ∃ (s : ℕ → ℕ) (hs : StrictMono s),
      let t := sub ∘ s
      let ht := same.1.strict.comp hs
      let U := E.selectAnchors t ht
      let W := D.selectAnchors s hs
      let u := offset ∘ t
      let w := fun a => p.liftCorrection (u a)
      let hu : Tendsto u atTop (𝓝 0) := small.comp ht.tendsto_atTop
      let hw := p.liftCorrection_tendsto hu
      let fu := fun a => fixed (t a)
      let fw := fun a => p.liftCorrection_fixedOriginal (u a) (fu a)
      ∃ (prior : RegimeAt E.field.core (fun a => E.anchors.point (t a) + u a))
        (lifted : RegimeAt D.field.core (fun a => D.anchors.point (s a) + w a)),
        let oldChart := U.adjustCoordinates u hu fu prior
        let newChart := W.adjustCoordinates w hw fw lifted
        ∃ out : ScheduledPreparedRetention oldChart newChart,
          p.sameInsertion out ∧ out.Chronological id (fun _ _ g => g.LeadingComparison) ∧
          ∀ a, out.project (newChart.anchors.point a) = oldChart.anchors.point a ∧
            (∀ i : Fin D.n, i ∉ range p.ordinary →
              newChart.anchors.point a (Fin.castAdd D.k i) = D.anchors.point (s a) (Fin.castAdd D.k i)) ∧
            (∀ i : Fin D.k, i ∉ range p.free →
              newChart.anchors.point a (Fin.natAdd D.n i) = D.anchors.point (s a) (Fin.natAdd D.n i)) ∧
            dist (lifted.choose.point a) (D.anchors.point (s a)) ≤ ‖u a‖ := by
  obtain ⟨s, hs, lifted, hit⟩ := p.lift_admitted_correction same.1 offset small inside
  refine ⟨s, hs, ?_⟩
  intro t ht U W u w hu hw fu fw
  have prior : RegimeAt E.field.core (fun a => E.anchors.point (t a) + u a) := by
    refine ⟨reindex old.choose t ht, ?_⟩
    funext a
    exact congrFun old.choose_spec (t a)
  have refined : RegimeAt D.field.core (fun a => D.anchors.point (s a) + w a) := lifted
  refine ⟨prior, refined, ?_⟩
  intro oldChart newChart
  let g := p.selectAnchors ht hs
  have zero : p.Chronological sub (fun _ _ h => h.zeroCoefficients) :=
    same.of_stage_comparison fun _ _ _ _ stage => stage.zero_coefficients
  have clock : ∀ᶠ a in atTop, sub (s a) = t (id a) := Eventually.of_forall fun _ => rfl
  have selected : g.Chronological id (fun _ _ h => h.zeroCoefficients) :=
    p.chronological_selectAnchors_of_stage ht hs zero clock
      (p.sameStage_selectAnchors ht hs zero.1 strictMono_id clock)
  have covered : g.CorrectionRoom refined.choose.point := by
    rw [refined.choose_spec]
    obtain ⟨r, hr, room⟩ := inside
    refine ⟨r, hr, ?_⟩
    filter_upwards [hs.tendsto_atTop.eventually room] with a ha
    obtain ⟨V, openV, pre, here, close, common⟩ := ha
    refine ⟨V, openV, pre, here, close, fun x ordinary free => ?_⟩
    have read := common x ordinary free
    exact ⟨read.target, read.original, read.map, read.scale, read.value⟩
  have shift : ∀ᶠ a in atTop, g.project (w a) = u (id a) :=
    Eventually.of_forall fun a => p.project_liftCorrection (u a)
  let out := g.adjustCoordinates hu hw fu fw prior refined
  have corrected := g.chronological_adjustCoordinates_zero hu hw fu fw prior refined selected shift covered
  refine ⟨out, ⟨HEq.rfl, HEq.rfl, same.2.1, rfl⟩, corrected.leading formation, fun a => ⟨?_, ?_, ?_, ?_⟩⟩
  · change p.project (refined.choose.point a) = prior.choose.point a
    rw [refined.choose_spec, prior.choose_spec]
    exact hit a
  · intro i added
    change refined.choose.point a (Fin.castAdd D.k i) = _
    rw [refined.choose_spec]
    exact add_eq_left.mpr (p.liftCorrection_addedOrdinary (u a) added)
  · intro i added
    change refined.choose.point a (Fin.natAdd D.n i) = _
    rw [refined.choose_spec]
    exact add_eq_left.mpr (p.liftCorrection_addedFree (u a) added)
  · rw [refined.choose_spec, dist_eq_norm, add_sub_cancel_left]
    exact p.norm_liftCorrection_le (u a)

#print axioms free_displacement_le
#print axioms correction_width
#print axioms replay_admitted_correction

end Hilbert16.CleanRoom.ScheduledPreparedRetention
