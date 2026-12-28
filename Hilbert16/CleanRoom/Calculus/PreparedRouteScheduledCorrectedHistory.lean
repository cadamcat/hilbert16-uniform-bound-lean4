import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdmittedCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestCorrectionLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestReselection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZeroLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSelectedCopy
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Exact corrected samples on the prescribed old chronology -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {sub : ℕ → ℕ}

/-- A correction within the common real product is replayed without
altering the earlier recipe on the old side. The refined calculation
takes the one selection at its very start. All inserted independent
inputs are kept at the selected values.
Source: `04-calculus.tex:1121–1137`; `05-elimination.tex:138–155,254–269,387–400`. -/
theorem correct_prescribed_history {compare : SlotComparison source}
    (formation : Route.ScheduledPreparedFormationOn source)
    (same : p.Chronological sub compare) (offset : ℕ → Space (E.n + E.k))
    (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (inside : p.CorrectionRoom (fun a => D.anchors.point a + p.liftCorrection (offset (sub a))))
    (old : RegimeAt E.field.core (fun a => E.anchors.point a + offset a)) :
    let U := E.adjustCoordinates offset small fixed old
    ∃ (s : ℕ → ℕ) (C : PacketRegimeWitness (D.slots 0).core)
      (H : ScheduledPreparedChain source D.oldFree D.slots C)
      (out : ScheduledPreparedRetention U H.endpoint),
      StrictMono s ∧ H.rootMap = D.chain.rootMap ∧ H.index = D.chain.index ∘ s ∧ H.initial = D.chain.initial ∧
        (∀ t, D.chain.FixedFreeAlong (s ∘ t) →
          (∀ᶠ a in atTop, packetFreeInput (offset (sub (s (t a)))) = 0) → H.FixedFreeAlong t) ∧
        p.sameInsertion out ∧ out.Chronological (sub ∘ s) (fun _ _ g => g.LeadingComparison) ∧
        ∀ a, out.project (C.point a) = U.anchors.point (sub (s a)) ∧
          C.point a = D.anchors.point (s a) + p.liftCorrection (offset (sub (s a))) ∧
          (∀ i : Fin D.n, i ∉ range p.ordinary →
            C.point a (Fin.castAdd D.k i) = D.anchors.point (s a) (Fin.castAdd D.k i)) ∧
          (∀ i : Fin D.k, i ∉ range p.free →
            C.point a (Fin.natAdd D.n i) = D.anchors.point (s a) (Fin.natAdd D.n i)) ∧
          dist (C.point a) (D.anchors.point (s a)) ≤ ‖offset (sub (s a))‖ := by
  intro U
  have zero : p.Chronological sub (fun _ _ g => g.zeroCoefficients) :=
    same.of_stage_comparison fun _ _ _ _ stage => stage.zero_coefficients
  obtain ⟨s, hs, lifted, hit⟩ := p.lift_admitted_correction same.1 offset small inside
  obtain ⟨C, J, chart, points, clock, init, fixFree, selected⟩ :=
    p.chronological_reselect zero stable_zero hs
  let q := p.selectedCopy J chart
  let shift (a : ℕ) := p.liftCorrection (offset (sub (s a)))
  have tiny : Tendsto shift atTop (𝓝 0) :=
    p.liftCorrection_tendsto (s := offset ∘ sub ∘ s)
      (small.comp (same.1.strict.comp hs).tendsto_atTop)
  have frozen (a : ℕ) := p.liftCorrection_fixedOriginal (offset (sub (s a))) (fixed (sub (s a)))
  have reg : RegimeAt D.field.core (fun a => C.point a + shift a) := by
    rw [points]
    exact lifted
  have covered : q.CorrectionRoom reg.choose.point := by
    obtain ⟨r, hr, room⟩ := inside
    refine ⟨r, hr, ?_⟩
    filter_upwards [hs.tendsto_atTop.eventually room] with a ha
    obtain ⟨V, openV, pre, here, close, common⟩ := ha
    refine ⟨V, openV, pre, ?_, ?_, ?_⟩
    · change D.field.freeInput (C.point a) ∈ V
      rw [points]
      exact here
    · change D.field.freeInput (reg.choose.point a) ∈ V
      rw [reg.choose_spec, points]
      exact close
    · intro x ordinary free
      have read := common x ordinary free
      refine ⟨read.target, read.original, ?_, read.scale, read.value⟩
      change J.rootMap.map x = E.chain.rootMap.map (p.project x)
      rw [chart]
      exact read.map
  have agree : ∀ᶠ a in atTop, q.project (shift a) = offset ((sub ∘ s) a) :=
    Eventually.of_forall fun a => p.project_liftCorrection _
  let H := J.adjust shift tiny frozen reg
  let out := q.adjustCoordinates small tiny fixed frozen old reg
  have done := q.chronological_adjustCoordinates_zero small tiny fixed frozen old reg selected agree covered
  refine ⟨s, reg.choose, H, out, hs, chart, clock, init, ?_, ⟨HEq.rfl, HEq.rfl, same.2.1, rfl⟩,
    done.leading formation, fun a => ?_⟩
  · intro t h free
    refine ⟨fixFree t h, free.mono fun a ha => ?_⟩
    exact p.liftCorrection_preservesFree _ (congrFun ha)
  have exactPoint : reg.choose.point a = D.anchors.point (s a) + shift a := by
    rw [reg.choose_spec, points]
    rfl
  refine ⟨?_, exactPoint, ?_, ?_, ?_⟩
  · change p.project (reg.choose.point a) = old.choose.point (sub (s a))
    rw [exactPoint, old.choose_spec]
    exact hit a
  · intro i added
    rw [exactPoint]
    exact add_eq_left.mpr (p.liftCorrection_addedOrdinary _ added)
  · intro i added
    rw [exactPoint]
    exact add_eq_left.mpr (p.liftCorrection_addedFree _ added)
  · rw [exactPoint, dist_eq_norm, add_sub_cancel_left]
    exact p.norm_liftCorrection_le _

#print axioms correct_prescribed_history

end Hilbert16.CleanRoom.ScheduledPreparedRetention
