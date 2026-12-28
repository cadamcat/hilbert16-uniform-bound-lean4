import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AllChanges
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonEstimates
import Hilbert16.CleanRoom.CommonModerate
import Hilbert16.CleanRoom.CommonRadii
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FamilyGeneratorBounds
import Hilbert16.CleanRoom.FamilySites
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.GeneratedCharges
import Hilbert16.CleanRoom.GeneratedFactor
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InitialEquations
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.MatchesThrough
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixTests
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SelectedSites
import Hilbert16.CleanRoom.SharedPowers
import Hilbert16.CleanRoom.SharedProfile
import Hilbert16.CleanRoom.SharedSelection
import Hilbert16.CleanRoom.SmallerScale
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessResult
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.OrdinaryCommonEstimates
import Hilbert16.CleanRoom.Tools.OrdinaryReplayReceipt
/-! # The common power boxes and the selected comparison

Choose the profile from the first structural list and the common
argument tuples. Each member can then pay its own denominator
losses before the Taylor depth is chosen. The analytic
tuples are computed from the actual stores. The same powers
give the prefix estimates and the final correction.
Source: `05-elimination.tex:403–435,439–493,580–588,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J : Endpoint source}
  {D : ℕ → Endpoint source} {C : ∀ a, Segment Y J (D a)} {L : ∀ a, Layout (C a) e r}
  {R : ∀ a, LiftRequest X I (L a)} {fixed : PrefixData J}

set_option maxHeartbeats 4200000 in
theorem shared_selection_with_ordinary_and_stores (calculus : Packages.FormulaPacketClosure source)
    (thick : (R 0).mode.fresh = 1) (mode : ∀ a, (R a).mode = (R 0).mode)
    (width : ∀ a, (R a).width = (R 0).width)
    (place : ∀ a, (R a).retention = (R 0).retention)
    (old : ∀ a, (L a).Regular ∧
      (L a).Controlled fixed (R a).centerClockWidth (max order 2 + 1) none) :
    let N := fun _ : ℕ => (R 0).commonRadius fixed
    ∃ profile : PrefixData I, ∀ a accuracy ordinaryAccuracy : ℕ, Reached source fun E =>
      ∃ (V : Segment X I E) (M : Layout V e r),
        (R a).keeps M ∧
        (R a).Comparisons V (R a).ambientReferenceWidth N N order accuracy ∧
        (R a).Tubes V (R a).ambientReferenceWidth N N order accuracy ∧
        (R a).argumentComparisons V (R a).ambientReferenceWidth N order accuracy ∧
        (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
        ((R a).Calibrated → moderateOutput V (R a).ambientReferenceWidth) ∧
        (R a).lowerRecords M (R a).ambientReferenceWidth
          (N (C a).shape.length) (N (C a).shape.length) accuracy ∧
        PrefixInvariant V profile (R a).ambientReferenceWidth order ∧
        M.Bounds ((R a).ambientReferenceWidth ∘ I.indexAt E V.earlier) order
          (profile.powers profile.shape.length) none ∧
        (R a).correction M (R a).ambientReferenceWidth (fixed.powers fixed.shape.length)
          (profile.powers profile.shape.length) 0 accuracy ∧
        (R a).OrdinaryReplayReceipt V ordinaryAccuracy ∧ V.StoredStart ∧ V.ReadsRoom ∧
        (X.history.chain.cutsKeepSlices → I.history.chain.cutsKeepSlices → E.history.chain.cutsKeepSlices) := by
  intro N
  let args := thicknessArguments (R 0).width (R 0).mode.baseValue fixed
  have initial := (R 0).moderate_of_controlled calculus (old 0).1 (old 0).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, H₀, W, _, _, _, _, _, _, lift, _⟩ :=
    assignedPrefix.complete calculus initial 1 1
  have ref : (R 0).orderedThrough W (C 0).changes.length := lift.2.2.2.1
  obtain ⟨profile, finish⟩ := ref.shared_powers calculus (old 0).2.2.1.1 order args
  refine ⟨profile, fun a acc ordinaryAccuracy => ?_⟩
  have fresh : (R a).mode.fresh = 1 := by rw [mode, thick]
  obtain ⟨regular, controlled⟩ := old a
  let center := (fixed.powers fixed.shape.length).smallerScale
  let target := profile.powers profile.shape.length
  let prec := commonPrecision target acc
  let budget := max (ordinaryAccuracy+1) (requiredBudget center order (liftRadius center) 1 prec)
  have moderate := (R a).moderate_of_controlled calculus regular controlled
  obtain ⟨_, done⟩ := assignedPrefix.complete calculus moderate prec budget
  obtain ⟨T', m', k', n', d', F', b', Y', B', H, V, M, keep, recs, extra, free,
    compare, tubes, operands, valid, saved, made, history, charges, eqs, tuples, lower, room, jac, correct, ordinary,
    liftRoom, liftSlices⟩ :=
    done.common_estimates_with_receipt (acc := acc) calculus fresh regular controlled target le_rfl
      (le_max_right _ _) ordinaryAccuracy (le_max_left _ _)
  have power : (R a).mode.power * liftRadius center = (R 0).commonRadius fixed := by
    rw [mode]
    rfl
  rw [power] at compare tubes operands lower
  have paid : moderateOutput V (R a).ambientReferenceWidth := by
    apply (V.chargesAtHits_iff _).mp
    intro γ seen
    have entry := made.inventory calculus moderate ((R a).unit_order calculus) history seen
    obtain ⟨b, bound⟩ := charges γ entry.1
    refine ⟨(R a).mode.power * b, ?_⟩
    filter_upwards [bound] with i hi
    rw [(R a).hit_radius]
    exact hi
  refine ⟨T', m', k', n', d', F', b', Y', B', H, V, M, keep, compare, tubes, operands,
    valid, fun _ => paid, lower, ?_⟩
  have sites := history.all_sites calculus fresh valid tuples
  rw [width a, mode a] at sites
  obtain ⟨inv, bounds⟩ := finish (R a) M fresh (mode a) (width a) (place a) regular controlled
    keep recs extra free valid saved made history charges eqs sites room jac
  exact ⟨inv, bounds, correct bounds,ordinary,saved,liftRoom, liftSlices⟩

#print axioms shared_selection_with_ordinary_and_stores

end Hilbert16.CleanRoom.LiftRequest
