import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ComparableChartGapJets
import Hilbert16.ChartRoomContinuation.FreeDependentBoundaryLimits
import Hilbert16.ChartRoomContinuation.InterpolatedLogJets
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealCapJets
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Rules
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalCapReferences
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalUncappedReferences
/-! # Real jets of an adjacent gap entering a later node from a free one -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- The gap itself controls the jets at consecutive free nodes, including
the original fixed cap. Source: `02-flags.tex:426–447`. -/
theorem interpolatedPath_free_free_gap_jets
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (I : InterpolatedMember E t) (rules : FollowsFreeRules t.path) (N : ℕ)
    {l next : Fin k} (adjacent : (F.freeNode next).val = (F.freeNode l).val + 1) :
    ∃ B q, 0 ≤ B ∧ ∀ᶠ u in atTop,
      JetsAt N B q (fun v => t.path.referenceLog (F.freeNode l) v -
        t.path.referenceLog (F.freeNode next) v) u := by
  let P := t.path
  obtain ⟨K, p, Knonneg, later⟩ := interpolatedPath_log_jets E I rules N
  obtain ⟨A, q, back, tuning, rule⟩ := rules
  by_cases capped : ∃ d child, CapOwner A (F.freeNode l) d child
  · obtain ⟨d, child, owner⟩ := capped
    let x := capInput (gapAt A q (F.freeNode l) (F.freeNode next))
      (tuning l * A.scale q (F.freeNode child))
    let f := P.referenceLog (F.freeNode child)
    have cap := rule_capped (globalFreeNodeRule_on_domain (rule l)) adjacent owner
    have xpos : 0 < x := cap.input_pos
    have τpos := cap.tuning_pos
    have smooth : Smooth f := fun r => (P.referenceLog_smooth _).of_le (by exact_mod_cast le_top)
    have bigInput : Tendsto (expGap x P.anchor) atTop atTop := by
      have clock : Tendsto (fun u : ℝ => u + -P.anchor) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_id
      change Tendsto (fun u : ℝ => x * Real.exp (u - P.anchor)) atTop atTop
      simpa only [sub_eq_add_neg, Function.comp_def] using
        (Real.tendsto_exp_atTop.comp clock).const_mul_atTop xpos
    have floor : ∀ᶠ u in atTop, Real.exp (-(f u) / 4) ≤ tuning l := by
      filter_upwards [(t.geometry.reference_diverges (F.freeNode child)).eventually_ge_atTop
        (-4 * Real.log (tuning l))] with u hu
      rw [← Real.exp_log τpos]
      apply Real.exp_le_exp.mpr
      change -4 * Real.log (tuning l) ≤ f u at hu
      linarith
    have formula (u : ℝ) (hu : P.start < u) :
        P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u =
          capFun x P.anchor (tuning l) f u :=
      (globalFreeNodeRule_capped_reference_estimates A q P back tuning l next child adjacent d
        owner (rule l) u hu).1
    refine ⟨capJetConst N K p, (p + 1) * N * N, capJetConst_nonneg N Knonneg p, ?_⟩
    filter_upwards [eventually_gt_atTop P.start, later,
      (t.geometry.reference_diverges (F.freeNode child)).eventually_ge_atTop 1,
      bigInput.eventually_ge_atTop 2, floor] with u hu hj hf hx hfloor
    exact JetsAt.congr formula hu
      (JetsAt.cap xpos τpos smooth (hj (F.freeNode child)) Knonneg hf hx hfloor)
  · exact ⟨1, 0, zero_le_one, (eventually_gt_atTop P.start).mono fun u hu =>
      (globalFreeNodeRule_uncapped_reference_controls A q P back tuning l next adjacent capped
        (rule l) u hu).2.2.2 N⟩

/-- The free tower dominates the next dependent logarithm, so the real
gap jets can use the earlier logarithm. Source: `02-flags.tex:449–468`. -/
theorem interpolatedPath_free_dependent_gap_jets
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (I : InterpolatedMember E t) (rules : FollowsFreeRules t.path) (N : ℕ)
    {l : Fin k} {e : Fin m} (adjacent : e.val = (F.freeNode l).val + 1)
    (dependent : e ∉ range F.freeNode) :
    ∃ B q, 0 ≤ B ∧ ∀ᶠ u in atTop,
      JetsAt N B q (fun v => t.path.referenceLog (F.freeNode l) v - t.path.referenceLog e v) u := by
  apply interpolatedPath_gap_jets_of_comparable E I rules N (Fin.lt_def.mpr (by omega))
  have limit := (interpolatedPath_free_dependent_boundary_limits E t I rules adjacent dependent).1
  filter_upwards [(tendsto_order.mp limit).2 (1 / 2) (by norm_num),
    (t.geometry.reference_diverges (F.freeNode l)).eventually_ge_atTop 1] with u h ratio
  have bound := (div_lt_iff₀ (zero_lt_one.trans_le ratio)).mp h
  linarith

#print axioms interpolatedPath_free_free_gap_jets
#print axioms interpolatedPath_free_dependent_gap_jets

end Hilbert16.FramePolynomial.ChartRoomAssembly
