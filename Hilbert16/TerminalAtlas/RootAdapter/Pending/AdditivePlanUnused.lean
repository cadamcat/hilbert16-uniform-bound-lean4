import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalPlanRoom
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.RawPackets.CanonicalAdditiveDispersal
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.AdditivePrefixUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CohortPlannedUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedAdditiveRows
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedAdditiveSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestedSupportContinuation
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedFrameBackgrounds
/-! # Unused zero children on the additive plan

At an inserted node the parent and its zero child are absent together. Up to
the outer leading node both raw functions are the central one. After it both
read the same prefix value. A terminal zero child of a present parent is named
by the plan, and its coefficient is the prefix value on the fitted room.
Source: `04-calculus.tex:95–109,1107–1137`, `06-additive.tex:1209–1748`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.AdditiveA

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.Refinement Hilbert16.RawPackets Hilbert16.FlagSequences
open scoped Topology

section OneChart

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The raw function of the additive packet at a label. -/
def additiveRawAt (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (α : PacketLabel m) :
    LiftedFunction (FlagLift F) (n + k) :=
  additiveRaw X (additiveChartData G) word (additiveTree X G word (additivePrefixData_mk hmodel X G word))
    (additivePrefixRaw hmodel X G word) sign α

variable (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
  (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)

variable {hmodel X G word sign}

theorem additiveRawAt_absent {α : PacketLabel m} (depth : α.1 ≠ 0)
    (absent : labelAbsent (additiveTree X G word (additivePrefixData_mk hmodel X G word)) sign α) :
    additiveRawAt hmodel X G word sign α = zeroLifted_local (FlagLift F) (n + k) := by
  unfold additiveRawAt additiveRaw
  rw [ite_eq_right depth]
  exact ite_eq_left absent

end OneChart

variable {a m n k M N L : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {F' : FlagSignature M L} {b : Space n} {b' : Space N}
  {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
  {hmodel : IsAdditiveModel model} {A : PrimitiveFlagMap model D}
  {A' : PrimitiveFlagMap model D'} {R : PrimitiveRetest A A'}

/-- The value of an additive raw function at any of its representatives. -/
theorem additiveRawAt_value (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (α : PacketLabel m)
    (r : (additiveRawAt hmodel X G word sign α).Representative) :
    (additiveRawAt hmodel X G word sign α).value r = additiveRawFun hmodel X G word sign α := by
  have read (g : LiftedFunction (FlagLift F) (n + k)) (same : additiveRawAt hmodel X G word sign α = g)
      {φ : ComplexSpace (n + k) → ℂ} (value : ∀ r, g.value r = φ) :
      (additiveRawAt hmodel X G word sign α).value r = φ := by
    subst same
    exact value r
  by_cases depth : α.1 = 0
  · refine read (additiveCentral X (additiveChartData G) word) ?_ fun _ => ?_
    · unfold additiveRawAt additiveRaw
      exact ite_eq_left depth
    · unfold additiveRawFun
      rw [ite_eq_left depth]
      rfl
  by_cases missing : labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) sign α
  · refine read (zeroLifted_local (FlagLift F) (n + k)) (additiveRawAt_absent depth missing) fun _ => ?_
    unfold additiveRawFun
    rw [ite_eq_right depth, ite_eq_left missing]
    rfl
  by_cases last : α.1 = Fin.last m
  · refine read (ordinaryCoefficientLift_local
      (flagCoefficient_local (((additiveTree X G word (additivePrefixData_mk hmodel X G word)).array
        sign).coeff (exponentOfCoordinates m (leafExponent_local α last)))) (FlagLift F)) ?_ fun _ => ?_
    · unfold additiveRawAt additiveRaw
      rw [ite_eq_right depth, ite_eq_right missing, dite_eq_left last]
    · unfold additiveRawFun
      rw [ite_eq_right depth, ite_eq_right missing, dite_eq_left last]
      rfl
  have prefixRaw : additiveRawAt hmodel X G word sign α = additivePrefixRaw hmodel X G word sign α := by
    unfold additiveRawAt additiveRaw
    rw [ite_eq_right depth, ite_eq_right missing, dite_eq_right last]
  by_cases early : α.1.val ≤ (additiveOuterLeadNode hmodel G).val
  · refine read _ (prefixRaw.trans (additivePrefixRaw_eq_of_le hmodel X G word sign α early)) fun _ => ?_
    unfold additiveRawFun
    rw [ite_eq_right depth, ite_eq_right missing, dite_eq_right last, ite_eq_left early]
    rfl
  · refine read _ (prefixRaw.trans (additivePrefixRaw_eq_of_gt hmodel X G word sign α early)) fun _ => ?_
    unfold additiveRawFun
    rw [ite_eq_right depth, ite_eq_right missing, dite_eq_right last, ite_eq_right early]

/-- The parent of an inserted node and its zero child are absent together. -/
theorem additive_unused_absent (rows : AdditiveRows hmodel A A' R.oldNode) (X : AdditiveChargeData K model)
    (word : List (Fin a)) (sign : Bool) {j : Fin M} (fresh : j ∉ range R.oldNode) (α : Space j.val) :
    labelAbsent (additiveTree X A' word (additivePrefixData_mk hmodel X A' word)) sign (PacketLabel.child j α 0) ↔
      labelAbsent (additiveTree X A' word (additivePrefixData_mk hmodel X A' word)) sign ⟨j.castSucc, α⟩ :=
  supportTree_unused_zero_child_of_nonempty _ _ (additivePrefixShifts_prefixLeftFinite hmodel X A' word)
    sign j α (additive_support_nonempty X word sign) fun _ member =>
      support_zero_at_inserted (additive_support_image rows X word sign) member fresh

/-- The native additive plan compares each unused parent with its zero child
on the representatives of any evaluation.
Source: `04-calculus.tex:1107–1137`, `06-additive.tex:1209–1748`. -/
theorem additive_unused_on_plan (rows : AdditiveRows hmodel A A' R.oldNode) (X : AdditiveChargeData K model)
    (word : List (Fin a)) (W : PacketRequest M N L b')
    {test : PacketTest F' N b' ((canonicalAdditiveChartDispersal hmodel X A' word).plan W).working}
    (Ev : PacketEvaluation (canonicalAdditiveChartDispersal hmodel X A' word).core test) :
    Unused R.oldNode Ev := by
  classical
  let X' := canonicalAdditiveChartDispersal hmodel X A' word
  let core := X'.core
  let pd := additivePrefixData_mk hmodel X A' word
  have frame : CleanRoom.RootFrame D' core := ⟨rfl, additiveChartExtension A',
    flagChartRegular (additiveChartExtension A'), HEq.rfl, HEq.rfl, fun _ _ => HEq.rfl⟩
  apply Unused.of_frame_and_raw R.oldNode frame Ev
  intro t used fresh z admitted inParent inChild
  let j := t.band
  let α := t.prefixValues
  let parent : PacketLabel M := ⟨j.castSucc, α⟩
  let child := PacketLabel.child j α 0
  let x := test.input z
  have absent := additive_unused_absent rows X word t.sign fresh α
  obtain ⟨left, _⟩ := (Ev.raw t.sign parent).sample_representative inParent
  obtain ⟨right, _⟩ := (Ev.raw t.sign child).sample_representative inChild
  have leftAt : RepresentativeAt (core.raw t.sign parent) (Ev.lift t.sign j) x :=
    ⟨left.representative, left.contains, left.same_lift.trans (Ev.raw_lift t.sign j α)⟩
  have childDepth : child.1 ≠ 0 := fun bad => Nat.succ_ne_zero j.val (congrArg Fin.val bad)
  have parentLast : parent.1 ≠ Fin.last M := fun bad => j.isLt.ne (congrArg Fin.val bad)
  have noLead : (additiveOuterLeadNode hmodel A').val ≠ j.val := fun same =>
    fresh ⟨additiveOuterLeadNode hmodel A, rows.lead.symm.trans (Fin.ext same)⟩
  have equal : additiveRawFun hmodel X A' word t.sign child =ᶠ[𝓝 x]
      additiveRawFun hmodel X A' word t.sign parent := by
    by_cases missing : labelAbsent (additiveTree X A' word pd) t.sign parent
    · -- an absent parent has positive depth
      have parentDepth : parent.1 ≠ 0 := fun bad => by
        obtain ⟨i, depth, _⟩ := missing
        rw [bad] at depth
        exact Nat.succ_ne_zero _ depth
      have childMissing : labelAbsent_local (additiveTree X A' word pd) t.sign child := absent.mpr missing
      have parentMissing : labelAbsent_local (additiveTree X A' word pd) t.sign parent := missing
      unfold additiveRawFun
      rw [ite_eq_right childDepth, ite_eq_right parentDepth, ite_eq_left childMissing, ite_eq_left parentMissing]
    have parentPresent : ¬ labelAbsent_local (additiveTree X A' word pd) t.sign parent := missing
    have childPresent : ¬ labelAbsent_local (additiveTree X A' word pd) t.sign child := absent.not.mpr missing
    by_cases early : j.val ≤ (additiveOuterLeadNode hmodel A').val
    · have childEarly : child.1.val ≤ (additiveOuterLeadNode hmodel A').val := by
        change j.val + 1 ≤ _
        omega
      have childLast : child.1 ≠ Fin.last M := fun bad => by
        have bound := (additiveOuterLeadNode hmodel A').isLt
        rw [bad, Fin.val_last] at childEarly
        omega
      have parentEarly : parent.1.val ≤ (additiveOuterLeadNode hmodel A').val := early
      unfold additiveRawFun
      rw [ite_eq_right childDepth, ite_eq_right childPresent, dite_eq_right childLast, ite_eq_left childEarly]
      by_cases root : parent.1 = 0
      · rw [ite_eq_left root]
      · rw [ite_eq_right root, ite_eq_right parentPresent, dite_eq_right parentLast, ite_eq_left parentEarly]
    · have parentDepth : parent.1 ≠ 0 := fun bad => early (by
        have zero : j.val = 0 := congrArg Fin.val bad
        omega)
      have parentLate : ¬ parent.1.val ≤ (additiveOuterLeadNode hmodel A').val := early
      have childLate : ¬ child.1.val ≤ (additiveOuterLeadNode hmodel A').val := by
        change ¬ j.val + 1 ≤ _
        omega
      have parentValue : additiveRawFun hmodel X A' word t.sign parent =
          additivePrefixValue hmodel X A' word t.sign j.val j.isLt.le α := by
        unfold additiveRawFun
        rw [ite_eq_right parentDepth, ite_eq_right parentPresent, dite_eq_right parentLast, ite_eq_right parentLate]
        rfl
      by_cases childLast : child.1 = Fin.last M
      · let window := (buildInitialPlan_local core W).working
        have zeroChild : 0 ∈ core.tree.children t.sign j α := by
          by_contra none
          refine childPresent ⟨j, rfl, ?_⟩
          change (Fin.snoc α 0 : Space (j.val + 1)) (Fin.last j.val) ∉
            core.tree.children t.sign j (fun i => (Fin.snoc α 0 : Space (j.val + 1)) i.castSucc)
          simpa only [Fin.snoc_last, Fin.snoc_castSucc] using none
        have term : 0 ∈ (sourcePrefixTruncation_local core.tree t.sign t.band t.prefixValues t.budget).terms :=
          ((sourcePrefixTruncation_local core.tree t.sign t.band t.prefixValues t.budget).exact_terms 0).mpr
            ⟨zeroChild, lt_of_le_of_lt (le_max_left (0 : ℝ) t.budget) (lt_add_one _)⟩
        have requested : window.RequestedMainLabel t.sign child :=
          Or.inr ⟨_, (buildInitialPlan_local core W).child_use t used 0 term, rfl, rfl, rfl,
            Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        have room := test.admittedRegion_subset_domain Ev.coverageThreshold t.sign j .fringe admitted
        have ordinary : complexOrdinaryPart x ∈
            additivePlanRoom hmodel X A' word (additiveChartData A') pd window := by
          rw [FlagRawJet.ChartShrink.complexOrdinaryPart_input]
          exact fitPlanRoom_inside (buildInitialPlan_local core W) _
            (isOpen_additivePlanRoom hmodel X A' word (additiveChartData A') pd window)
            (germ_mem_additivePlanRoom hmodel X A' word (additiveChartData A') pd window)
            (test.room_ordinary_range room).2
        have near := (isOpen_complexOrdinaryPreimage
          (isOpen_additivePlanRoom hmodel X A' word (additiveChartData A') pd window)).eventually_mem ordinary
        have last (d : ℕ) (bound : d ≤ M) (top : d = M) (γ : Space d) (y : ComplexSpace (N + L)) :
            additivePrefixValue hmodel X A' word t.sign M le_rfl (fun i => γ (Fin.cast top.symm i)) y =
              additivePrefixValue hmodel X A' word t.sign d bound γ y := by
          subst top
          rfl
        filter_upwards [near] with y hy
        rw [parentValue, additiveTerminal_raw_eq_prefixValue hmodel X A' word W t.sign child childLast
          requested childPresent y hy, ← additivePrefixValue_snoc_zero rows X fresh word t.sign α y]
        exact last (j.val + 1) j.isLt (congrArg Fin.val childLast) (Fin.snoc α 0) y
      · have childValue : additiveRawFun hmodel X A' word t.sign child =
            additivePrefixValue hmodel X A' word t.sign (j.val + 1) j.isLt (Fin.snoc α 0) := by
          unfold additiveRawFun
          rw [ite_eq_right childDepth, ite_eq_right childPresent, dite_eq_right childLast, ite_eq_right childLate]
          rfl
        refine Eventually.of_forall fun y => ?_
        rw [childValue, parentValue]
        exact additivePrefixValue_snoc_zero rows X fresh word t.sign α y
  refine ⟨leftAt, right, equal.mono fun y same => ?_⟩
  change (additiveRawAt hmodel X A' word t.sign child).value right.representative y =
    (additiveRawAt hmodel X A' word t.sign parent).value leftAt.representative y
  exact (congrFun (additiveRawAt_value hmodel X A' word t.sign child right.representative) y).trans
    (same.trans (congrFun (additiveRawAt_value hmodel X A' word t.sign parent leftAt.representative) y).symm)

#print axioms additive_unused_on_plan

end Hilbert16.AdditiveA
