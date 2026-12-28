import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.LaterTransition
import Hilbert16.MixedLayers.Charge.Pending.TransitionEvaluation
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.MixedLayers.Charge.Transitions
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Weighted.Pending.TransitionBeforeLead
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.PacketDesign.ProductTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PresentationIgnoredSlots
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SupportTreeUnusedPrefix
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedFrameBackgrounds
/-! # The unused transitions of a charge chart

Before the leading node the central function is kept on the zero prefix.
After it a label is the extraction of the presentation of its charge. The
extraction passes a node which the value does not read. At the terminal label
the plan's ordinary room reads that extraction from the coefficient germ.
Source: `04-calculus.tex:95–109,245–268,1107–1137`, `08-mixed.tex:209–517`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.CleanRoom Hilbert16.CleanRoom.Refinement
open scoped Topology
attribute [local instance] Classical.propDecidable
open private raw_value from Hilbert16.MixedLayers.Charge.Pending.TransitionEvaluation
open private weighted_exponentCoordinates_add weighted_exponentCoordinates_zero from
  Hilbert16.MixedLayers.Weighted.Pending.TransitionBeforeLead
open private rawFun_parent later_child_of_match later_rawFun_neg later_parent_raw_eq_extract
  later_child_raw_eq_extract later_extract_of_zero from Hilbert16.MixedLayers.Charge.Pending.LaterTransition

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedChargeChart

variable (X : MixedChargeChart G c₀ word A)

private theorem monoid_before {e : Retest.FlagExponent m} (member : e ∈ X.monoid)
    (l : Fin m) (before : l < mixedLeadNode A) : exponentCoordinates m e l = 0 := by
  change e ∈ AddSubmonoid.closure _ at member
  induction member using AddSubmonoid.closure_induction with
  | mem e he =>
    obtain ⟨ν,_,nonnegative,t,rfl⟩ := he
    rw [exponentCoordinates_ofCoordinates]
    exact X.exponent_before ν nonnegative t l before
  | zero => simp [weighted_exponentCoordinates_zero]
  | add x y _ _ left right =>
    rw [weighted_exponentCoordinates_add, Pi.add_apply, left, right, add_zero]

private theorem early_label_absent (sign : Bool) (label : PacketLabel m)
    (early : label.1.val ≤ (mixedLeadNode A).val) :
    labelAbsent (X.jet X.array).tree sign label ↔ label.2 ≠ 0 := by
  constructor
  · rintro ⟨j, len, absent⟩ zero
    apply absent
    change label.2 ⟨j.val, by omega⟩ ∈ PacketDesign.supportNext
      (Function.support (X.array sign).coeff ∪ X.monoid) j (fun i => label.2 ⟨i.val, by omega⟩)
    refine ⟨0, ?_, ?_, by simp [zero]⟩
    · rw [exponentOfCoordinates_zero]
      exact Or.inr (show (0 : Retest.FlagExponent m) ∈ AddSubmonoid.closure _ from AddSubmonoid.zero_mem _)
    · funext i
      simp [PacketLabel.takePrefix, zero]
  · intro nonzero
    have positive : 0 < label.1.val := by
      by_contra! h
      apply nonzero
      funext i
      have bound := i.isLt
      omega
    let last : Fin m := ⟨label.1.val - 1, by have h := label.1.isLt; omega⟩
    have len : last.val + 1 = label.1.val := by dsimp [last]; omega
    refine ⟨last, len, ?_⟩
    change label.2 ⟨last.val, by omega⟩ ∉ PacketDesign.supportNext
      (Function.support (X.array sign).coeff ∪ X.monoid) last
        (fun i => label.2 ⟨i.val, by omega⟩)
    rintro ⟨ν, hν, readPrefix, readLast⟩
    apply nonzero
    funext i
    let j : Fin m := ⟨i.val, i.isLt.trans_le (Nat.le_of_lt_succ label.1.isLt)⟩
    have before : j < mixedLeadNode A := i.isLt.trans_le early
    have valueZero : ν j = 0 := by
      rcases hν with entry | monoid
      · exact X.array_before sign ν entry j before
      · simpa only [exponentCoordinates_ofCoordinates] using X.monoid_before monoid j before
    have eq : ν j = label.2 i := by
      by_cases prev : i.val < last.val
      · exact congrFun readPrefix ⟨i.val, prev⟩
      · have idx : j = last := by apply Fin.ext; change i.val = last.val; omega
        have index : (⟨last.val, by omega⟩ : Fin label.1.val) = i :=
          Fin.ext (congrArg Fin.val idx).symm
        simpa only [idx, index] using readLast
    exact eq.symm.trans valueZero

private theorem early_raw (sign : Bool) (label : PacketLabel m)
    (early : label.1.val ≤ (mixedLeadNode A).val) :
    ((X.jet X.array).toCore X.nodes_pos).raw sign label =
      if label.2 = 0 then mixedCentral X.passage X.data word else zeroLifted (FlagLift F) (n + k) := by
  classical
  change mixedRaw (mixedCentral X.passage X.data word) (supportPacketTree X.array X.monoid X.monoid_finite)
    X.prefixRaw sign label = _
  have absent := X.early_label_absent sign label early
  change labelAbsent (supportPacketTree X.array X.monoid X.monoid_finite) sign label ↔ label.2 ≠ 0 at absent
  by_cases root : label.1 = 0
  · have zero : label.2 = 0 := by
      funext i
      have empty : label.1.val = 0 := congrArg Fin.val root
      have bound := i.isLt
      omega
    simp only [mixedRaw, ite_eq_left root, ite_eq_left zero]
  · by_cases zero : label.2 = 0
    · have present : ¬ labelAbsent (supportPacketTree X.array X.monoid X.monoid_finite) sign label :=
        fun h => (absent.mp h) zero
      have nonterminal : label.1 ≠ Fin.last m := by
        intro last
        have value : label.1.val = m := congrArg Fin.val last
        have lead := (mixedLeadNode A).isLt
        omega
      simp only [mixedRaw, ite_eq_right root, ite_eq_right present, dite_eq_right nonterminal, ite_eq_left zero,
        MixedChargeChart.prefixRaw, ite_eq_left early]
    · have missing := absent.mpr zero
      simp only [mixedRaw, ite_eq_right root, ite_eq_left missing, ite_eq_right zero]

private theorem present_of_single_formula {U : Type} {d : ℕ}
    {f g h : LiftedFunction U d} (old : f = h) (new : g = h)
    (formula : ∀ r s : h.Representative, h.value r = h.value s)
    {u v : U} {x : ComplexSpace d} (left : RepresentativeAt f u x)
    (right : RepresentativeAt g v x) : Present id f g u v x := by
  subst f
  subst g
  exact ⟨left, right, EventuallyEq.of_eq (formula right.representative left.representative)⟩

/-- Before the leading node the seam holds on every pair of representatives.
Source: `04-calculus.tex:95–109,1107–1137`, `08-mixed.tex:209–262`. -/
theorem unused_main_beforeLead {R : PacketRequest m n k b} {test : PacketTest F n b R}
    (E : PacketEvaluation ((X.jet X.array).toCore X.nodes_pos) test)
    (sign : Bool) (j : Fin m) (early : j < mixedLeadNode A) (a : Space j.val) {z : ℂ}
    (parentDomain : z ∈ E.domain sign ⟨j.castSucc, a⟩)
    (childDomain : z ∈ E.domain sign (PacketLabel.child j a 0)) :
    UnusedSeam ((X.jet X.array).toCore X.nodes_pos).toPacketAtlas j a sign
      (test.input z) (E.lift sign j) (E.raw sign (PacketLabel.child j a 0)).lift := by
  classical
  obtain ⟨parent, _⟩ := (E.raw sign ⟨j.castSucc, a⟩).sample_representative parentDomain
  obtain ⟨child, _⟩ := (E.raw sign (PacketLabel.child j a 0)).sample_representative childDomain
  have parentEq := X.early_raw sign ⟨j.castSucc, a⟩ early.le
  have childEq := X.early_raw sign (PacketLabel.child j a 0) early
  have sameZero : (PacketLabel.child j a 0).2 = 0 ↔ a = 0 := by
    change (Fin.snoc a 0 : Space (j.val + 1)) = 0 ↔ a = 0
    constructor
    · intro eq
      funext i
      simpa only [Fin.snoc_castSucc, Pi.zero_apply] using congrFun eq i.castSucc
    · intro eq
      subst a
      funext i
      refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp
  by_cases zero : a = 0
  · refine present_of_single_formula (h := mixedCentral X.passage X.data word) ?_ ?_ (fun _ _ => rfl)
      ⟨parent.representative, parent.contains, parent.same_lift.trans (E.raw_lift sign j a)⟩ child
    · simpa [zero] using parentEq
    · simpa [sameZero, zero] using childEq
  · refine present_of_single_formula (h := zeroLifted (FlagLift F) (n + k)) ?_ ?_ (fun _ _ => rfl)
      ⟨parent.representative, parent.contains, parent.same_lift.trans (E.raw_lift sign j a)⟩ child
    · simpa only [ite_eq_right zero] using parentEq
    · simpa only [sameZero, ite_eq_right zero] using childEq

/-- After the leading node the plan pays the seam of a node which no
presentation value reads.
Source: `04-calculus.tex:245–268,1107–1137`, `08-mixed.tex:438–517`. -/
theorem unused_main_afterLead (R : PacketRequest m n k b)
    {test : PacketTest F n b (X.plan X.array R).working}
    (E : PacketEvaluation ((X.jet X.array).toCore X.nodes_pos) test)
    (t : TransitionRequest m) (used : t ∈ (X.plan X.array R).working.transitions)
    (afterLead : mixedLeadNode A < t.band)
    (unused : ∀ ν (hν : 0 ≤ ν), (X.pres ν hν).ValueUnusedAt t.band)
    {z : ℂ} (room : z ∈ (test.geometry.room t.sign t.band).domain)
    (parentDomain : z ∈ E.domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (childDomain : z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues 0)) :
    UnusedSeam ((X.jet X.array).toCore X.nodes_pos).toPacketAtlas t.band t.prefixValues t.sign
      (test.input z) (E.lift t.sign t.band) (E.raw t.sign (PacketLabel.child t.band t.prefixValues 0)).lift := by
  classical
  let core := (X.jet X.array).toCore X.nodes_pos
  let parent : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  let child := PacketLabel.child t.band t.prefixValues 0
  let P := (buildInitialSourcePlan core R).toPlannedPacketRequest
  have ordinaryInput : complexOrdinaryPart (test.input z) = test.ordinary.value z := by
    funext i
    simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
  have ordinary : complexOrdinaryPart (test.input z) ∈ X.planRoom X.array P.working := by
    rw [ordinaryInput]
    exact fitPlanRoom_inside (w := X.sideWeight P.working) P _ (X.isOpen_planRoom X.array P.working)
      (X.germ_mem_planRoom X.array P.working) (test.room_ordinary_range room).2
  have localRoom : ∀ᶠ x in 𝓝 (test.input z), complexOrdinaryPart x ∈ X.planRoom X.array P.working :=
    (isOpen_complexOrdinaryPreimage (X.isOpen_planRoom X.array _)).eventually_mem ordinary
  have bandPositive : 0 < t.band.val := (Nat.zero_le _).trans_lt afterLead
  have parentDepth : parent.1 ≠ 0 := fun eq => bandPositive.ne' (congrArg Fin.val eq)
  have childDepth : child.1 ≠ 0 := by
    intro eq
    have impossible : t.band.val + 1 = 0 := congrArg Fin.val eq
    omega
  have absentValue (missing : labelAbsent (X.jet X.array).tree t.sign child) (x : ComplexSpace (n + k)) :
      X.rawFun X.array t.sign child x = 0 := by
    simp only [MixedChargeChart.rawFun, ite_eq_right childDepth, ite_eq_left missing]
  have localEq : X.rawFun X.array t.sign child =ᶠ[𝓝 (test.input z)] X.rawFun X.array t.sign parent := by
    by_cases missing : labelAbsent (X.jet X.array).tree t.sign parent
    · have childMissing : labelAbsent (X.jet X.array).tree t.sign child :=
        supportTree_absent_child X.array X.monoid X.monoid_finite t.sign t.band bandPositive t.prefixValues 0 missing
      refine Eventually.of_forall fun x => (absentValue childMissing x).trans ?_
      simp only [MixedChargeChart.rawFun, ite_eq_right parentDepth, ite_eq_left missing]
    · by_cases charge : 0 ≤ mixedLeadCharge A t.prefixValues
      · have extract := (X.widePres _ charge).extract_snoc_zero_of_value t.band (unused _ charge) t.prefixValues
        by_cases zeroChild : 0 ∈ core.tree.children t.sign t.band t.prefixValues
        · have cutPositive : 0 < ((X.plan X.array R).truncation t used).cutoff :=
            sourcePrefixTruncation_positive core.tree t.sign t.band t.prefixValues t.budget
          have included := (((X.plan X.array R).truncation t used).exact_terms 0).mpr ⟨zeroChild, cutPositive⟩
          filter_upwards [localRoom] with x hx
          exact (later_child_raw_eq_extract X X.array R t used rfl afterLead charge 0 included x (.inr hx)).trans
            ((congrFun extract x).trans (later_parent_raw_eq_extract X X.array t missing afterLead charge x).symm)
        · have childMissing : labelAbsent (X.jet X.array).tree t.sign child := by
            refine ⟨t.band, rfl, ?_⟩
            change (Fin.snoc t.prefixValues 0 : Space (t.band.val + 1)) (Fin.last t.band.val) ∉
              core.tree.children t.sign t.band (fun i => (Fin.snoc t.prefixValues 0 : Space (t.band.val + 1)) i.castSucc)
            simpa only [Fin.snoc_last, Fin.snoc_castSucc] using zeroChild
          refine Eventually.of_forall fun x => (absentValue childMissing x).trans ?_
          rw [later_parent_raw_eq_extract X X.array t missing afterLead charge x, ← extract]
          by_contra nonzero
          obtain ⟨β,agrees⟩ := (X.widePres _ charge).exists_match_of_extract_ne_zero (Ne.symm nonzero)
          by_cases member : mixedLeadCharge A t.prefixValues ∈ X.chargeSet
          · exact zeroChild (later_child_of_match X X.array _ charge member t.sign t.band t.prefixValues 0 β agrees)
          · exact nonzero (later_extract_of_zero (X.widePres _ charge) (X.value_zero _ charge member) _ _ _ x).symm
      · refine Eventually.of_forall fun x =>
          (later_rawFun_neg X X.array t afterLead charge rfl 0 x).trans ?_
        exact ((congrFun (rawFun_parent X X.array t missing afterLead) x).trans (by rw [dite_eq_right charge])).symm
  obtain ⟨left, _⟩ := (E.raw t.sign parent).sample_representative parentDomain
  obtain ⟨right, _⟩ := (E.raw t.sign child).sample_representative childDomain
  refine ⟨⟨left.representative, left.contains, left.same_lift.trans (E.raw_lift t.sign t.band t.prefixValues)⟩, right, ?_⟩
  filter_upwards [localEq] with x eq
  exact (raw_value X X.array t.sign child _ x).trans (eq.trans (raw_value X X.array t.sign parent _ x).symm)

/-- A charge plan has identity transitions at the inserted nodes, when the
leading node is retained and no presentation value reads an inserted node.
Source: `04-calculus.tex:1107–1137`, `08-mixed.tex:209–517`. -/
theorem unused_on_plan {m₀ : ℕ} (node : Fin m₀ ↪o Fin m) (leadRetained : mixedLeadNode A ∈ range node)
    (unused : ∀ j ∉ range node, ∀ ν (hν : 0 ≤ ν), (X.pres ν hν).ValueUnusedAt j)
    (R : PacketRequest m n k b) {test : PacketTest F n b (X.plan X.array R).working}
    (E : PacketEvaluation ((X.jet X.array).toCore X.nodes_pos) test)
    (frame : RootFrame D ((X.jet X.array).toCore X.nodes_pos)) : Unused node E := by
  apply Unused.of_frame_and_raw node frame E
  intro t used inserted z admitted parent child
  rcases lt_trichotomy t.band (mixedLeadNode A) with before | equal | after
  · exact X.unused_main_beforeLead E t.sign t.band before t.prefixValues parent child
  · exact (inserted (equal.symm ▸ leadRetained)).elim
  · exact X.unused_main_afterLead R E t used after (unused _ inserted)
      (test.admittedRegion_subset_domain E.coverageThreshold _ _ _ admitted) parent child

end MixedChargeChart

#print axioms MixedChargeChart.unused_main_beforeLead
#print axioms MixedChargeChart.unused_main_afterLead
#print axioms MixedChargeChart.unused_on_plan

end Hilbert16.MixedLayers
