import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.LaterTransition
import Hilbert16.MixedLayers.Charge.Pending.TerminalCoefficient
import Hilbert16.MixedLayers.Charge.Pending.TerminalLeafBall
import Hilbert16.MixedLayers.Charge.Pending.TransitionEvaluation
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.Negative
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.RawIdentity
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.RawParent
import Hilbert16.MixedLayers.Weighted.Pending.TerminalCoefficient
import Hilbert16.MixedLayers.Weighted.Pending.TerminalLeafBall
import Hilbert16.MixedLayers.Weighted.Pending.TerminalValue
import Hilbert16.MixedLayers.Weighted.Pending.TransitionEvaluation
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ChargeUnusedSeams
import Hilbert16.TerminalAtlas.RootAdapter.Pending.FlagPresentationUnusedExtraction
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PresentationIgnoredSlots
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SupportTreeUnusedPrefix
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedRawFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.WeightedNonterminalUnusedSeam
import Hilbert16.TerminalAtlas.RootAdapter.Pending.WeightedPlanUnused
/-! # Mixed charts do not use an inserted node

The weighted charts and the charge chart read their raw functions from
extractions of presentations. At a node which the arguments or the values do
not use, the extraction of the zero child is that of the parent and every other
child is zero. At the last node the extraction is the terminal value of the
chart, an ordinary function on the box room.
Source: `08-mixed.tex:438–517,1138–1225,1366–1423`, `04-calculus.tex:95–109,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.PacketCalculus
attribute [local instance] Classical.propDecidable
open private MixedWeightedChart.raw_value from Hilbert16.MixedLayers.Weighted.Pending.TransitionEvaluation
open private weighted_rawFun_zero_child from
  Hilbert16.TerminalAtlas.RootAdapter.Pending.WeightedNonterminalUnusedSeam
open private finalId_extract_band_ordinary finalId_pres_congr from
  Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.RawIdentity
open private finalZero_rawFun_parent_neg from Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.Negative
open private raw_value from Hilbert16.MixedLayers.Charge.Pending.TransitionEvaluation
open private early_label_absent from Hilbert16.TerminalAtlas.RootAdapter.Pending.ChargeUnusedSeams
open private rawFun_parent rawFun_child later_child_of_match later_parent_raw_eq_extract later_extract_of_zero from
  Hilbert16.MixedLayers.Charge.Pending.LaterTransition

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D} {j : Fin m}

private theorem ordinary_append (x : ComplexSpace (n + k)) :
    complexOrdinaryPart x = complexOrdinaryPart (Fin.append (complexOrdinaryPart x) (0 : ComplexSpace k)) := by
  funext i
  simp [complexOrdinaryPart]

private theorem extract_top_ordinary {E : FlagChartExtension D} (P : FlagPresentation E) {d : ℕ} (bound : d ≤ m)
    (top : d = m) (γ : Space d) (x : ComplexSpace (n + k)) :
    P.extract d bound γ x = P.extract d bound γ (Fin.append (complexOrdinaryPart x) (0 : ComplexSpace k)) := by
  subst top
  exact finalId_extract_band_ordinary P γ x _ (ordinary_append x)

private theorem weighted_leaf_cast (X : MixedWeightedChart word A) {d : ℕ} (bound : d ≤ m) (top : d = m) (γ : Space d)
    (w : ComplexSpace n) : X.leafValue (fun l => γ (Fin.cast top.symm l)) w =
      if hν : 0 ≤ X.charge γ then
        (X.pres _ hν true (X.finalBin γ)).extract d bound γ (Fin.append w (0 : ComplexSpace k)) else 0 := by
  subst top
  rfl

private theorem weighted_charge_snoc (X : MixedWeightedChart word A) (after : X.lead < j) (α : Space j.val) :
    X.charge (Fin.snoc α 0 : Space (j.val + 1)) = X.charge α := by
  have parentDepth : X.lead.val < j.val := after
  have childDepth : X.lead.val < j.val + 1 := parentDepth.trans (Nat.lt_succ_self _)
  change weightedCharge X.lead X.leadCoeff (Fin.snoc α 0) = weightedCharge X.lead X.leadCoeff α
  have index : (⟨X.lead.val,childDepth⟩ : Fin (j.val + 1)) = (⟨X.lead.val,parentDepth⟩ : Fin j.val).castSucc := rfl
  simp only [weightedCharge,dite_eq_left childDepth,dite_eq_left parentDepth,index,Fin.snoc_castSucc]

private theorem weighted_parent_leaf (X : MixedWeightedChart word A) (sign : Bool) (α : Space j.val)
    (final : j.val + 1 = m) (after : X.lead < j) (finalBand : X.binLimit ≤ j.val)
    (present : ¬ labelAbsent (X.jet X.array).tree sign ⟨j.castSucc,α⟩)
    (exponentUnused : ∀ ν (hν : 0 ≤ ν) i, (X.basePres ν hν).exponent i j = 0) (x : ComplexSpace (n + k)) :
    X.rawFun X.array sign ⟨j.castSucc,α⟩ x = X.leafValue (zeroExtension j α) (complexOrdinaryPart x) := by
  let t : TransitionRequest m := ⟨sign,j,α,0⟩
  have same := weighted_charge_snoc X after α
  rw [← terminalExponent_zero_child j α (Fin.ext final)]
  refine Eq.trans ?_ (weighted_leaf_cast X j.isLt final (Fin.snoc α 0) (complexOrdinaryPart x)).symm
  by_cases charge : 0 ≤ X.charge α
  · have child : 0 ≤ X.charge (Fin.snoc α 0 : Space (j.val + 1)) := same ▸ charge
    have pass := ((X.pres _ charge true (X.finalBin α)).extract_snoc_zero_of_unused j
      (fun i => exponentUnused _ charge i) α).2
    rw [dite_eq_left child,finalId_pres_congr X child charge same true _,X.finalBin_snoc _ _ _ finalBand,
      ← extract_top_ordinary _ j.isLt final (Fin.snoc α 0) x,congrFun pass x]
    exact congrFun (X.final_rawFun_parent X.array t present after charge finalBand) x
  · rw [dite_eq_right (same.symm ▸ charge)]
    exact finalZero_rawFun_parent_neg X X.array t present after charge x

/-- A weighted chart does not use a node which its arguments do not use.
Source: `08-mixed.tex:1138–1225,1366–1423`, `04-calculus.tex:95–109,1107–1137`. -/
theorem MixedWeightedChart.unusedFamily (X : MixedWeightedChart word A) (retirement : Fin m)
    (noLead : j ≠ X.lead) (noBin : j ≠ X.binNode) (noRetirement : j ≠ retirement)
    (limit : X.binLimit = retirement.val + 1)
    (supportUnused : ∀ sign (ν : Space m),
      exponentOfCoordinates m ν ∈ Function.support (X.array sign).coeff ∪ X.monoid → ν j = 0)
    (exponentUnused : ∀ ν (hν : 0 ≤ ν) i, (X.basePres ν hν).exponent i j = 0) :
    UnusedFamily ((X.jet X.array).toCore X.nodes_pos).coefficientFamily X.boxRoom j := by
  let core := (X.jet X.array).toCore X.nodes_pos
  have leadNe : j.val ≠ X.lead.val := fun eq => noLead (Fin.ext eq)
  have binNe : j.val ≠ X.binNode.val := fun eq => noBin (Fin.ext eq)
  have retirementNe : j.val ≠ retirement.val := fun eq => noRetirement (Fin.ext eq)
  have parentRoot (positive : 0 < j.val) : (j.castSucc : Fin (m + 1)) ≠ 0 := fun eq => positive.ne' (congrArg Fin.val eq)
  have parentLast : (j.castSucc : Fin (m + 1)) ≠ Fin.last m := fun eq => j.isLt.ne (congrArg Fin.val eq)
  have childRoot (α : Space j.val) : (PacketLabel.child j α 0).1 ≠ 0 := fun eq => Nat.succ_ne_zero j.val (congrArg Fin.val eq)
  refine UnusedFamily.of_support core X.array X.monoid X.monoid_finite rfl (fun sign => ⟨0,.inr ?_⟩) supportUnused
    (fun sign α positive (absent : labelAbsent (X.jet X.array).tree sign ⟨j.castSucc,α⟩) r x hx => ?_)
    (fun later sign α (childPresent : ¬ labelAbsent (X.jet X.array).tree sign (PacketLabel.child j α 0))
      (parentPresent : 0 < j.val → ¬ labelAbsent (X.jet X.array).tree sign ⟨j.castSucc,α⟩) r s x hr hs _ => ?_)
    (fun final sign α _ (parentPresent : 0 < j.val → ¬ labelAbsent (X.jet X.array).tree sign ⟨j.castSucc,α⟩) => ?_)
  · rw [exponentOfCoordinates_zero]
    exact (show (0 : Retest.FlagExponent m) ∈ AddSubmonoid.closure _ from AddSubmonoid.zero_mem _)
  · refine (MixedWeightedChart.raw_value X X.array sign _ r x hx).trans ?_
    unfold MixedWeightedChart.rawFun
    rw [ite_eq_right (parentRoot positive),ite_eq_left absent]
  · refine (MixedWeightedChart.raw_value X X.array sign _ s x hs).trans
      (Eq.trans ?_ (MixedWeightedChart.raw_value X X.array sign _ r x hr).symm)
    rcases Nat.lt_or_gt_of_ne leadNe with before | after
    · have childLast : (PacketLabel.child j α 0).1 ≠ Fin.last m := fun eq => later.ne (congrArg Fin.val eq)
      have childEarly : (PacketLabel.child j α 0).1.val ≤ X.lead.val := before
      have parentEarly : (⟨j.castSucc,α⟩ : PacketLabel m).1.val ≤ X.lead.val := before.le
      unfold MixedWeightedChart.rawFun
      rw [ite_eq_right (childRoot α),ite_eq_right childPresent,dite_eq_right childLast,ite_eq_left childEarly]
      by_cases positive : 0 < j.val
      · rw [ite_eq_right (parentRoot positive),ite_eq_right (parentPresent positive),dite_eq_right parentLast,
          ite_eq_left parentEarly]
      · rw [ite_eq_left (show (j.castSucc : Fin (m + 1)) = 0 from Fin.ext (Nat.eq_zero_of_not_pos positive))]
    · refine congrFun (weighted_rawFun_zero_child X X.array sign j α after later (by omega) ?_ (supportUnused sign)
        exponentUnused) x
      by_cases afterBin : X.binNode.val < j.val
      · have afterChild : X.binNode.val < j.val + 1 := by omega
        simp only [bandStage,afterBin,afterChild,decide_true]
      · have beforeChild : ¬ X.binNode.val < j.val + 1 := by omega
        simp only [bandStage,afterBin,beforeChild,decide_false]
  · have bound := X.lead.isLt
    have retirementBound := retirement.isLt
    have after : X.lead.val < j.val := by omega
    have finalBand : X.binLimit ≤ j.val := by omega
    obtain ⟨Λ,domainΛ,valueΛ⟩ := exists_leaf_on_room (k := k) (sign := sign) (j := j)
      ((X.jet X.array).coefficient sign) (X.planRoom X.array) (X.isOpen_planRoom X.array)
      (X.germ_mem_planRoom X.array) X.boxRoom_open X.germ_mem_boxRoom X.leafValue
      (fun ν => by
        obtain ⟨r,M,positive,_,ball⟩ := X.leafValue_ball_bound ν
        exact fun w hw => (ball w hw).1 w (Metric.mem_ball_self positive))
      (fun W β last named w hw =>
        (X.coefficient_eq_leafValue X.array rfl W sign β last (Or.inl named) hw).2) final α
    refine ⟨Λ,domainΛ.ge,fun r x hx _ => ?_⟩
    rw [valueΛ]
    exact (MixedWeightedChart.raw_value X X.array sign _ r x hx).trans (weighted_parent_leaf X sign α final after
      finalBand (parentPresent ((Nat.zero_le _).trans_lt after)) exponentUnused x)

section Charge

variable {G : MixedTreeCoefficients S} {c₀ : ℝ}

private theorem charge_leaf_cast (X : MixedChargeChart G c₀ word A) {d : ℕ} (bound : d ≤ m) (top : d = m) (γ : Space d)
    (w : ComplexSpace n) : X.leafValue (fun l => γ (Fin.cast top.symm l)) w =
      if hν : 0 ≤ mixedLeadCharge A γ then
        (X.pres _ hν).extract d bound γ (Fin.append w (0 : ComplexSpace k)) else 0 := by
  subst top
  rfl

private theorem mixedLeadCharge_snoc (after : mixedLeadNode A < j) (α : Space j.val) :
    mixedLeadCharge A (Fin.snoc α 0 : Space (j.val + 1)) = mixedLeadCharge A α := by
  have parentDepth : (mixedLeadNode A).val < j.val := after
  have childDepth : (mixedLeadNode A).val < j.val + 1 := parentDepth.trans (Nat.lt_succ_self _)
  have index : (⟨(mixedLeadNode A).val,childDepth⟩ : Fin (j.val + 1)) =
      (⟨(mixedLeadNode A).val,parentDepth⟩ : Fin j.val).castSucc := rfl
  simp only [mixedLeadCharge,dite_eq_left childDepth,dite_eq_left parentDepth,index,Fin.snoc_castSucc]

private theorem charge_pres_congr (X : MixedChargeChart G c₀ word A) {ν₁ ν₂ : ℝ} (h₁ : 0 ≤ ν₁) (h₂ : 0 ≤ ν₂)
    (same : ν₁ = ν₂) : X.pres ν₁ h₁ = X.pres ν₂ h₂ := by
  subst same
  rfl

private theorem charge_parent_leaf (X : MixedChargeChart G c₀ word A) (sign : Bool) (α : Space j.val)
    (final : j.val + 1 = m) (after : mixedLeadNode A < j)
    (present : ¬ labelAbsent (X.jet X.array).tree sign ⟨j.castSucc,α⟩)
    (unused : ∀ ν (hν : 0 ≤ ν), (X.pres ν hν).ValueUnusedAt j) (x : ComplexSpace (n + k)) :
    X.rawFun X.array sign ⟨j.castSucc,α⟩ x = X.leafValue (zeroExtension j α) (complexOrdinaryPart x) := by
  let t : TransitionRequest m := ⟨sign,j,α,0⟩
  have same := mixedLeadCharge_snoc (A := A) after α
  rw [← terminalExponent_zero_child j α (Fin.ext final)]
  refine Eq.trans ?_ (charge_leaf_cast X j.isLt final (Fin.snoc α 0) (complexOrdinaryPart x)).symm
  refine (congrFun (rawFun_parent X X.array t present after) x).trans ?_
  by_cases charge : 0 ≤ mixedLeadCharge A α
  · have child : 0 ≤ mixedLeadCharge A (Fin.snoc α 0 : Space (j.val + 1)) := same ▸ charge
    rw [dite_eq_left child,charge_pres_congr X child charge same,
      ← extract_top_ordinary _ j.isLt final (Fin.snoc α 0) x,
      congrFun ((X.pres _ charge).extract_snoc_zero_of_value j (unused _ charge) α) x]
    rw [dite_eq_left (show 0 ≤ mixedLeadCharge A t.prefixValues from charge)]
    rfl
  · rw [dite_eq_right (show ¬ 0 ≤ mixedLeadCharge A (Fin.snoc α 0 : Space (j.val + 1)) from same.symm ▸ charge),
      dite_eq_right (show ¬ 0 ≤ mixedLeadCharge A t.prefixValues from charge)]

/-- A charge chart does not use a node which its values do not read.
Source: `08-mixed.tex:209–517`, `04-calculus.tex:95–109,1107–1137`. -/
theorem MixedChargeChart.unusedFamily (X : MixedChargeChart G c₀ word A) (noLead : j ≠ mixedLeadNode A)
    (unused : ∀ ν (hν : 0 ≤ ν), (X.pres ν hν).ValueUnusedAt j) :
    UnusedFamily ((X.jet X.array).toCore X.nodes_pos).coefficientFamily X.boxRoom j := by
  let core := (X.jet X.array).toCore X.nodes_pos
  let tree := (X.jet X.array).tree
  have leadNe : j.val ≠ (mixedLeadNode A).val := fun eq => noLead (Fin.ext eq)
  have parentLast : (j.castSucc : Fin (m + 1)) ≠ Fin.last m := fun eq => j.isLt.ne (congrArg Fin.val eq)
  have present_child {sign : Bool} {α : Space j.val} {c : ℝ} (known : c ∈ tree.children sign j α) :
      ¬ labelAbsent tree sign (PacketLabel.child j α c) :=
    fun absent => (labelAbsent_child_iff tree sign α c).mp absent known
  have present_parent {sign : Bool} {α : Space j.val} {c : ℝ} (positive : 0 < j.val) (known : c ∈ tree.children sign j α) :
      ¬ labelAbsent tree sign ⟨j.castSucc,α⟩ := fun absent =>
    present_child known (supportTree_absent_child X.array X.monoid X.monoid_finite sign j positive α c absent)
  have zero_known (sign : Bool) : (0 : ℝ) ∈ tree.children sign j (0 : Space j.val) := by
    change (0 : ℝ) ∈ PacketDesign.supportNext (Function.support (X.array sign).coeff ∪ X.monoid) j 0
    refine ⟨0,.inr ?_,rfl,rfl⟩
    rw [exponentOfCoordinates_zero]
    exact (show (0 : Retest.FlagExponent m) ∈ AddSubmonoid.closure _ from AddSubmonoid.zero_mem _)
  have early_zero (before : j.val < (mixedLeadNode A).val) {sign : Bool} {α : Space j.val} {c : ℝ}
      (known : c ∈ tree.children sign j α) : α = 0 ∧ c = 0 := by
    have zero : (PacketLabel.child j α c).2 = 0 := by
      by_contra nonzero
      exact present_child known ((early_label_absent X sign (PacketLabel.child j α c) before).mpr nonzero)
    constructor
    · funext i
      have read := congrFun zero i.castSucc
      change (Fin.snoc α c : Space (j.val + 1)) i.castSucc = 0 at read
      rwa [Fin.snoc_castSucc] at read
    · have read := congrFun zero (Fin.last j.val)
      change (Fin.snoc α c : Space (j.val + 1)) (Fin.last j.val) = 0 at read
      rwa [Fin.snoc_last] at read
  have central (sign : Bool) (label : PacketLabel m) (early : label.1.val ≤ (mixedLeadNode A).val) (zero : label.2 = 0)
      (x : ComplexSpace (n + k)) : X.rawFun X.array sign label x = mixedComplexJet X.passage C word (X.data.point x) := by
    have present : ¬ labelAbsent (X.jet X.array).tree sign label :=
      fun absent => (early_label_absent X sign label early).mp absent zero
    have nonterminal : label.1 ≠ Fin.last m := fun last => by
      have depth : label.1.val = m := congrArg Fin.val last
      have bound := (mixedLeadNode A).isLt
      omega
    unfold MixedChargeChart.rawFun
    by_cases root : label.1 = 0
    · rw [ite_eq_left root]
    · rw [ite_eq_right root,ite_eq_right present,dite_eq_right nonterminal,ite_eq_left early]
  refine UnusedFamily.of_core core (fun sign α gone r x _ _ => ?_) (fun later sign α c known r s x _ _ _ => ?_)
    (fun final sign α known => ?_) (fun final sign ν nonzero => ?_)
  · refine (raw_value X X.array sign _ r x).trans ?_
    have absent_zero (positive : 0 < j.val) (absent : labelAbsent (X.jet X.array).tree sign ⟨j.castSucc,α⟩) :
        X.rawFun X.array sign ⟨j.castSucc,α⟩ x = 0 := by
      unfold MixedChargeChart.rawFun
      rw [ite_eq_right (show (j.castSucc : Fin (m + 1)) ≠ 0 from fun eq => positive.ne' (congrArg Fin.val eq)),
        ite_eq_left absent]
    rcases Nat.lt_or_gt_of_ne leadNe with before | after
    · have nonzero : α ≠ 0 := by
        rintro rfl
        exact gone (zero_known sign)
      have positive : 0 < j.val := by
        by_contra root
        exact nonzero (funext fun i => absurd (i.isLt.trans_le (Nat.le_of_not_lt root)) (Nat.not_lt_zero _))
      exact absent_zero positive ((early_label_absent X sign ⟨j.castSucc,α⟩ before.le).mpr nonzero)
    · by_cases absent : labelAbsent (X.jet X.array).tree sign ⟨j.castSucc,α⟩
      · exact absent_zero ((Nat.zero_le _).trans_lt after) absent
      · let t : TransitionRequest m := ⟨sign,j,α,0⟩
        by_cases charge : 0 ≤ mixedLeadCharge A α
        · refine (later_parent_raw_eq_extract X X.array t absent after charge x).trans ?_
          have pass := (X.widePres _ charge).extract_snoc_zero_of_value j (unused _ charge) α
          refine (congrFun pass x).symm.trans ?_
          by_contra nonzero
          obtain ⟨β,agrees⟩ := (X.widePres _ charge).exists_match_of_extract_ne_zero nonzero
          by_cases member : mixedLeadCharge A α ∈ X.chargeSet
          · exact gone (later_child_of_match X X.array _ charge member sign j α 0 β agrees)
          · exact nonzero (later_extract_of_zero (X.widePres _ charge) (X.value_zero _ charge member) _ _ _ x)
        · refine (congrFun (rawFun_parent X X.array t absent after) x).trans ?_
          rw [dite_eq_right (show ¬ 0 ≤ mixedLeadCharge A t.prefixValues from charge)]
  · refine (raw_value X X.array sign _ s x).trans
      (Eq.trans ?_ (congrArg (fun v : ℂ => if c = 0 then v else 0) (raw_value X X.array sign _ r x).symm))
    rcases Nat.lt_or_gt_of_ne leadNe with before | after
    · obtain ⟨rfl,rfl⟩ := early_zero before known
      rw [ite_eq_left rfl,central sign ⟨j.castSucc,0⟩ before.le rfl x]
      refine central sign (PacketLabel.child j 0 0) before ?_ x
      funext i
      change (Fin.snoc (0 : Space j.val) 0 : Space (j.val + 1)) i = 0
      refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp
    · let t : TransitionRequest m := ⟨sign,j,α,0⟩
      have parent := congrFun (rawFun_parent X X.array t (present_parent ((Nat.zero_le _).trans_lt after) known) after) x
      have child := congrFun (rawFun_child X X.array t after c (present_child known) later.ne) x
      refine child.trans (Eq.trans ?_ (congrArg (fun v : ℂ => if c = 0 then v else 0) parent.symm))
      by_cases charge : 0 ≤ mixedLeadCharge A t.prefixValues
      · rw [dite_eq_left charge,dite_eq_left charge]
        by_cases zero : c = 0
        · subst zero
          rw [ite_eq_left rfl]
          exact congrFun ((X.pres _ charge).extract_snoc_zero_of_value j (unused _ charge) α) x
        · rw [ite_eq_right zero]
          exact (X.pres _ charge).extract_zero_of_value j.isLt (Fin.last j.val) (unused _ charge) (Fin.snoc α c)
            (by rw [Fin.snoc_last]; exact zero) x
      · rw [dite_eq_right charge,dite_eq_right charge]
        exact (ite_self (0 : ℂ)).symm
  · have bound := (mixedLeadNode A).isLt
    have after : (mixedLeadNode A).val < j.val := by omega
    obtain ⟨Λ,domainΛ,valueΛ⟩ := exists_leaf_on_room (k := k) (sign := sign) (j := j)
      ((X.jet X.array).coefficient sign) (X.planRoom X.array) (X.isOpen_planRoom X.array)
      (X.germ_mem_planRoom X.array) X.boxRoom_open X.germ_mem_boxRoom X.leafValue
      (fun ν => by
        obtain ⟨r,M,positive,_,ball⟩ := X.leafValue_ball_bound ν
        exact fun w hw => (ball w hw).1 w (Metric.mem_ball_self positive))
      (fun W β last named w hw => (X.coefficient_eq_leafValue X.array rfl W sign β last named hw).2) final α
    refine ⟨Λ,domainΛ.ge,fun r x hx _ => ?_⟩
    rw [valueΛ]
    exact (raw_value X X.array sign _ r x).trans (charge_parent_leaf X sign α final after
      (present_parent ((Nat.zero_le _).trans_lt after) known) unused x)
  · change (X.array sign).coeff (exponentOfCoordinates m ν) = 0
    rw [X.leaf sign ν]
    have zero : (fun t : Space n => if hν : 0 ≤ mixedLeadCharge A ν then
        (X.pres _ hν).extract m le_rfl ν (Fin.append (complexify t) (0 : ComplexSpace k)) else 0) = fun _ => 0 := by
      funext t
      by_cases charge : 0 ≤ mixedLeadCharge A ν
      · rw [dite_eq_left charge]
        exact (X.pres _ charge).extract_zero_of_value le_rfl j (unused _ charge) ν nonzero _
      · rw [dite_eq_right charge]
    rw [zero]
    unfold ordinaryGermAt
    split_ifs
    · exact Subtype.ext rfl
    · rfl

end Charge

#print axioms MixedWeightedChart.unusedFamily
#print axioms MixedChargeChart.unusedFamily

end Hilbert16.MixedLayers
