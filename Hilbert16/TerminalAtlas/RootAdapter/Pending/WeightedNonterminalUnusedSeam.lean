import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestedMainRaw
import Hilbert16.CleanRoom.RetestHistories
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.TransitionEvaluation
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueSmooth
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
import Hilbert16.TerminalAtlas.RootAdapter.Pending.FlagPresentationUnusedExtraction
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SupportTreeUnusedPrefix
/-! # Exact unused seams inside a weighted extraction regime

A zero insertion at an unused coordinate keeps the charge and the
chosen presentation. The matching Taylor extractions are equal on
the actual parent and child representatives.
Source: `04-calculus.tex:95–109,245–268,1107–1137`, `08-mixed.tex:1138–1225`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.Refinement
open scoped Topology
open private MixedWeightedChart.raw_value from Hilbert16.MixedLayers.Weighted.Pending.TransitionEvaluation

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem weighted_rawFun_zero_child (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (sign : Bool) (j : Fin m) (a : Space j.val)
    (afterLead : X.lead < j) (nonterminalChild : j.val + 1 < m)
    (sameLimit : j.val + 1 < X.binLimit ↔ j.val < X.binLimit)
    (sameStage : bandStage X.binNode (j.val + 1) = bandStage X.binNode j.val)
    (supportUnused : ∀ ν : Space m,
      exponentOfCoordinates m ν ∈ Function.support (array sign).coeff ∪ X.monoid → ν j = 0)
    (exponentUnused : ∀ ν (hν : 0 ≤ ν) t, (X.basePres ν hν).exponent t j = 0) :
    X.rawFun array sign (PacketLabel.child j a 0) = X.rawFun array sign ⟨j.castSucc, a⟩ := by
  classical
  let parent : PacketLabel m := ⟨j.castSucc, a⟩
  let child := PacketLabel.child j a 0
  have lead_lt : X.lead.val < j.val := afterLead
  have jPositive : 0 < j.val := (Nat.zero_le X.lead.val).trans_lt lead_lt
  have parent_root : parent.1 ≠ 0 := by
    intro eq
    exact (Nat.ne_of_gt jPositive) (congrArg Fin.val eq)
  have child_root : child.1 ≠ 0 := by
    intro eq
    have := congrArg Fin.val eq
    change j.val + 1 = 0 at this
    omega
  have parent_terminal : parent.1 ≠ Fin.last m := fun eq => j.isLt.ne (congrArg Fin.val eq)
  have child_terminal : child.1 ≠ Fin.last m := fun eq => nonterminalChild.ne (congrArg Fin.val eq)
  have bothAbsent : labelAbsent (X.jet array).tree sign child ↔ labelAbsent (X.jet array).tree sign parent :=
    supportTree_unused_zero_child array X.monoid X.monoid_finite sign j jPositive a supportUnused
  have parentLead : ¬ parent.1.val ≤ X.lead.val := Nat.not_le_of_lt afterLead
  have childLead : ¬ child.1.val ≤ X.lead.val := Nat.not_le_of_lt (lead_lt.trans (Nat.lt_succ_self _))
  have sameCharge : X.charge child.2 = X.charge parent.2 := by
    have parentDepth : X.lead.val < j.val := afterLead
    have childDepth : X.lead.val < j.val + 1 := parentDepth.trans (Nat.lt_succ_self _)
    change weightedCharge X.lead X.leadCoeff (Fin.snoc a 0) = weightedCharge X.lead X.leadCoeff a
    have index : (⟨X.lead.val, childDepth⟩ : Fin (j.val + 1)) = (⟨X.lead.val, parentDepth⟩ : Fin j.val).castSucc := rfl
    simp only [weightedCharge, dite_eq_left childDepth, dite_eq_left parentDepth, index, Fin.snoc_castSucc]
  change X.rawFun array sign child = X.rawFun array sign parent
  by_cases absent : labelAbsent (X.jet array).tree sign parent
  · simp only [MixedWeightedChart.rawFun, ite_eq_right child_root, ite_eq_right parent_root,
      ite_eq_left absent, ite_eq_left (bothAbsent.mpr absent)]
  · have childPresent := fun h => absent (bothAbsent.mp h)
    simp only [MixedWeightedChart.rawFun, ite_eq_right child_root, ite_eq_right parent_root,
      ite_eq_right absent, ite_eq_right childPresent, dite_eq_right child_terminal, dite_eq_right parent_terminal,
      ite_eq_right parentLead, ite_eq_right childLead, sameCharge]
    by_cases nonnegative : 0 ≤ X.charge parent.2
    · have hExtract (stage : Bool) (bin : ℤ) :=
        ((X.rawPres _ nonnegative stage bin).extract_snoc_zero_of_unused j
          (fun t => exponentUnused _ nonnegative t) a).2
      simp only [dite_eq_left nonnegative]
      by_cases weighted : parent.1.val < X.binLimit
      · have childWeighted : child.1.val < X.binLimit := sameLimit.mpr weighted
        have stage : bandStage X.binNode child.1.val = bandStage X.binNode parent.1.val := sameStage
        simp only [ite_eq_left childWeighted, ite_eq_left weighted, stage]
        unfold MixedWeightedChart.weightedValue
        funext x
        apply congrArg finsum
        funext bin
        simp only [sameCharge]
        exact congrArg (fun y : ℂ => (X.weight bin x : ℂ) * y)
          (congrFun (hExtract (bandStage X.binNode j.val) bin) x)
      · have childFinal : ¬ child.1.val < X.binLimit := fun h => weighted (sameLimit.mp h)
        have bin : X.finalBin child.2 = X.finalBin parent.2 :=
          X.finalBin_snoc j.val a 0 (Nat.le_of_not_gt weighted)
        rw [ite_eq_right childFinal, ite_eq_right weighted, bin]
        exact hExtract true (X.finalBin a)
    · simp only [dite_eq_right nonnegative]

/-- An unused coordinate inside one nonterminal extraction regime
supplies the main seam at every actually evaluated parent and child. -/
theorem MixedWeightedChart.unused_main_in_extraction_regime (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} {test : PacketTest F n b R}
    (E : PacketEvaluation ((X.jet array).toCore X.nodes_pos) test)
    (sign : Bool) (j : Fin m) (a : Space j.val)
    (afterLead : X.lead < j) (nonterminalChild : j.val + 1 < m)
    (sameLimit : j.val + 1 < X.binLimit ↔ j.val < X.binLimit)
    (sameStage : bandStage X.binNode (j.val + 1) = bandStage X.binNode j.val)
    (supportUnused : ∀ ν : Space m,
      exponentOfCoordinates m ν ∈ Function.support (array sign).coeff ∪ X.monoid → ν j = 0)
    (exponentUnused : ∀ ν (hν : 0 ≤ ν) t, (X.basePres ν hν).exponent t j = 0)
    {z : ℂ} (parentDomain : z ∈ E.domain sign ⟨j.castSucc, a⟩)
    (childDomain : z ∈ E.domain sign (PacketLabel.child j a 0)) :
    UnusedSeam ((X.jet array).toCore X.nodes_pos).toPacketAtlas j a sign
      (test.input z) (E.lift sign j) (E.raw sign (PacketLabel.child j a 0)).lift := by
  let core := (X.jet array).toCore X.nodes_pos
  let parent : PacketLabel m := ⟨j.castSucc, a⟩
  let child := PacketLabel.child j a 0
  obtain ⟨left, _⟩ := (E.raw sign parent).sample_representative parentDomain
  obtain ⟨right, _⟩ := (E.raw sign child).sample_representative childDomain
  refine ⟨⟨left.representative, left.contains, left.same_lift.trans (E.raw_lift sign j a)⟩, right, ?_⟩
  have rawEq := weighted_rawFun_zero_child X array sign j a afterLead nonterminalChild sameLimit sameStage
    supportUnused exponentUnused
  filter_upwards [((core.raw sign parent).domain_open left.representative).eventually_mem left.contains,
    ((core.raw sign child).domain_open right.representative).eventually_mem right.contains] with x hx hy
  exact (MixedWeightedChart.raw_value X array sign child _ x hy).trans
    ((congrFun rawEq x).trans (MixedWeightedChart.raw_value X array sign parent _ x hx).symm)

#print axioms MixedWeightedChart.unused_main_in_extraction_regime

end Hilbert16.MixedLayers
