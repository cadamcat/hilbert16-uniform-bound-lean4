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
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.TransitionBeforeLead
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.PacketDesign.ProductTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedFrameBackgrounds
/-! # Exact raw seams before the leading node of a weighted chart

Earlier coordinates vanish in the formal array and the presentation
monoid. The two labels of a zero transition are represented by the same
central formula on the zero prefix and by zero on every other prefix.
Source: `04-calculus.tex:95–109,1107–1137`, `08-mixed.tex:1138–1225`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.CleanRoom Hilbert16.CleanRoom.Refinement
open scoped Topology
attribute [local instance] Classical.propDecidable
open private MixedWeightedChart.monoid_coordinate_before from
  Hilbert16.MixedLayers.Weighted.Pending.TransitionBeforeLead

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem mixed_early_label_absent (X : MixedWeightedChart word A)
    (sign : Bool) (label : PacketLabel m) (early : label.1.val ≤ X.lead.val) :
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
    have before : j < X.lead := i.isLt.trans_le early
    have valueZero : ν j = 0 := by
      rcases hν with entry | monoid
      · exact X.array_before sign ν entry j before
      · simpa only [exponentCoordinates_ofCoordinates] using MixedWeightedChart.monoid_coordinate_before X monoid j before
    have eq : ν j = label.2 i := by
      by_cases prev : i.val < last.val
      · exact congrFun readPrefix ⟨i.val, prev⟩
      · have idx : j = last := by apply Fin.ext; change i.val = last.val; omega
        have index : (⟨last.val, by omega⟩ : Fin label.1.val) = i :=
          Fin.ext (congrArg Fin.val idx).symm
        simpa only [idx, index] using readLast
    exact eq.symm.trans valueZero

private theorem mixed_early_raw (X : MixedWeightedChart word A) (sign : Bool)
    (label : PacketLabel m) (early : label.1.val ≤ X.lead.val) :
    ((X.jet X.array).toCore X.nodes_pos).raw sign label =
      if label.2 = 0 then X.centralLifted else zeroLifted (FlagLift F) (n + k) := by
  classical
  change mixedRaw X.centralLifted (supportPacketTree X.array X.monoid X.monoid_finite)
    X.prefixRaw sign label = _
  have absent := mixed_early_label_absent X sign label early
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
        have lead := X.lead.isLt
        omega
      simp only [mixedRaw, ite_eq_right root, ite_eq_right present, dite_eq_right nonterminal, ite_eq_left zero,
        MixedWeightedChart.prefixRaw, ite_eq_left early]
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

/-- Before the leading node the main seam holds on every actual pair of
representatives, including for nonzero prefixes outside the support. -/
theorem MixedWeightedChart.unused_main_beforeLead (X : MixedWeightedChart word A)
    {R : PacketRequest m n k b} {test : PacketTest F n b R}
    (E : PacketEvaluation ((X.jet X.array).toCore X.nodes_pos) test)
    (sign : Bool) (j : Fin m) (early : j < X.lead) (a : Space j.val) {z : ℂ}
    (parentDomain : z ∈ E.domain sign ⟨j.castSucc, a⟩)
    (childDomain : z ∈ E.domain sign (PacketLabel.child j a 0)) :
    UnusedSeam ((X.jet X.array).toCore X.nodes_pos).toPacketAtlas j a sign
      (test.input z) (E.lift sign j) (E.raw sign (PacketLabel.child j a 0)).lift := by
  classical
  obtain ⟨parent, _⟩ := (E.raw sign ⟨j.castSucc, a⟩).sample_representative parentDomain
  obtain ⟨child, _⟩ := (E.raw sign (PacketLabel.child j a 0)).sample_representative childDomain
  have parentEq := mixed_early_raw X sign ⟨j.castSucc, a⟩ early.le
  have childEq := mixed_early_raw X sign (PacketLabel.child j a 0) early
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
  · refine present_of_single_formula (h := X.centralLifted) ?_ ?_ (fun _ _ => rfl)
      ⟨parent.representative, parent.contains, parent.same_lift.trans (E.raw_lift sign j a)⟩ child
    · simpa [zero] using parentEq
    · simpa [sameZero, zero] using childEq
  · refine present_of_single_formula (h := zeroLifted (FlagLift F) (n + k)) ?_ ?_ (fun _ _ => rfl)
      ⟨parent.representative, parent.contains, parent.same_lift.trans (E.raw_lift sign j a)⟩ child
    · simpa only [ite_eq_right zero] using parentEq
    · simpa only [sameZero, ite_eq_right zero] using childEq

#print axioms MixedWeightedChart.unused_main_beforeLead
end Hilbert16.MixedLayers
