import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.LayerTransitionDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerRawValue
import Hilbert16.Retest.FormalArray
import Hilbert16.TerminalAtlas.RootAdapter.Pending.LayerPrefixUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.LayerRawBeforeLeadingNode
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedOneRateLeading
/-! # The unused zero child at a nonterminal layer cut

Before the leading layer band the central passage remains the same.
After the leading band the zero extension of the prefix gives the
same extraction. Both values are read on the supplied representatives.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:1038–1051`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Refinement
open scoped Topology

variable {m n k M N L a : ℕ} {F : FlagSignature m k} {F' : FlagSignature M L}
  {b : Space n} {b' : Space N} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
  {K : ScalarKernel a} {S : LayerSpec} {C : LayerCertificate K S}
  {rect : LayerRectification S} {norm : LayerFormalNormalization rect}
  {B : LayerLibrarySize norm} {Φ : LayerComplexPassage B}
  {A : PrimitiveFlagMap (.layer S C) D} {A' : PrimitiveFlagMap (.layer S C) D'}

/-- The selected nonterminal zero child at an unused scale has the same
layer germ as its parent, with both given determinations. -/
theorem layerCore_unused_nonterminal_germ (X : LayerChargeDescription Φ) (fit : B.Compatible C)
    (R : PrimitiveRetest A A') (word : List (Fin a)) (sign : Bool)
    (j : Fin M) (outside : j ∉ range R.oldNode) (nonterminal : j.val + 1 < M) (α : Space j.val)
    (absent : labelAbsent (layerTree X C A' word) sign (PacketLabel.child j α 0) ↔
      labelAbsent (layerTree X C A' word) sign ⟨j.castSucc, α⟩)
    {u v : FlagLift F'} {x : ComplexSpace (N + L)}
    (left : RepresentativeAt ((layerCore X C fit A' word).raw sign ⟨j.castSucc, α⟩) u x)
    (right : RepresentativeAt ((layerCore X C fit A' word).raw sign (PacketLabel.child j α 0)) v x) :
    UnusedSeam (layerCore X C fit A' word).toPacketAtlas j α sign x u v := by
  classical
  let parent : PacketLabel M := ⟨j.castSucc, α⟩
  let child := PacketLabel.child j α 0
  let core := layerCore X C fit A' word
  change Present id (core.raw sign parent) (core.raw sign child) u v x
  have noLead : (layerLeadNode A').val ≠ j.val := fun same =>
    outside ⟨layerLeadNode A, (layerLeading_retest R).1.symm.trans (Fin.ext same)⟩
  by_cases late : (layerLeadNode A').val < j.val
  · have parentRoot : parent.1 ≠ 0 := fun eq =>
      (Nat.zero_le (layerLeadNode A').val).trans_lt late |>.ne' (congrArg Fin.val eq)
    have childRoot : child.1 ≠ 0 := fun eq => Nat.succ_ne_zero j.val (congrArg Fin.val eq)
    have parentLast : parent.1 ≠ Fin.last M := fun eq => j.isLt.ne (congrArg Fin.val eq)
    have childLast : child.1 ≠ Fin.last M := fun eq => nonterminal.ne (congrArg Fin.val eq)
    have parentLate : ¬ parent.1.val ≤ (layerLeadNode A').val := not_le_of_gt late
    have childLate : ¬ child.1.val ≤ (layerLeadNode A').val :=
      not_le_of_gt (late.trans (Nat.lt_succ_self _))
    refine ⟨left, right, Eventually.of_forall fun y => ?_⟩
    change (core.raw sign child).value right.representative y =
      (core.raw sign parent).value left.representative y
    rw [layerCore_raw_value, layerCore_raw_value]
    unfold layerRawFun
    rw [ite_eq_right childRoot, ite_eq_right parentRoot]
    by_cases missing : labelAbsent (layerTree X C A' word) sign parent
    · rw [ite_eq_left (absent.mpr missing), ite_eq_left missing]
    · have childPresent : ¬ labelAbsent (layerTree X C A' word) sign child := fun h => missing (absent.mp h)
      rw [ite_eq_right childPresent, ite_eq_right missing, dite_eq_right childLast, dite_eq_right parentLast,
        ite_eq_right childLate, ite_eq_right parentLate]
      exact congrFun (layerPrefix_snoc_zero_of_unused X word R (layerChartData A') j outside α).2 y
  · have parentEarly : parent.1.val ≤ (layerLeadNode A').val := le_of_not_gt late
    have childEarly : child.1.val ≤ (layerLeadNode A').val := by
      change j.val + 1 ≤ (layerLeadNode A').val
      omega
    have parentRaw := layerCore_raw_before_leading X fit A' word sign parent parentEarly
    have childRaw := layerCore_raw_before_leading X fit A' word sign child childEarly
    have zero : child.2 = 0 ↔ parent.2 = 0 := by
      change (Fin.snoc α 0 : Space (j.val + 1)) = 0 ↔ α = 0
      constructor
      · intro same
        funext i
        simpa only [Fin.snoc_castSucc, Pi.zero_apply] using congrFun same i.castSucc
      · intro same
        subst α
        funext i
        induction i using Fin.lastCases with
        | last => simp only [Fin.snoc_last, Pi.zero_apply]
        | cast i => simp only [Fin.snoc_castSucc, Pi.zero_apply]
    rw [parentRaw] at left ⊢
    rw [childRaw] at right ⊢
    by_cases empty : parent.2 = 0
    · simp only [ite_eq_left empty, ite_eq_left (zero.mpr empty)] at left right ⊢
      exact ⟨left, right, Eventually.of_forall fun _ => rfl⟩
    · have nonempty : child.2 ≠ 0 := fun h => empty (zero.mp h)
      simp only [ite_eq_right empty, ite_eq_right nonempty] at left right ⊢
      exact ⟨left, right, Eventually.of_forall fun _ => rfl⟩

#print axioms layerCore_unused_nonterminal_germ

end Hilbert16.OneRateLayers
