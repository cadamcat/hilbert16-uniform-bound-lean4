import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.TerminalAtlas.RootAdapter.Pending.StablePrefixUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.StableRawBeforeLeadingNode
/-! # The unused zero child at a nonterminal stable cut

Before the leading stable band the central passage remains the same.
After the leading band the zero extension of the prefix gives the
same extraction. Both values are read on the supplied representatives.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:1038–1051`. -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Refinement
open scoped Topology

variable {m n k M N L a : ℕ} {F : FlagSignature m k} {F' : FlagSignature M L}
  {b : Space n} {b' : Space N} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
  {K : ScalarKernel a} {S : StableSpec} {C : StableCertificate K S}
  {norm : StableFormalNormalization S}
  {B : StableLibrarySize norm} {Φ : StableComplexPassage B}
  {A : PrimitiveFlagMap (.stable S C) D} {A' : PrimitiveFlagMap (.stable S C) D'}

/-- The selected nonterminal zero child at an unused scale has the same
stable germ as its parent, with both given determinations. -/
theorem stableCore_unused_nonterminal_germ (X : StableChargeDescription Φ) (fit : B.Compatible C)
    (R : PrimitiveRetest A A') (word : List (Fin a)) (sign : Bool)
    (j : Fin M) (outside : j ∉ range R.oldNode) (nonterminal : j.val + 1 < M) (α : Space j.val)
    (absent : labelAbsent (stableTree X C A' word) sign (PacketLabel.child j α 0) ↔
      labelAbsent (stableTree X C A' word) sign ⟨j.castSucc, α⟩)
    {u v : FlagLift F'} {x : ComplexSpace (N + L)}
    (left : RepresentativeAt ((stableCore X C fit A' word).raw sign ⟨j.castSucc, α⟩) u x)
    (right : RepresentativeAt ((stableCore X C fit A' word).raw sign (PacketLabel.child j α 0)) v x) :
    UnusedSeam (stableCore X C fit A' word).toPacketAtlas j α sign x u v := by
  classical
  let parent : PacketLabel M := ⟨j.castSucc, α⟩
  let child := PacketLabel.child j α 0
  let core := stableCore X C fit A' word
  change Present id (core.raw sign parent) (core.raw sign child) u v x
  have noLead : (stableLeadNode A').val ≠ j.val := fun same =>
    outside ⟨stableLeadNode A, (stableLeading_retest R).1.symm.trans (Fin.ext same)⟩
  by_cases late : (stableLeadNode A').val < j.val
  · have parentRoot : parent.1 ≠ 0 := fun eq =>
      (Nat.zero_le (stableLeadNode A').val).trans_lt late |>.ne' (congrArg Fin.val eq)
    have childRoot : child.1 ≠ 0 := fun eq => Nat.succ_ne_zero j.val (congrArg Fin.val eq)
    have parentLast : parent.1 ≠ Fin.last M := fun eq => j.isLt.ne (congrArg Fin.val eq)
    have childLast : child.1 ≠ Fin.last M := fun eq => nonterminal.ne (congrArg Fin.val eq)
    have parentLate : ¬ parent.1.val ≤ (stableLeadNode A').val := not_le_of_gt late
    have childLate : ¬ child.1.val ≤ (stableLeadNode A').val :=
      not_le_of_gt (late.trans (Nat.lt_succ_self _))
    refine ⟨left, right, Eventually.of_forall fun y => ?_⟩
    change (core.raw sign child).value right.representative y =
      (core.raw sign parent).value left.representative y
    rw [stableCore_raw_value, stableCore_raw_value]
    unfold stableRawFun
    rw [ite_eq_right childRoot, ite_eq_right parentRoot]
    by_cases missing : labelAbsent (stableTree X C A' word) sign parent
    · rw [ite_eq_left (absent.mpr missing), ite_eq_left missing]
    · have childPresent : ¬ labelAbsent (stableTree X C A' word) sign child := fun h => missing (absent.mp h)
      rw [ite_eq_right childPresent, ite_eq_right missing, dite_eq_right childLast, dite_eq_right parentLast,
        ite_eq_right childLate, ite_eq_right parentLate]
      exact congrFun (stablePrefix_snoc_zero_of_unused X word R (stableChartData A') j outside α).2 y
  · have parentEarly : parent.1.val ≤ (stableLeadNode A').val := le_of_not_gt late
    have childEarly : child.1.val ≤ (stableLeadNode A').val := by
      change j.val + 1 ≤ (stableLeadNode A').val
      omega
    have parentRaw := stableCore_raw_before_leading X fit A' word sign parent parentEarly
    have childRaw := stableCore_raw_before_leading X fit A' word sign child childEarly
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

end Hilbert16.OneRateLayers
