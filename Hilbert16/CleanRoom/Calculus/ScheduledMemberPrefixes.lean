import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.CleanRoom.Calculus.ScheduledExtraPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedLabelSets
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberItems
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.Retest.PrefixSupport
/-! # Entering prefixes of every old item at a solved member

A new transition can ask its own factors, children of these factors,
and the factors of the labels on the two sheets. Projecting each
request to an announced prefix gives a factor of that prefix, except
for the equation and zero-background factors fixed at the start.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:95–109,968–977,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)

variable {m q : ℕ}

theorem LabelExtension.child (sign : Bool) (j : Fin m) (α : Space j.castSucc.val) (a : ℝ) :
    LabelExtension (sign, ⟨j.castSucc, α⟩) (sign, PacketLabel.child j α a) := by
  refine ⟨rfl, Nat.le_succ _, ?_⟩
  change cut j.val (ofPrefix j.succ (PacketLabel.child j α a).2) = ofPrefix j.castSucc α
  rw [child_exponent, cut_add, cut_unit_ge le_rfl, add_zero]
  exact ofPrefix_cut j.castSucc α

structure OldItemsOf.AnnouncesPrefixes (O : OldItemsOf m q) : Prop where
  label : ∀ x y, LabelExtension x y → ∀ o ∈ O.label y, o.rawPrefix x.2.1.val ∈ O.label x
  use : ∀ x (w : PacketDomainUse m), LabelExtension x (w.sign, memberUseLabel w) → ∀ o ∈ O.use w, o.rawPrefix x.2.1.val ∈ O.label x
  transition : ∀ x t, LabelExtension x (signedParent t) → ∀ o ∈ O.transition t,
    o.rawPrefix x.2.1.val ∈ O.base ∨ o.rawPrefix x.2.1.val ∈ O.label x

variable {Tag : Type} {n k v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Ko}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'} {e : Fin v}

namespace MemberSetting

variable (M : MemberSetting X e) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)
  {x y : Bool × PacketLabel m} {t : TransitionRequest m} {o : OldItem m q}

theorem backPrefix (ext : LabelExtension x y) (mem : o ∈ backCover M.τb y) :
    o.rawPrefix x.2.1.val ∈ backCover M.τb x := by
  classical
  obtain ⟨l, hl, h⟩ := Finset.mem_biUnion.mp mem
  exact Finset.mem_biUnion.mpr ⟨l, hl, ((M.backItems l).choose_spec.1 x).2 y ext o h⟩

theorem labelPrefix (ext : LabelExtension x y) (mem : o ∈ (M.oldItems J).label y) :
    o.rawPrefix x.2.1.val ∈ (M.oldItems J).label x := by
  classical
  rcases Finset.mem_union.mp mem with main | back
  · exact Finset.mem_union_left _ ((M.labelItems.choose_spec.1 x).2.1 y ext o main)
  · exact Finset.mem_union_right _ (M.backPrefix ext back)

theorem keptPrefix (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)
    (ext : LabelExtension x (signedParent t)) (mem : o ∈ M.kept t) :
    o.rawPrefix x.2.1.val ∈ (M.oldItems J).label x :=
  Finset.mem_union_left _ ((M.labelItems.choose_spec.1 x).2.2 _ ⟨t, ext, o, mem, rfl⟩)

theorem zeroChildPrefix {j : Fin m} {sign : Bool} {a : ℝ} (p : ℕ) (prior : p ≤ j.val)
    (mem : o ∈ backCover M.τb (sign, PacketLabel.child j 0 a)) :
    o.rawPrefix p ∈ (M.oldItems J).base := by
  classical
  let i : Fin m := ⟨p, prior.trans_lt j.isLt⟩
  let z : Bool × PacketLabel m := (sign, ⟨i.castSucc, 0⟩)
  have ext : LabelExtension z (sign, ⟨j.castSucc, 0⟩) :=
    ⟨rfl, prior, by simp only [z, ofPrefix_zero, cut_zero]⟩
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,
    Finset.mem_image.mpr ⟨(sign, i), Finset.mem_univ _, rfl⟩, ?_⟩)
  exact M.backPrefix (ext.trans (.child sign j 0 a)) mem

theorem transitionPrefix (ext : LabelExtension x (signedParent t)) (mem : o ∈ (M.oldItems J).transition t) :
    o.rawPrefix x.2.1.val ∈ (M.oldItems J).base ∨ o.rawPrefix x.2.1.val ∈ (M.oldItems J).label x := by
  classical
  have prior : x.2.1.val ≤ t.band.val := ext.2.1
  have first : LabelExtension x (signedParent (ceilOf t)) := ext
  rcases Finset.mem_union.mp mem with left | background
  · rcases Finset.mem_union.mp left with core | main
    · rcases Finset.mem_union.mp core with kept | extra
      · exact Or.inr (M.keptPrefix J first kept)
      · rcases M.extraPrefix J (t.sign, t.band) (M.kept (ceilOf t)) prior o extra with paid | ⟨w, hw, same⟩
        · exact Or.inl paid
        · rw [same]
          exact Or.inr (M.keptPrefix J first hw)
    · obtain ⟨z, hz, included⟩ := Finset.mem_biUnion.mp main
      have toLabel : o ∈ (M.oldItems J).label z := Finset.mem_union_left _ included
      right
      rcases Finset.mem_insert.mp hz with rfl | child
      · exact M.labelPrefix J ext toLabel
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp child
        exact M.labelPrefix J (ext.trans (.child t.sign t.band t.prefixValues a)) toLabel
  · obtain ⟨z, hz, included⟩ := Finset.mem_biUnion.mp background
    rcases Finset.mem_insert.mp hz with rfl | children
    · exact Or.inr (Finset.mem_union_right _ (M.backPrefix ext included))
    · obtain ⟨l, _, child⟩ := Finset.mem_biUnion.mp children
      rcases Finset.mem_union.mp child with child | zero
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp child
        exact Or.inr (Finset.mem_union_right _
          (M.backPrefix (ext.trans (.child t.sign t.band t.prefixValues a)) included))
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp zero
        exact Or.inl (M.zeroChildPrefix J _ prior included)

theorem announcesPrefixes : (M.oldItems J).AnnouncesPrefixes where
  label _ _ ext _ mem := M.labelPrefix J ext mem
  use _ _ ext _ mem := M.labelPrefix J ext mem
  transition _ _ ext _ mem := M.transitionPrefix J ext mem

#print axioms labelPrefix
#print axioms transitionPrefix
#print axioms announcesPrefixes

end MemberSetting

end Hilbert16.CleanRoom.Series
