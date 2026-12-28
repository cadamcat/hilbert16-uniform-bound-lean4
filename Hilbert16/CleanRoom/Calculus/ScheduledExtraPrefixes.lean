import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NodePays
import Hilbert16.CleanRoom.Calculus.NodeServed
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberItems
import Hilbert16.CleanRoom.Calculus.SolvedMemberNodes
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.Retest.PrefixSupport
/-! # Entering prefixes of the extra raw factors of a solved member

A change of truncation at a signed band only introduces children of
the original transition items at that band. The equation children
are based at zero. Thus every earlier prefix is paid by a transition
parent or by the fixed equation labels.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Ko}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'} {e : Fin v}

theorem MemberSetting.extraOrigin (M : MemberSetting X e) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)
    (owner : Bool × Fin m) (T : Finset (OldItem m q)) (y : OldItem m q)
    (hy : y ∈ M.extras J owner T) :
    (∃ s ν B a, OldItem.transition s ν B ∈ T ∧ y = .raw s (ν + unit owner.2 a)) ∨
    (∃ r a, y = OldItem.raw (.equation r) (0 + unit owner.2 a)) := by
  classical
  let plan := M.nodeSource J
  have data := plan.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨σ, _, used⟩ := Finset.mem_biUnion.mp hy
  let i : MemberNode m := (σ, owner)
  rcases Finset.mem_union.mp used with extra | child
  · rcases Finset.mem_union.mp extra with base | item
    · obtain ⟨_, _, _, _, h, _⟩ := data.2.1 i y base
      exact (Finset.notMem_empty _ h).elim
    · obtain ⟨x, hx, term⟩ := Finset.mem_biUnion.mp item
      obtain ⟨s, ν, B, a, active, same⟩ := data.1 i x y term
      obtain rfl := Finset.mem_singleton.mp active
      exact Or.inl ⟨s, ν, B, a, hx, same⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp child
    obtain ⟨r, _, raw⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp raw
    exact Or.inr ⟨r, a, rfl⟩

theorem MemberSetting.extraPrefix (M : MemberSetting X e) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)
    (owner : Bool × Fin m) (T : Finset (OldItem m q)) {p : ℕ} (before : p ≤ owner.2.val)
    (y : OldItem m q) (hy : y ∈ M.extras J owner T) :
    y.rawPrefix p ∈ (M.oldItems J).base ∨ ∃ x ∈ T, y.rawPrefix p = x.rawPrefix p := by
  classical
  rcases M.extraOrigin J owner T y hy with ⟨s, ν, B, a, h, rfl⟩ | ⟨r, a, rfl⟩
  · refine Or.inr ⟨.transition s ν B, h, ?_⟩
    simp only [OldItem.rawPrefix, cut_add, cut_unit_ge before, add_zero]
  · left
    simp only [OldItem.rawPrefix, cut_add, cut_unit_ge before, cut_zero, add_zero]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)))

#print axioms MemberSetting.extraOrigin
#print axioms MemberSetting.extraPrefix

end Hilbert16.CleanRoom.Series
