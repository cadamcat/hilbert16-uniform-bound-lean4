import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledRestrictedNode
import Hilbert16.CleanRoom.Calculus.ServedTransitions
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.SourceFinite
import Hilbert16.Retest.PrefixSupport
/-! # Announcing the projected transition factors at a solved label

For each label we include the projections of all old factors of the
transitions below it, over every possible later budget. The set is
finite and is closed under passage to every earlier prefix.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:95–109,968–977,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint
open Hilbert16.Retest (FlagExponent)

variable {m q : ℕ} {kept : TransitionRequest m → Finset (OldItem m q)}

def signedParent (t : TransitionRequest m) : Bool × PacketLabel m :=
  (t.sign, ⟨t.band.castSucc, t.prefixValues⟩)

def transitionFactors (kept : TransitionRequest m → Finset (OldItem m q))
    (x : Bool × PacketLabel m) : Set (OldItem m q) :=
  {z | ∃ t, LabelExtension x (signedParent t) ∧ ∃ o ∈ kept t, z = o.rawPrefix x.2.1.val}

theorem MemberTransitionPrefixes.finite (h : MemberTransitionPrefixes kept)
    (x : Bool × PacketLabel m) : (transitionFactors kept x).Finite := by
  classical
  letI := Fintype.ofFinite (Source m q)
  let r := x.2.1.val
  have bound : ∃ E : Finset (FlagExponent m), ∀ t, LabelExtension x (signedParent t) →
      ∀ o ∈ kept t, cut r o.exponent ∈ E := by
    by_cases hr : 0 < r
    · obtain ⟨E, member⟩ := h r hr (ofPrefix x.2.1 x.2.2)
      exact ⟨E, fun t ext => member t ext.2.1 ext.2.2⟩
    · refine ⟨{0}, fun t _ o _ => Finset.mem_singleton.mpr (coordinates_ext fun j => ?_)⟩
      rw [cut_coordinates, ite_eq_right (by omega), coordinates_zero]
  obtain ⟨E, member⟩ := bound
  refine ((Finset.univ.biUnion fun s : Source m q => E.image (OldItem.raw s)).finite_toSet).subset ?_
  rintro _ ⟨t, ext, o, ho, rfl⟩
  have mem := member t ext o ho
  cases o with
  | raw s ν | transition s ν _ =>
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_image.mpr ⟨_, mem, rfl⟩⟩

theorem transitionFactors_prefix {x y : Bool × PacketLabel m}
    (xy : LabelExtension x y) {o : OldItem m q} (used : o ∈ transitionFactors kept y) :
    o.rawPrefix x.2.1.val ∈ transitionFactors kept x := by
  obtain ⟨t, yz, w, hw, rfl⟩ := used
  exact ⟨t, xy.trans yz, w, hw, w.rawPrefix_later xy.2.1⟩

variable {Tag : Type} {n k : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

theorem exists_transition_label_items (A : PacketAtlas Tag F (n + q) (Fin.append b u))
    (clean : Bool) (hA : clean = true → A.tree.array.IsPositive)
    {c : ℝ} (c0 : 0 < c) (h : MemberTransitionPrefixes kept) :
    ∃ τ : Bool × PacketLabel m → Finset (OldItem m q),
      (∀ y, coverItems (contextSymbols S) A clean hA y.1 y.2 ⊆ τ y ∧
        (∀ z, LabelExtension y z → ∀ o ∈ τ z, o.rawPrefix y.2.1.val ∈ τ y) ∧
        ∀ o ∈ transitionFactors kept y, o ∈ τ y) ∧
      ∀ (Y : Finset (Bool × PacketLabel m)) (N : ℕ), ∃ N', LabelsGrow A clean hA G c Y (Y.biUnion τ) N N' := by
  classical
  obtain ⟨τ, cover, growth⟩ := exists_label_items (G := G) A clean hA c0
  refine ⟨fun y => τ y ∪ (h.finite y).toFinset, fun y =>
    ⟨(cover y).1.trans Finset.subset_union_left, ?_, fun o mem =>
      Finset.mem_union_right _ ((h.finite y).mem_toFinset.mpr mem)⟩, fun Y N => ?_⟩
  · intro z ext o mem
    rcases Finset.mem_union.mp mem with old | step
    · exact Finset.mem_union_left _ ((cover y).2 z ext o old)
    · exact Finset.mem_union_right _ ((h.finite y).mem_toFinset.mpr
        (transitionFactors_prefix ext ((h.finite z).mem_toFinset.mp step)))
  · obtain ⟨N', grow⟩ := growth Y N
    refine ⟨N', grow.mono (Finset.biUnion_subset.mpr fun y hy => ?_) le_rfl⟩
    intro o ho
    exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_union_left _ ho⟩

#print axioms MemberTransitionPrefixes.finite
#print axioms transitionFactors_prefix
#print axioms exists_transition_label_items

end Hilbert16.CleanRoom.Series
