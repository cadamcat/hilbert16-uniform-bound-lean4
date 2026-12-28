import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierFactors
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierPayments
import Hilbert16.CleanRoom.Calculus.ScheduledNestedCuts
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledParentReservations
import Hilbert16.CleanRoom.Calculus.ScheduledRawAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.Retest.PrefixSupport
/-! # The announced prefix of each old transition and each later label

Main and equation transitions come from an item at the signed band
of their own transition. Its projection is in the reserve at the
entering depth. The unit transitions are already present at the
start. The same projection proves the corresponding fact for labels.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:95–109,141–158,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {symbols : OwningDerivativeSymbols S.context} {C : PacketCore Tag F (n + q) (Fin.append b u)}
  {clean : Bool} {e x ctx : Fin v} {equation : Fin q → Fin v}
  {symbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m}
  {β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ}
  {T T₀ T₁ : Finset (OldItem m q)} {r : ℕ} {bands : List (Bool × Fin m)}
  {N : ℕ} {c : Space N} {Q : PacketRequest m N k c}

def ListedPrefix (Q : PacketRequest m N k c) (r : ℕ) (y : Bool × PacketLabel m) : Prop :=
  ∃ z ∈ Q.labels, z.2.1.val = r ∧ LabelExtension z y

theorem ListedPrefix.same {y : Bool × PacketLabel m} (h : ListedPrefix Q r y)
    (eq : y.2.1.val = r) : y ∈ Q.labels := by
  obtain ⟨⟨sign, p, a⟩, mem, depth, ext⟩ := h
  obtain ⟨s, d, b⟩ := y
  have same : p = d := Fin.ext (depth.trans eq.symm)
  subst d
  have signEq : sign = s := ext.1
  subst s
  have vals : cut p.val (ofPrefix p b) = ofPrefix p a := ext.2.2
  rw [ofPrefix_cut] at vals
  have ab := congrArg (prefixOf p) vals
  rw [prefixOf_ofPrefix, prefixOf_ofPrefix] at ab
  subst b
  exact mem

theorem origin_sourceTransition {src : Source m q} {t : TransitionRequest m}
    (mem : t ∈ sourceTransitions β T src bands) :
    ∃ ν B, OldItem.transition src ν B ∈ T ∧ t.prefixValues = prefixOf t.band.castSucc ν := by
  classical
  obtain ⟨o, ho, active⟩ := List.mem_flatMap.mp mem
  cases o with
  | raw => exact (List.not_mem_nil active).elim
  | transition s ν B =>
    simp only at active
    split_ifs at active with same
    · subst s
      obtain ⟨y, _, member⟩ := List.mem_flatMap.mp active
      obtain ⟨σ, _, rfl⟩ := List.mem_map.mp member
      exact ⟨ν, B, Finset.mem_toList.mp ho, rfl⟩
    · exact (List.not_mem_nil active).elim

namespace ReservedFactors

variable (R : ReservedFactors symbols C clean e equation ctx symbolSet β x Q r T₀ T₁)
  (h : ProjectsInto T r T₀ T₁)

include R in
theorem projected {src : Source m q} {ν : FlagExponent m} (sign : Bool) (j : Fin m) (le : r ≤ j.val)
    (active : (x = e ∧ src = .main) ∨ ∃ i, equation i = x ∧ src = .equation i)
    (mem : OldItem.raw src (cut r ν) ∈ T₀ ∨ OldItem.raw src (cut r ν) ∈ T₁) :
    ListedPrefix Q r (sign, ⟨j.castSucc, prefixOf j.castSucc ν⟩) := by
  let i : Fin m := ⟨r, le.trans_lt j.isLt⟩
  let y : Bool × PacketLabel m := (sign, ⟨i.castSucc, prefixOf i.castSucc ν⟩)
  have pay {T : Finset (OldItem m q)} {depth : Set ℕ} (depthOK : r ∈ depth)
      (raw : OldItem.raw src (cut r ν) ∈ T) : y ∈ parentLabels T depth e equation x := by
    refine mem_parentLabels_iff.mpr ⟨depthOK, ?_⟩
    have lab := mem_factorLabels_of_projected raw sign i le_rfl
    rcases active with ⟨same, rfl⟩ | ⟨a, same, rfl⟩
    · exact Or.inl ⟨same, lab⟩
    · exact Or.inr ⟨a, same, lab⟩
  refine ⟨y, ?_, rfl, rfl, le, ?_⟩
  · rcases mem with base | parent
    · exact R.base.labels (Finset.mem_union_right _ (pay (mem_univ _) base))
    · exact R.parent.labels (Finset.mem_union_right _ (pay (mem_singleton _) parent))
  · change cut r (ofPrefix j.castSucc (prefixOf j.castSucc ν)) =
      ofPrefix i.castSucc (prefixOf i.castSucc ν)
    rw [ofPrefix_prefixOf, ofPrefix_prefixOf, cut_of_later (show r ≤ j.castSucc.val from le)]
    rfl

include R h in
theorem of_factor {src : Source m q} (active : (x = e ∧ src = .main) ∨ ∃ i, equation i = x ∧ src = .equation i)
    {y : Bool × PacketLabel m} (mem : y ∈ factorLabels T src) (le : r ≤ y.2.1.val) :
    ListedPrefix Q r y := by
  obtain ⟨ν, raw, sign, j, rfl⟩ := mem_factorLabels_iff.mp mem
  exact R.projected sign j le active (h _ raw)

include R h in
theorem of_source {src : Source m q} (active : (x = e ∧ src = .main) ∨ ∃ i, equation i = x ∧ src = .equation i)
    {t : TransitionRequest m} (mem : t ∈ sourceTransitions β T src bands) (le : r ≤ t.band.val) :
    ListedPrefix Q r (signedParent t) := by
  obtain ⟨ν, B, raw, eq⟩ := origin_sourceTransition mem
  unfold signedParent
  rw [eq]
  exact R.projected t.sign t.band le active (h _ raw)

local notation "old" => oldItemSet symbols C clean e equation ctx symbolSet β

include R h

theorem transitions (tails : x = ctx → ∀ t ∈ (symbolSet T bands).transitions,
    t ∉ Q.transitions → r ≤ t.band.val → ListedPrefix Q r (signedParent t))
    (t : TransitionRequest m) (mem : t ∈ (old T bands x).transitions)
    (fresh : t ∉ Q.transitions) (le : r ≤ t.band.val) : ListedPrefix Q r (signedParent t) := by
  classical
  rcases List.mem_append.mp mem with direct | symbol
  · rcases List.mem_append.mp direct with main | eq
    · split_ifs at main with same
      · exact R.of_source h (Or.inl ⟨same, rfl⟩) main le
      · exact (List.not_mem_nil main).elim
    · obtain ⟨i, hi, used⟩ := List.mem_flatMap.mp eq
      have same : equation i = x := of_decide_eq_true (List.mem_filter.mp hi).2
      rcases List.mem_append.mp used with step | unit
      · exact R.of_source h (Or.inr ⟨i, same, rfl⟩) step le
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp unit
        exact (fresh (R.base.of_parents.transitions _ (transitions_equation_of_eq
          symbols C clean e equation ctx symbolSet β same _
          (List.mem_append_right _ (List.mem_map.mpr ⟨y, mem_allBands y, rfl⟩))))).elim
  · split_ifs at symbol with same
    · exact tails same t symbol fresh le
    · exact (List.not_mem_nil symbol).elim

theorem laterLabels (tails : x = ctx → ∀ y ∈ (symbolSet T bands).labels,
    y ∉ Q.labels → r < y.2.1.val → ListedPrefix Q r y)
    (y : Bool × PacketLabel m) (mem : y ∈ (old T bands x).labels)
    (fresh : y ∉ Q.labels) (le : r < y.2.1.val) : ListedPrefix Q r y := by
  classical
  rcases Finset.mem_union.mp mem with direct | symbol
  · rcases Finset.mem_union.mp direct with main | eq
    · split_ifs at main with same
      · exact R.of_factor h (Or.inl ⟨same, rfl⟩) (itemLabels_subset_factorLabels main) le.le
      · exact (Finset.notMem_empty _ main).elim
    · obtain ⟨i, hi, used⟩ := Finset.mem_biUnion.mp eq
      obtain ⟨σ, _, used⟩ := Finset.mem_biUnion.mp used
      exact R.of_factor h (Or.inr ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)
        (itemLabels_subset_factorLabels used) le.le
  · split_ifs at symbol with same
    · exact tails same y symbol fresh le
    · exact (Finset.notMem_empty _ symbol).elim

theorem addedLabels {depth : Set ℕ} (y : Bool × PacketLabel m) (mem : y ∈ parentLabels T depth e equation x)
    (le : r < y.2.1.val) : ListedPrefix Q r y := by
  rcases (mem_parentLabels_iff.mp mem).2 with ⟨same, main⟩ | ⟨i, same, eq⟩
  · exact R.of_factor h (Or.inl ⟨same, rfl⟩) main le.le
  · exact R.of_factor h (Or.inr ⟨i, same, rfl⟩) eq le.le

#print axioms transitions
#print axioms laterLabels
#print axioms addedLabels

end ReservedFactors

end Hilbert16.CleanRoom.Series
