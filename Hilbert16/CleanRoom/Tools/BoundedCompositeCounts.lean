import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.BoundedPlainVisibleComposition
import Hilbert16.CleanRoom.Tools.ClosedReaders
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.CompositeMemberCounts
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.ReplayedAdmission
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.Retest.PrefixSupport
/-! # The counts of the composite block

A replayed list has as many shaped changes and as many promotions as the old
one. So the start of the composite block, the fixed prefix replayed on the lift
and both replayed on the smaller block, holds a shaped change when the prefix
does. Its added inputs are those the lift adds, one for each promotion of the
lift, and those the smaller block adds: the references of the composite block
are the promotions of its start replay and the references of the smaller block.
Source: `05-elimination.tex:84–98,627–635,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- An embedding onto the complement of the range of an injective map counts
the difference of the sizes. -/
theorem card_eq_sub_of_compl {M N r : ℕ} {f : Fin M → Fin N} (inj : Function.Injective f)
    (g : Fin r ↪ Fin N) (h : ∀ j, j ∈ range g ↔ j ∉ range f) : r = N - M := by
  classical
  have e₁ : Fintype.card {j // j ∈ range g} = r :=
    (Fintype.card_congr (Equiv.ofInjective g g.injective)).symm.trans (Fintype.card_fin r)
  have e₂ : Fintype.card {j // j ∈ range f} = M :=
    (Fintype.card_congr (Equiv.ofInjective f inj)).symm.trans (Fintype.card_fin M)
  have e₃ : Fintype.card {j // j ∈ range g} = Fintype.card {j // ¬ j ∈ range f} :=
    Fintype.card_congr (Equiv.subtypeEquivRight h)
  have e₄ := Fintype.card_subtype_compl (fun j : Fin N => j ∈ range f)
  rw [Fintype.card_fin] at e₄
  omega

/-- A replayed list has as many shaped changes as the old one. -/
theorem Retention.PairedPaths.shape_length_lifted {e m₀ k₀ M₀ K₀ : ℕ} {f : Fin k₀ ↪o Fin K₀}
    {cs : List (Change m₀ k₀)} {ds : List (Change M₀ K₀)}
    (rp : Retention.PairedPaths (LiftedReplay source e f) Change.Quiet cs ds) :
    (cs.filterMap Change.shape).length = (ds.filterMap Change.shape).length := by
  induction rp with
  | nil => rfl
  | @pair c d cs ds r _ ih =>
    have iso := r.1.2.1
    cases hc : c.shape <;> cases hd : d.shape <;> rw [hc, hd] at iso <;>
      simp only [List.filterMap_cons, hc, hd, List.length_cons, ih] <;> simp at iso
  | @quiet d cs ds q _ ih =>
    rw [List.filterMap_cons, Change.shape_of_quiet q]
    exact ih

/-- The start of the composite block holds a shaped change when the fixed
prefix does. -/
theorem bounded_composite_active {X W' X' U' D J I' V' : Endpoint source}
    {C : Segment X X W'} {VV : Segment W' U' D} {q₁ : Retention X X'} {R₁ : Segment X X' U'}
    {B : Segment D I' V'} {q₂ : Retention X' J} {R₂ : Segment X J I'}
    (active : 0 < C.shape.length)
    (rep₁ : VV.retention.ReplayedBy VV.clock q₁ C R₁)
    (rep₂ : B.retention.ReplayedBy B.clock q₂ (R₁.extend VV.suffix) R₂) :
    0 < R₂.shape.length := by
  have h₁ : C.shape.length = R₁.shape.length := rep₁.pairs.shape_length_lifted
  have h₂ : (R₁.extend VV.suffix).shape.length = R₂.shape.length := rep₂.pairs.shape_length_lifted
  have le : R₁.shape.length ≤ (R₁.extend VV.suffix).shape.length := by
    unfold Segment.shape
    rw [Segment.extend_changes, List.filterMap_append, List.length_append]
    exact Nat.le_add_right _ _
  omega

/-- The references of the composite block are the promotions of its start
replay and the references of the smaller block. -/
theorem bounded_composite_count {X W' X' U' D J I' V' : Endpoint source}
    {C : Segment X X W'} (noPromC : C.promotionCount = 0)
    {VV : Segment W' U' D} {q : ℕ} (M : Layout VV 0 q) (regM : M.Regular)
    {q₁ : Retention X X'} {R₁ : Segment X X' U'} (ins₁ : VV.retention.sameInsertion q₁)
    (rep₁ : VV.retention.ReplayedBy VV.clock q₁ C R₁)
    {B : Segment D I' V'} {q₂ : Retention X' J} {R₂ : Segment X J I'} (ins₂ : B.retention.sameInsertion q₂)
    (rep₂ : B.retention.ReplayedBy B.clock q₂ (R₁.extend VV.suffix) R₂)
    {r r' : ℕ} (refs : Fin r ↪ Fin (J.n + J.k)) (hrefs : ∀ j, j ∈ range refs ↔ j ∉ range R₂.retention.position)
    (refsD : Fin r' ↪ Fin (I'.n + I'.k)) (refsB : ∀ c, c ∈ range refsD ↔ c ∉ range B.retention.position) :
    r = (R₂.changes.filter Change.isPromotion).length + r' := by
  have hr := card_eq_sub_of_compl R₂.retention.position_injective refs hrefs
  have hr' := card_eq_sub_of_compl B.retention.position_injective refsD refsB
  have hq : q = (U'.n + U'.k) - (W'.n + W'.k) := by
    refine card_eq_sub_of_compl VV.retention.position_injective M.records fun l => ?_
    have h := M.added l
    have none : l ∉ range M.exogenous := fun ⟨j, _⟩ => j.elim0
    constructor
    · intro hl
      exact h.mp (Or.inl hl)
    · intro hl
      rcases h.mpr hl with h' | h'
      · exact h'
      · exact absurd h' none
  have hpromV : q = VV.promotionCount :=
    regM.2.2.2.1.trans (congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl)))
  have hR₂ : R₂.promotionCount = (R₁.extend VV.suffix).promotionCount :=
    Segment.promotionCount_of_paired _ _ rep₂.pairs
  have hext : (R₁.extend VV.suffix).promotionCount = R₁.promotionCount + VV.suffix.promotionCount :=
    Segment.extend_promotion_count R₁ VV.suffix
  have hsuf : VV.suffix.promotionCount = VV.promotionCount := rfl
  have hR₁ : R₁.promotionCount = C.promotionCount := Segment.promotionCount_of_paired _ _ rep₁.pairs
  have hfil : (R₂.changes.filter Change.isPromotion).length = R₂.promotionCount :=
    congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl))
  have cnt₂ : J.n - X'.n = I'.n - D.n := ins₂.2.2.2
  have cnt₁ : X'.n - X.n = U'.n - W'.n := ins₁.2.2.2
  have kC : X.k = W'.k := C.sameFree
  have kR₁ : X'.k = U'.k := R₁.sameFree
  have kV : U'.k = D.k := VV.sameFree
  have kR₂ : J.k = I'.k := R₂.sameFree
  have n₁ : X.n ≤ X'.n := by simpa using Fintype.card_le_of_embedding q₁.ordinary
  have n₂ : X'.n ≤ J.n := by simpa using Fintype.card_le_of_embedding q₂.ordinary
  have nV : W'.n ≤ U'.n := by simpa using Fintype.card_le_of_embedding VV.retention.ordinary
  have nB : D.n ≤ I'.n := by simpa using Fintype.card_le_of_embedding B.retention.ordinary
  have kV' : W'.k ≤ U'.k := by simpa using Fintype.card_le_of_embedding VV.retention.free.toEmbedding
  have kB : D.k ≤ I'.k := by simpa using Fintype.card_le_of_embedding B.retention.free.toEmbedding
  rw [hfil, hR₂, hext, hsuf, hR₁, noPromC, ← hpromV]
  omega

#print axioms card_eq_sub_of_compl
#print axioms Retention.PairedPaths.shape_length_lifted
#print axioms bounded_composite_active
#print axioms bounded_composite_count

end Hilbert16.CleanRoom
