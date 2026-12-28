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
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Tools.LiftedMemberLayout
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.ReplayedCutMember
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.Retest.PrefixSupport
/-! # The structural parts of the regularity of a replayed member

A member which replays a block without restrictions, one change for each
change, and then selects and cuts, has no restriction, and it has as many
promotions as the block: the replay pairs promotions with promotions and the
final selection and cut are not promotions.
Source: `05-elimination.tex:100–118,233–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

theorem Change.cast_eq_restrict_iff {m k m' k' : ℕ} (hm : m = m') (hk : k = k') (c : Change m k) (l : ℕ) :
    Change.cast hm hk c = .restrict l ↔ c = .restrict l := by
  subst hm
  subst hk
  rfl

theorem Change.isPromotion_cast {m k m' k' : ℕ} (hm : m = m') (hk : k = k') (c : Change m k) :
    (Change.cast hm hk c).isPromotion = c.isPromotion := by
  subst hm
  subst hk
  rfl

namespace Segment

variable {X J K E : Endpoint source}

/-- A replay without restrictions followed by a selection and a cut has no
restriction. -/
theorem replayed_cut_noRestriction {I V : Endpoint source} {B : Segment X I V} {C : Segment X J K}
    {S : Segment V K E} {f : Fin I.k ↪o Fin J.k} {e : ℕ}
    (pairs : List.Forall₂ (LiftedReplay source e f) B.changes C.changes)
    (none : ∀ c ∈ B.changes, ∀ i ∈ c.instructions, ∀ l, i ≠ .restrict l)
    {O : Set (Space K.n)} {F : Set (Space K.k)} (changes : S.changes = [.select, .narrow O F]) :
    (C.extend S.suffix).noRestriction := by
  intro l mem
  rw [Segment.extend_changes] at mem
  rcases List.mem_append.mp mem with left | right
  · exact LiftedReplay.noRestriction pairs none l left
  · obtain ⟨c,hc,eq⟩ := List.mem_map.mp right
    rw [Change.cast_eq_restrict_iff] at eq
    subst eq
    change Change.restrict l ∈ S.changes at hc
    rw [changes] at hc
    simp at hc

/-- A replay followed by a selection and a cut has as many promotions as the
replayed block. -/
theorem replayed_cut_promotions {I V : Endpoint source} {B : Segment X I V} {C : Segment X J K}
    {S : Segment V K E} {f : Fin I.k ↪o Fin J.k} {e : ℕ}
    (pairs : List.Forall₂ (LiftedReplay source e f) B.changes C.changes)
    {O : Set (Space K.n)} {F : Set (Space K.k)} (changes : S.changes = [.select, .narrow O F]) :
    (B.changes.filter Change.isPromotion).length =
      ((C.extend S.suffix).changes.filter Change.isPromotion).length := by
  rw [LiftedReplay.promotion_count pairs,Segment.extend_changes,List.filter_append,
    List.length_append]
  have tail : (S.suffix.changes.map (Change.cast C.sameFlag.symm C.sameFree.symm)).filter Change.isPromotion = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    obtain ⟨c',hc',rfl⟩ := List.mem_map.mp hc
    rw [Change.isPromotion_cast]
    change c' ∈ S.changes at hc'
    rw [changes] at hc'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc'
    rcases hc' with rfl | rfl <;> simp [Change.isPromotion]
  rw [tail,List.length_nil,Nat.add_zero]

end Segment

/-- The regularity of a layout from its parts and an inverse Jacobian bound. -/
theorem Layout.regular_of_pieces {X I E : Endpoint source} {C : Segment X I E} {e r : ℕ} (M : Layout C e r)
    (hits : C.Hits) (whole : C.noRestriction)
    (valid : ∀ j c, C.changes[j]? = some c → C.validChange j c)
    (count : r = (C.changes.filter Change.isPromotion).length)
    {η : ℕ → ℝ} {loss : ℕ} (jac : M.JacobianBound id M.anchor η loss) : M.Regular := by
  refine ⟨hits,whole,valid,count.trans (congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl))),?_⟩
  obtain ⟨_,_,h⟩ := jac
  exact h.mono fun _ c => c.1

/-- The input added by a passive comparison with one more ordinary input is
exactly the input outside its positions. -/
theorem Retention.added_iff_not_position {I J : Endpoint source} (p : Retention I J) (pass : p.Passive)
    (hJ : J.n = I.n + 1) (hJk : J.k = I.k) (ex : Fin 1 ↪ Fin (J.n + J.k)) (hex : ∀ i, (ex i).val = 0) :
    ∀ j, j ∈ range ex ↔ j ∉ range p.position := by
  have zero : (Fin.castAdd J.k ⟨0, by omega⟩ : Fin (J.n + J.k)) ∉ range p.position := pass.zero_not_mem hJ
  obtain ⟨c,hc,only⟩ := exists_missing_of_size p.positionEmbedding (by omega : J.n + J.k = (I.n + I.k) + 1)
    (Fintype.card_fin _)
  have same : (Fin.castAdd J.k ⟨0, by omega⟩ : Fin (J.n + J.k)) = c := only _ zero
  intro j
  constructor
  · rintro ⟨i,rfl⟩
    have eq : ex i = Fin.castAdd J.k ⟨0, by omega⟩ := Fin.ext (by rw [hex i]; rfl)
    rw [eq]
    exact zero
  · intro hj
    have eq : j = c := only j hj
    refine ⟨0,Fin.ext ?_⟩
    rw [hex 0,eq,← same]
    rfl

#print axioms Layout.regular_of_pieces
#print axioms Retention.added_iff_not_position
#print axioms Segment.replayed_cut_noRestriction
#print axioms Segment.replayed_cut_promotions

end Hilbert16.CleanRoom
