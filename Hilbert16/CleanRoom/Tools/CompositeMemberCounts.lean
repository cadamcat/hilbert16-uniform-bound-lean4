import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.BoundedCompositeReplay
import Hilbert16.CleanRoom.Tools.CompositeMemberValid
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.TraceBlockLift
import Hilbert16.Retest.PrefixSupport
/-! # Sections and promotions of a member read after a replayed continuation

A raised replay keeps the operations of every change, so it replays a change
other than a section by a change other than a section, and a promotion exactly
by a promotion. A member made of the replayed continuation and a member of the
smaller family therefore has no section when the continuation and the smaller
member have none, and it has as many promotions as the continuation and the
smaller member together. Source: `05-elimination.tex:100–118,233–269,627–635`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A raised replay of a change other than a section is not a section. -/
theorem RaisedReplay.ne_restrict {e δ m₀ k₀ m₁ k₁ : ℕ} {f : Fin k₀ ↪o Fin k₁} {c : Change m₀ k₀}
    {d : Change m₁ k₁} (h : RaisedReplay source e δ f c d) (hc : ∀ l, c ≠ .restrict l) :
    ∀ l, d ≠ .restrict l := by
  intro l hd
  subst hd
  have fa : List.Forall₂ (RaisedInstruction source e m₁ k₁ δ) c.instructions [.restrict l] := h.1.1
  obtain ⟨x, u, rel, rest, hx⟩ := List.forall₂_cons_right_iff.mp fa
  rw [List.forall₂_nil_right_iff] at rest
  subst rest
  obtain ⟨_,_,_,_,_,_,_,_,_,step,_⟩ := rel
  obtain ⟨l', hl'⟩ := (Retention.step_restrict_iff step).mpr ⟨l, rfl⟩
  subst hl'
  exact hc l' (Change.eq_restrict_of_instructions hx)

/-- A raised replay of a list without sections has no section. -/
theorem Segment.raised_noRestriction {X J I' J₁ K : Endpoint source} {R : Segment X J I'} {G : Segment X J₁ K}
    {e δ : ℕ} {f : Fin J.k ↪o Fin J₁.k} (pairs : List.Forall₂ (RaisedReplay source e δ f) R.changes G.changes)
    (noR : R.noRestriction) : G.noRestriction := by
  intro l mem
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
  have hi' : i < R.changes.length := pairs.length_eq ▸ hi
  have pair := (List.forall₂_iff_get.mp pairs).2 i hi' hi
  exact pair.ne_restrict (fun l' e' => noR l' (e' ▸ List.getElem_mem hi')) l eq

/-- The member made of a replayed continuation and a member of the smaller
family has no section when neither part has one. -/
theorem Segment.composite_member_noRestriction {X J I' J₁ K D₀ E : Endpoint source}
    {R : Segment X J I'} {G : Segment X J₁ K} (C' : Segment D₀ K E) {e δ : ℕ} {f : Fin J.k ↪o Fin J₁.k}
    (pairs : List.Forall₂ (RaisedReplay source e δ f) R.changes G.changes) (noR : R.noRestriction)
    (noC : C'.noRestriction) : (G.extend C'.suffix).noRestriction :=
  Segment.extend_noRestriction G C'.suffix (Segment.raised_noRestriction pairs noR) noC

private theorem isPromotion_cast {m k m' k' : ℕ} (hm : m = m') (hk : k = k') (c : Change m k) :
    (Change.cast hm hk c).isPromotion = c.isPromotion := by
  subst hm
  subst hk
  rfl

private theorem filter_map_cast_length {m k m' k' : ℕ} (hm : m = m') (hk : k = k') (cs : List (Change m k)) :
    ((cs.map (Change.cast hm hk)).filter Change.isPromotion).length = (cs.filter Change.isPromotion).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, isPromotion_cast]
    split <;> simp [ih]

/-- The promotions counted by the regular layouts are the changes which are promotions. -/
theorem Change.promotion_filter_eq {m k : ℕ} (cs : List (Change m k)) :
    (cs.filter (fun c => match c with | .promotion .. => true | _ => false)).length =
      (cs.filter Change.isPromotion).length := by
  congr 2

/-- Paired lists with the same kind of change at each pair have as many promotions. -/
theorem Change.promotion_count_of_pairs {m k M K : ℕ} {R : Change m k → Change M K → Prop}
    (kind : ∀ c d, R c d → c.isPromotion = d.isPromotion) {cs : List (Change m k)} {ds : List (Change M K)}
    (pairs : List.Forall₂ R cs ds) :
    (cs.filter Change.isPromotion).length = (ds.filter Change.isPromotion).length := by
  induction pairs with
  | nil => rfl
  | @cons c d cs ds head _ ih =>
    rw [List.filter_cons, List.filter_cons, kind c d head]
    split <;> simp [ih]

/-- The member made of a replayed continuation and a member of the smaller
family has the promotions of the continuation and of the smaller member. -/
theorem Segment.composite_member_promotions {X J I' J₁ K D₀ E : Endpoint source}
    {R : Segment X J I'} {G : Segment X J₁ K} (C' : Segment D₀ K E) {e δ : ℕ} {f : Fin J.k ↪o Fin J₁.k}
    (pairs : List.Forall₂ (RaisedReplay source e δ f) R.changes G.changes) :
    ((G.extend C'.suffix).changes.filter Change.isPromotion).length =
      (R.changes.filter Change.isPromotion).length + (C'.changes.filter Change.isPromotion).length := by
  rw [Segment.extend_changes, List.filter_append, List.length_append,
    Change.promotion_count_of_pairs (fun _ _ h => h.1.2.2.1) pairs]
  congr 1
  exact filter_map_cast_length _ _ C'.changes

#print axioms RaisedReplay.ne_restrict
#print axioms Segment.raised_noRestriction
#print axioms Segment.composite_member_noRestriction
#print axioms Change.promotion_filter_eq
#print axioms Change.promotion_count_of_pairs
#print axioms Segment.composite_member_promotions

end Hilbert16.CleanRoom
