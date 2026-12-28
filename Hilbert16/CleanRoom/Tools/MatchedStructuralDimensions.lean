import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveSegment
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.StructuralCompositionLayout
/-! # Ordinary dimensions of a matched structural history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I W J E : Endpoint source}

namespace Shape

theorem dimension_le_of_fits {m k : ℕ} (cs : List (Shape m k)) (a b : ℕ)
    (fit : Follows Shape.fits cs a b) : b ≤ a := by
  induction cs generalizing a b with
  | nil => exact fit.symm.le
  | cons c cs ih =>
    obtain ⟨mid,head,tail⟩ := fit
    have le : mid ≤ a := by cases c <;> simp only [Shape.fits] at head <;> omega
    exact (ih mid b tail).trans le

theorem no_restriction_of_equal_dimensions {m k : ℕ} (cs : List (Shape m k)) (a : ℕ)
    (fit : Follows Shape.fits cs a a) : ∀ l, Shape.restrict l ∉ cs := by
  induction cs generalizing a with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨mid,head,tail⟩ := fit
    have le : mid ≤ a := by cases c <;> simp only [Shape.fits] at head <;> omega
    have back := dimension_le_of_fits cs mid a tail
    have eq : mid=a := le_antisymm le back
    subst mid
    intro l mem
    rcases List.mem_cons.mp mem with rfl | later
    · simp [Shape.fits] at head
      omega
    · exact ih a tail l later

end Shape

namespace Segment

theorem no_restriction_of_equal_dimensions (C : Segment X I E) (dim : E.n=I.n) :
    C.noRestriction := by
  intro l mem
  have fit := C.shape_fits
  rw [dim] at fit
  exact Shape.no_restriction_of_equal_dimensions C.shape I.n fit l
    (List.mem_filterMap.mpr ⟨.restrict l,mem,rfl⟩)

/-- An unchanged passive insertion on a full-dimensional old
prefix keeps the enlarged ordinary dimension unchanged as well. -/
theorem matched_full_dimension (B : Segment X X W) (V : Segment X I J) (S : Segment W J E)
    (dim : W.n=X.n) (ins : S.retention.sameInsertion V.retention) :
    V.noRestriction := by
  have one : X.n ≤ I.n := by simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective V.retention.ordinary V.retention.ordinary.injective
  have two : W.n ≤ J.n := by simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective S.retention.ordinary S.retention.ordinary.injective
  exact V.no_restriction_of_equal_dimensions (by have h := ins.2.2.2; omega)

end Segment

/-- A zero-exogenous square has no greater ordinary dimension
than its starting chart. Its ordinary dimension is preserved
exactly when no additional independent free coordinate remains. -/
theorem Layout.ordinary_dimension_le {S : Segment X I E} {r : ℕ} (L : Layout S 0 r) :
    E.n ≤ X.n ∧ (E.n=X.n ↔ E.k=X.k) := by
  have size := Fintype.card_congr L.perm
  simp only [Fintype.card_fin,Nat.add_zero] at size
  have free : X.k ≤ I.k := by simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective S.retention.free S.retention.free.injective
  have eq := S.sameFree
  omega

#print axioms Segment.matched_full_dimension
#print axioms Layout.ordinary_dimension_le

end Hilbert16.CleanRoom
