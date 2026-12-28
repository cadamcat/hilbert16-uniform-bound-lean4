import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.IdentityPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveChronology
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompositeProfileAppend
import Hilbert16.CleanRoom.Tools.CutGenerators
import Hilbert16.CleanRoom.Tools.InventoryProfile
/-! # The fixed profile of the composed family

The profile of the composed family concatenates the profile of the replay on
the realization, taken from its own inventory, with the fixed profile of the
smaller family. Its record order at the end is that of the references placed by
the realization, and its exogenous order at the end is the exogenous order of
the smaller family read at the same places. Neither depends on the accuracy of
the smaller member. Every member whose exogenous inputs stand at the places of
those of a smaller member in the smaller order has these orders.
Source: `05-elimination.tex:84–98,408–423,598–605,649–673,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The list of indices of another chart at the same places as a given list, when there is one. -/
def placeOrder {a b c d : ℕ} (l : List (Fin (a + b))) : List (Fin (c + d)) := by
  classical
  exact if h : ∃ l' : List (Fin (c + d)), l'.map InputPlace.ofIndex = l.map InputPlace.ofIndex then
    h.choose else []

/-- A list at the same places is the one which `placeOrder` chooses. -/
theorem placeOrder_eq {a b c d : ℕ} (l : List (Fin (a + b))) (l' : List (Fin (c + d)))
    (h : l'.map InputPlace.ofIndex = l.map InputPlace.ofIndex) : placeOrder l = l' := by
  classical
  have ex : ∃ l' : List (Fin (c + d)), l'.map InputPlace.ofIndex = l.map InputPlace.ofIndex := ⟨l', h⟩
  unfold placeOrder
  rw [dif_pos ex]
  apply (List.map_injective_iff.mpr InputPlace.ofIndex_injective)
  rw [ex.choose_spec, h]

namespace Segment

variable {X J₁ K Z : Endpoint source}

/-- The fixed profile of the composed family: the inventory profile of the
replay on the realization, followed by the fixed profile of the smaller family,
with the given record order and the smaller exogenous order read at the same
places at the end. -/
def compositeProfile (G : Segment X J₁ K) (H : PrefixData K) (records : List (Fin (J₁.n + J₁.k))) :
    PrefixData J₁ :=
  (G.inventoryProfile (PrefixData.empty J₁)).appendWith H G.sameFlag G.sameFree
    (fun a => if a = 0 then [] else records)
    (fun a => if a = 0 then List.ofFn G.retention.extra else placeOrder (H.exogenousOrder H.shape.length))

variable (G : Segment X J₁ K) (H : PrefixData K) (records : List (Fin (J₁.n + J₁.k)))

theorem compositeProfile_initial :
    (G.compositeProfile H records).recordOrder 0 = [] ∧
      (G.compositeProfile H records).exogenousOrder 0 = List.ofFn G.retention.extra := by
  refine ⟨?_, ?_⟩
  · show (if (0 : ℕ) = 0 then [] else records) = []
    simp
  · show (if (0 : ℕ) = 0 then List.ofFn G.retention.extra
      else placeOrder (H.exogenousOrder H.shape.length)) = List.ofFn G.retention.extra
    simp

theorem compositeProfile_records {a : ℕ} (ha : a ≠ 0) :
    (G.compositeProfile H records).recordOrder a = records := by
  show (if a = 0 then [] else records) = records
  simp [ha]

theorem compositeProfile_exogenous {a : ℕ} (ha : a ≠ 0) :
    (G.compositeProfile H records).exogenousOrder a = placeOrder (H.exogenousOrder H.shape.length) := by
  show (if a = 0 then List.ofFn G.retention.extra else placeOrder (H.exogenousOrder H.shape.length)) =
    placeOrder (H.exogenousOrder H.shape.length)
  simp [ha]

/-- The fixed profile of the composed family agrees with each member. -/
theorem compositeProfile_agrees (calculus : Packages.FormulaPacketClosure source) (S : Segment K K Z)
    (last : H.agrees S) : (G.compositeProfile H records).agrees (G.extend S) :=
  agrees_append_with G S calculus _ H _ _ (G.inventoryProfile_agrees calculus _) last

/-- The generators of the fixed profile of the composed family are moderate at
the end of each member, when the replay pays its charges at its hits, the
smaller member its generators, and the two scales are comparable with the
width of the realization at the hits. -/
theorem compositeProfile_generators (calculus : Packages.FormulaPacketClosure source)
    {w : StageWidth J₁} (reg : w.Regular J₁) (kept : J₁.AnchorsKept K G.earlier)
    (charges : G.chargesAtHits (w.current J₁ ∘ J₁.anchors.point))
    (S : Segment K K Z) {η : ℕ → ℝ} (last : S.GeneratorsAt Z η H) (a b : ℕ)
    (before : ∀ᶠ i in atTop, 0 < (G.extend S).hitScale (w.current J₁ ∘ J₁.anchors.point) i ∧
      ((G.extend S).hitScale (w.current J₁ ∘ J₁.anchors.point) i)^a ≤
        w.current J₁ ((G.extend S).atStart (Z.anchors.point i)))
    (after : ∀ᶠ i in atTop, 0 < (G.extend S).hitScale (w.current J₁ ∘ J₁.anchors.point) i ∧
      ((G.extend S).hitScale (w.current J₁ ∘ J₁.anchors.point) i)^b ≤ S.hitScale η i) :
    (G.extend S).GeneratorsAt Z (w.current J₁ ∘ J₁.anchors.point) (G.compositeProfile H records) :=
  generators_append_with G S _ H _ _ calculus reg kept
    (G.generatorsAt_of_charges _ (G.inventoryProfile_generators _) charges) last a b before after

/-- The exogenous inputs of a member at the places of those of a smaller member
in the smaller order stand in the end order of the fixed profile. -/
theorem compositeProfile_exogenous_last {E E' Y : Endpoint source} {Q : Segment X J₁ E} {S' : Segment Y K E'}
    {e r r' : ℕ} (L : Layout Q e r) (L' : Layout S' e r')
    (place : ∀ i, InputPlace.ofIndex (L.exogenous i) = InputPlace.ofIndex (L'.exogenous i))
    (smaller : List.ofFn L'.exogenous = H.exogenousOrder H.shape.length) :
    List.ofFn L.exogenous = placeOrder (H.exogenousOrder H.shape.length) := by
  rw [← smaller]
  symm
  apply placeOrder_eq
  rw [List.map_ofFn, List.map_ofFn]
  exact congrArg List.ofFn (funext place)

end Segment

#print axioms placeOrder_eq
#print axioms Segment.compositeProfile_initial
#print axioms Segment.compositeProfile_records
#print axioms Segment.compositeProfile_exogenous
#print axioms Segment.compositeProfile_agrees
#print axioms Segment.compositeProfile_generators
#print axioms Segment.compositeProfile_exogenous_last

end Hilbert16.CleanRoom
