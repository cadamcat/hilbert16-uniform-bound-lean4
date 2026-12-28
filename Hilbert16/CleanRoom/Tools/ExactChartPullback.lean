import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
/-! # An exact chart of a scalar started on a smaller room is one of the old scalar

A scalar on a smaller real room, with the value and the scales of an old scalar there, along a regime which is a tail of
the old anchors, is reached from the old scalar by the identity of the inputs (`startPacketMap`). So an exact zero
chart of the new scalar is an exact zero chart of the old one (`ExactZeroChart.ofStart`).
Source: `05-elimination.tex:618–626,687–705,1098–1125`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {X : RealPacketField Tag' F n b} {B : PacketRegimeWitness X.core}

/-- The identity of the inputs maps a scalar on a smaller room, with the old value and scales there, along a tail of
the old anchors, into the old scalar. -/
def startPacketMap (room : X.core.realDomain ⊆ P.core.realDomain)
    (value : EqOn X.value P.value X.core.realDomain) (scale : ∀ x ∈ X.core.realDomain, X.scale x = P.scale x)
    (N : ℕ) (tail : ∀ q, B.point q = A.point (q + N)) : AnchoredPacketMap P A X where
  map := id
  analytic := analyticOnNhd_id
  admissible := fun _ h => room h
  actual_pullback := fun _ h => value h
  oldNode := (OrderIso.refl _).toOrderEmbedding
  oldFree := Function.Embedding.refl _
  free_node := fun _ => rfl
  free_input := fun _ _ _ => rfl
  current_scale := fun x h i => congrFun (scale x h) i
  anchors := B
  subsequence := fun q => q + N
  strictMono := fun _ _ less => Nat.add_lt_add_right less N
  exact_hit := tail

/-- An exact zero chart of a scalar started on a smaller room, with the old value and scales there, along a tail of the
old anchors, is an exact zero chart of the old scalar. -/
def ExactZeroChart.ofStart (room : X.core.realDomain ⊆ P.core.realDomain)
    (value : EqOn X.value P.value X.core.realDomain) (scale : ∀ x ∈ X.core.realDomain, X.scale x = P.scale x)
    (N : ℕ) (tail : ∀ q, B.point q = A.point (q + N)) (E : ExactZeroChart X B) : ExactZeroChart P A where
  Tag := E.Tag
  scaleCount := E.scaleCount
  freeCount := E.freeCount
  ordinaryCount := E.ordinaryCount
  signature := E.signature
  point := E.point
  field := E.field
  positive := E.positive
  chart := (startPacketMap room value scale N tail).comp E.chart
  ordinary_le := E.ordinary_le
  zero_data := E.zero_data

#print axioms startPacketMap
#print axioms ExactZeroChart.ofStart

end Hilbert16.CleanRoom
