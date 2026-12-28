import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.CompositeMemberMeasured
import Hilbert16.CleanRoom.Tools.CompositeProfile
import Hilbert16.CleanRoom.Tools.CompositeProfileAppend
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
/-! # The clock, the names and the output of a member of the composed family

A member of the composed family is the replay on the realization followed by a
member of the smaller family. Its original clock is the clock of the fixed
prefix and the lift read after the clock of the smaller member, when the replay
runs on the clock of the composed block and the smaller member on the clock of
the smaller block. The smaller member keeps the old names of the replayed
continuation when the smaller block and the realization of its start keep them,
and its output is then the output of the composed member. The fixed profile of
the composed family is not empty when the replay has a shape.
Source: `05-elimination.tex:598–605,636–673,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The clock of the composed member is the clock of the prefix and the lift
after that of the smaller member. -/
theorem Segment.composite_member_index {X W' U D J I' V' J₁ K E : Endpoint source}
    (C : Segment X X W') (VV : Segment W' U D) (R₂ : Segment X J I') (B : Segment D I' V')
    (index : ∀ᶠ b in atTop, (R₂.extend B.suffix).index b = C.index (VV.index (B.index b)))
    {vB v w' : ℕ → ℕ} (hvB : StrictMono vB) (hv : StrictMono v) (hw' : StrictMono w')
    (G : Segment X J₁ K)
    (clockG : G.clock = R₂.clock ∘ ((J.indexAt I' R₂.earlier ∘ (I'.indexAt V' B.earlier ∘ vB)) ∘ v))
    (time : J₁.indexAt K G.earlier = w') (C' : Segment D K E)
    (clockC' : C'.clock = B.clock ∘ ((I'.indexAt V' B.earlier ∘ vB) ∘ (v ∘ w'))) :
    ∀ᶠ a in atTop, (G.extend C'.suffix).index a = ((C.index ∘ VV.index) ∘ C'.index) a := by
  have tend : Tendsto (fun a => vB (v (w' (K.indexAt E C'.earlier a)))) atTop atTop :=
    (hvB.comp (hv.comp (hw'.comp (Endpoint.indexAt_strictMono C'.earlier)))).tendsto_atTop
  filter_upwards [tend.eventually index] with a ha
  have split : J₁.indexAt E (G.extend C'.suffix).earlier a =
      J₁.indexAt K G.earlier (K.indexAt E C'.earlier a) := by
    change J₁.indexAt E (G.earlier.trans C'.suffix.earlier) a = _
    rw [Endpoint.indexAt_trans] <;> rfl
  have splitB : J.indexAt V' (R₂.extend B.suffix).earlier = J.indexAt I' R₂.earlier ∘ I'.indexAt V' B.earlier := by
    change J.indexAt V' (R₂.earlier.trans B.suffix.earlier) = _
    rw [Endpoint.indexAt_trans] <;> rfl
  have hb : R₂.clock (J.indexAt V' (R₂.extend B.suffix).earlier (vB (v (w' (K.indexAt E C'.earlier a))))) =
      C.index (VV.index (B.clock (I'.indexAt V' B.earlier (vB (v (w' (K.indexAt E C'.earlier a))))))) := ha
  rw [splitB] at hb
  change G.clock (J₁.indexAt E (G.extend C'.suffix).earlier a) =
    C.index (VV.index (C'.clock (K.indexAt E C'.earlier a)))
  rw [split, time, clockG, clockC']
  exact hb

/-- A retention which keeps the names of the smaller block followed by the
realization of its start keeps the names of the composed continuation. -/
theorem Retention.slotsAlong_compose_of_parts {D I' K X' J J₁ : Endpoint source} {g : Retention D K}
    {BD : Retention D I'} {out : Retention I' K} {q₂ : Retention X' J} {p : Retention J J₁}
    (slotG : ∀ z, g.slot z = out.slot (BD.slot z)) (slots₂ : BD.SlotsAlong q₂) (slots₃ : out.SlotsAlong p) :
    g.SlotsAlong (q₂.compose p) := by
  intro i
  obtain ⟨j, hj, hji⟩ := slots₂ i
  obtain ⟨y, hy, hyx⟩ := slots₃ (q₂.slot i)
  refine ⟨j, hj, ?_⟩
  have e : y = BD.slot j := Fin.ext (hy.trans hji.symm)
  rw [slotG, ← e]
  exact hyx

/-- The realization of the start of the smaller block keeps the old names of
the realization of the composed block at their positions. -/
theorem Retention.SlotsAlong.names {J I' J₁ K : Endpoint source} {out : Retention I' K} {p : Retention J J₁}
    (slots₃ : out.SlotsAlong p) (le : J.d ≤ I'.d) :
    ∀ j : Fin (J.d+1), (out.slot (Fin.castLE (Nat.succ_le_succ le) j)).val = (p.slot j).val := by
  intro j
  obtain ⟨y, hy, hyx⟩ := slots₃ j
  have e : y = Fin.castLE (Nat.succ_le_succ le) j := Fin.ext hy
  rw [← e]
  exact hyx

/-- The composed member has the output of the smaller member at the output of
the lift at the output of the fixed prefix. -/
theorem Segment.composite_member_output {X W' U D X' J I' J₁ K Z : Endpoint source}
    (C : Segment X X W') (VV : Segment W' U D) {q₁ : Retention X X'} (R₁ : Segment X X' U)
    (ret₁ : R₁.retention = C.retention.compose q₁) (slots₁ : VV.retention.SlotsAlong q₁)
    {q₂ : Retention X' J} (R₂ : Segment X J I') (ret₂ : R₂.retention = (R₁.extend VV.suffix).retention.compose q₂)
    {p : Retention J J₁} (G : Segment X J₁ K) (retG : G.retention = R₂.retention.compose p)
    (S : Segment D K Z) (slotsS : S.retention.SlotsAlong (q₂.compose p)) (i : Fin (X.d+1))
    (hC : X.d ≤ W'.d) (hV : W'.d ≤ D.d) (h₁ : X.d ≤ Z.d) (h₂ : D.d ≤ Z.d) :
    (G.extend S.suffix).outputSlot i h₁ = S.outputSlot (VV.outputSlot (C.outputSlot i hC) hV) h₂ := by
  have retG' : G.retention = (R₁.extend VV.suffix).retention.compose (q₂.compose p) := by
    rw [retG, ret₂]
    rfl
  have e : (R₁.extend VV.suffix).outputSlot i (le_trans hC hV) = VV.outputSlot (C.outputSlot i hC) hV :=
    Fin.ext (Retention.SlotsAlong.composed_outputSlot_val C R₁ VV q₁ ret₁ slots₁ i (le_trans hC hV) hC hV)
  apply Fin.ext
  rw [Retention.SlotsAlong.composed_outputSlot_val (R₁.extend VV.suffix) G S (q₂.compose p) retG' slotsS i h₁
    (le_trans hC hV) h₂, e]

/-- The fixed profile of the composed family has a shape when the replay has one. -/
theorem Segment.compositeProfile_nonempty {X J₁ K : Endpoint source} (G : Segment X J₁ K) (H : PrefixData K)
    (records : List (Fin (J₁.n + J₁.k))) (active : 0 < G.shape.length) :
    0 < (G.compositeProfile H records).shape.length := by
  refine Nat.lt_of_lt_of_le active ?_
  change G.shape.length ≤ (G.shape ++ _).length
  rw [List.length_append]
  exact Nat.le_add_right _ _

#print axioms Segment.composite_member_index
#print axioms Retention.slotsAlong_compose_of_parts
#print axioms Retention.SlotsAlong.names
#print axioms Segment.composite_member_output
#print axioms Segment.compositeProfile_nonempty

end Hilbert16.CleanRoom
