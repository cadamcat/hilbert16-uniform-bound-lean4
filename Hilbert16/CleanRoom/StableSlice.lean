import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorFree
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PowerMovePrefix
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
/-! # Recentring along the retained free slice

A displaced anchor need only agree on the free inputs retained from the
original chart. At an intermediate stage the retained indices are the
same. The comparison of anchors is transitive on that slice.
Source: `05-elimination.tex:319–332,383–400,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U W E : Endpoint source}
  {h : U.Earlier W} {tail : W.Earlier E} {free : Fin r → Fin U.k}
  {ρ : ℕ → ℝ} {pw : ℕ}

def Stable (h : U.Earlier W) (free : Fin r → Fin U.k) (ρ : ℕ → ℝ) (pw : ℕ) : Prop :=
  h.Small ρ pw ∧ ∀ᶠ i in atTop, U.inputAt W h (W.anchors.point i) ∈
    frozenSlice free U.anchors.point (U.indexAt W h i)

theorem Stable.of_kept (kept : U.AnchorsKept W h)
    (pos : ∀ᶠ i in atTop, 0 < ρ i) : h.Stable free ρ pw := by
  refine ⟨Small.of_kept kept pos, ?_⟩
  filter_upwards [kept] with i hi
  rw [hi]
  exact frozenSlice_anchor _ _ _

theorem Stable.of_plain (move : h.Small ρ pw)
    (plain : ∀ i ∈ W.instructions.drop U.instructions.length, i ≠ Instruction.adjust) :
    h.Stable free ρ pw := by
  obtain ⟨hk, ho⟩ := anchor_free_of h plain
  obtain ⟨_, flow⟩ := inputAt_free h
  refine ⟨move, Eventually.of_forall fun i j => ?_⟩
  have eq := (flow (W.anchors.point i) (Fin.cast hk (free j))).trans
    (ho i (Fin.cast hk (free j))).symm
  simpa only [Fin.cast_cast, Fin.cast_eq_self] using eq

theorem Stable.trans (prior : h.Stable free ρ pw)
    {next : Fin r → Fin W.k} (same : ∀ j, (free j).val = (next j).val)
    (move : tail.Stable next (ρ ∘ W.indexAt E tail) pw)
    (room : RoomIn W.anchors.point ρ pw (frozenSlice next W.anchors.point) W.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    (h.trans tail).Stable free (ρ ∘ W.indexAt E tail) pw := by
  refine ⟨prior.1.trans move.1 next room move.2 unit, ?_⟩
  obtain ⟨hk, flow⟩ := inputAt_free h
  filter_upwards [(indexAt_strictMono tail).tendsto_atTop.eventually prior.2, move.2] with i hp hm j
  rw [inputAt_trans h tail, indexAt_trans h tail, Function.comp_apply, Function.comp_apply]
  refine Eq.trans ?_ (hp j)
  have eq : free j = Fin.cast hk.symm (next j) := Fin.ext (same j)
  rw [eq, flow, flow]
  exact hm j

theorem Stable.trans_kept (prior : h.Stable free ρ pw) (kept : W.AnchorsKept E tail) :
    (h.trans tail).Stable free (ρ ∘ W.indexAt E tail) pw := by
  have tend := (indexAt_strictMono tail).tendsto_atTop
  constructor
  · intro c hc
    filter_upwards [tend.eventually (prior.1 c hc), kept] with i hi hk
    simp only [Function.comp_apply, inputAt_trans h tail, indexAt_trans h tail, hk]
    exact hi
  · filter_upwards [tend.eventually prior.2, kept] with i hi hk
    simp only [inputAt_trans h tail, indexAt_trans h tail, Function.comp_apply, hk]
    exact hi

#print axioms Stable.of_kept
#print axioms Stable.of_plain
#print axioms Stable.trans
#print axioms Stable.trans_kept

end Hilbert16.CleanRoom.Endpoint.Earlier
