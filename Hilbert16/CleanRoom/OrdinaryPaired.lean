import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryPrefix
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.OrdinarySteps
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TrackedRegime
/-! # The common lower arguments after two nearby substitutions

At the ordinary samples of the new chart, compare the two points
on the preceding chart before reading their lower coordinates.
The real graph steps use the same free inputs. The earlier map
therefore transports their small displacement without changing
the width power.
Source: `05-elimination.tex:319–332,439–493,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D W U W' U' : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier W} {old : J.Earlier U} {p : CommonInputs U W R.mode.fresh} {proj : CommonInputs J I 1}
  {s time : ℕ → ℕ}

theorem ordinaryInputs.approximate (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time)
    (prior : R.ordinaryInputs h old p proj (accuracy + 1))
    (track : Tracks U.anchors.point U.b (p.project ∘ W.anchors.point) s)
    (inside : ∀ᶠ i in atTop, p.project (W.anchors.point i) ∈ U.field.core.realDomain)
    (step : W.Earlier W') (other : U.Earlier U')
    (p' : CommonInputs U' W' R.mode.fresh) (fixed : step.fixedFree)
    (near : ∀ (Z : Endpoint source) (tail : W'.Earlier Z), tail.fixedFree →
      let x := W'.inputAt Z tail ∘ Z.anchors.point
      PowerMove (p.project ∘ W.inputAt W' step ∘ x) (U.inputAt U' other ∘ p'.project ∘ x)
        (R.currentPower (h.trans (step.trans tail))) accuracy) :
    R.ordinaryInputs (h.trans step) (old.trans other) p' proj accuracy := by
  intro Z tail kept
  let x := W'.inputAt Z tail ∘ Z.anchors.point
  let a := p.project ∘ W.inputAt W' step ∘ x
  let c := U.inputAt U' other ∘ p'.project ∘ x
  let w := R.currentPower (h.trans (step.trans tail))
  have keep := fixed.trans kept
  obtain ⟨tr, dom⟩ := keep.projection track inside
  rw [Endpoint.inputAt_trans step tail] at tr dom
  have slice : ∀ᶠ i in atTop, c i ∈ frozenSlice id a i := by
    refine Eventually.of_forall fun i j => ?_
    simp only [c, a, Function.comp_apply, id_eq, other.read_free (Endpoint.inputAt_free other).choose,
      CommonInputs.project, Fin.append_right, step.read_free (Endpoint.inputAt_free step).choose,
      Fin.cast_cast]
  obtain ⟨lim, pos, _⟩ := equation.current calculus (step.trans tail)
  have both := pos.and (lim.eventually (ge_mem_nhds one_pos))
  have move : PowerMove (J.inputAt U old ∘ a) (J.inputAt U old ∘ c) w accuracy :=
    old.ordinary_move tr dom both slice (near Z tail kept)
  have previous := prior Z (step.trans tail) keep
  have before : PowerMove (J.inputAt U old ∘ a)
      (proj.project ∘ I.inputAt Z (h.trans (step.trans tail)) ∘ Z.anchors.point) w accuracy := by
    apply PowerMove.of_power (Nat.lt_succ_self _) lim pos (K := 1)
    filter_upwards [previous] with i hi
    rw [Endpoint.inputAt_trans step tail] at hi
    rw [one_mul]
    exact hi
  filter_upwards [(move.symm.trans before) 1 one_pos] with i hi
  rw [one_mul] at hi
  rw [Endpoint.inputAt_trans old other, Function.comp_apply]
  exact hi.le

#print axioms ordinaryInputs.approximate

end Hilbert16.CleanRoom.LiftRequest
