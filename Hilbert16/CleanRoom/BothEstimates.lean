import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticEstimate
import Hilbert16.CleanRoom.AnalyticReplay
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryJetsValue
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.TrackedRegime
/-! # Estimates on the two domains of a replay

At a pair of positions all operands are read with one projection.
Ordinary variations use their own width. Reference balls keep the
power prescribed for this part of the list. The comparisons use
the same expressions in the two tests.
Source: `05-elimination.tex:264–332,425–435,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy loss B pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {dim : I.k = E.k} {p : CommonInputs U E R.mode.fresh}

def testInputs (R : LiftRequest X I L) (h : I.Earlier E) (dim : I.k = E.k)
    (p : CommonInputs U E R.mode.fresh) (pw : ℕ) : Prop :=
  let w := R.ambientReferenceTransverse ∘ I.indexAt E h
  let cut := frozenSlice (fun j => Fin.cast dim (R.retention.free j)) E.anchors.point
  1 ≤ pw ∧ p.retains ∧ Tendsto w atTop (𝓝 0) ∧ (∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1) ∧
  RoomIn E.anchors.point w pw cut E.field.core.realDomain ∧
  RoomIn E.anchors.point w pw cut (p.project ⁻¹' U.field.core.realDomain) ∧
  ∃ s, Tracks U.anchors.point U.b (p.project ∘ E.anchors.point) s

theorem comparedAt.test_inputs {old : J.Earlier U} {after : U.Earlier D}
    {proj : CommonInputs J I 1} {cnt budget : ℕ} {γ : Fin cnt → Space U.m}
    (row : R.comparedAt h dim old after p proj time R.ambientReferenceTransverse pw budget γ)
    (power : 1 ≤ pw) : R.testInputs h dim p pw := by
  obtain ⟨_, _, keep, _, _, lim, units, ⟨_, _, tr, room, target, _⟩, _⟩ := row
  have eq : p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) := funext p.project_eq_select
  rw [← eq] at tr target
  exact ⟨power, keep, lim, units, room, target, _, tr⟩

theorem testInputs.admitted (test : R.testInputs h dim p pw) :
    ∀ᶠ i in atTop, p.project (E.anchors.point i) ∈ U.field.core.realDomain := by
  obtain ⟨_, _, _, units, _, ⟨c, hc, ev⟩, _⟩ := test
  filter_upwards [ev, units] with i hi hu
  exact hi ⟨mem_ball_self (mul_pos hc (pow_pos hu.1 _)), frozenSlice_anchor _ _ _⟩

def bothEstimates (R : LiftRequest X I L) (h : I.Earlier E) (dim : I.k = E.k)
    (p : CommonInputs U E R.mode.fresh) (pw B order accuracy loss : ℕ)
    (u : Space (U.n + U.k) → ℝ) (v : Space (E.n + E.k) → ℝ) : Prop :=
  let w := R.ambientReferenceTransverse ∘ I.indexAt E h
  let cut := frozenSlice (fun j => Fin.cast dim (R.retention.free j)) E.anchors.point
  p.scalarEstimate E.anchors.point w pw cut order accuracy loss u v ∧
  R.ordinaryJets h p (B + 4) order accuracy loss u v

variable {u : Space (U.n + U.k) → ℝ} {v : Space (E.n + E.k) → ℝ}

theorem bothEstimates.ordinary_scalar {Z : Endpoint source} {tail : E.Earlier Z}
    (fixed : tail.fixedFree) (both : R.bothEstimates h dim p pw B order accuracy loss u v) :
    let a := E.inputAt Z tail ∘ Z.anchors.point
    let w := R.currentPower (h.trans tail)
    p.scalarEstimate a w (B + 4) (frozenSlice id a) order accuracy loss u v :=
  both.2 Z tail fixed

theorem openingEquation.current_units (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) {Z : Endpoint source} (tail : E.Earlier Z) :
    ∀ᶠ i in atTop, 0 < R.currentPower (h.trans tail) i ∧ R.currentPower (h.trans tail) i ≤ 1 := by
  obtain ⟨lim, pos, _⟩ := equation.current calculus tail
  exact pos.and (lim.eventually (ge_mem_nhds one_pos))

theorem bothEstimates.values (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputs h dim p pw)
    (both : R.bothEstimates h dim p pw B order (accuracy + 1) loss u v) :
    R.OrdinaryComparison p accuracy u v := by
  obtain ⟨s, tr⟩ := test.2.2.2.2.2.2
  exact both.2.values calculus equation tr test.admitted

#print axioms comparedAt.test_inputs
#print axioms testInputs.admitted
#print axioms bothEstimates.ordinary_scalar
#print axioms openingEquation.current_units
#print axioms bothEstimates.values

end Hilbert16.CleanRoom.LiftRequest
