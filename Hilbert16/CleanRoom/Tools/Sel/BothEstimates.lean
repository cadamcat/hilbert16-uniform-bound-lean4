import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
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
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparePlaced
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
/-! # Estimates on the two domains of a replay, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–332,425–435,439–493`.  -/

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

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

def testInputsSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (h : I.Earlier E) (dim : I.k = E.k)
    (p : CommonInputs U E R.mode.fresh) (pw : ℕ) : Prop :=
  let w := R.ambientReferenceTransverse ∘ I.indexAt E h
  let cut := frozenSlice (fun j => Fin.cast dim (R.retention.free (fr j))) E.anchors.point
  1 ≤ pw ∧ p.retains ∧ Tendsto w atTop (𝓝 0) ∧ (∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1) ∧
  RoomIn E.anchors.point w pw cut E.field.core.realDomain ∧
  RoomIn E.anchors.point w pw cut (p.project ⁻¹' U.field.core.realDomain) ∧
  ∃ s, Tracks U.anchors.point U.b (p.project ∘ E.anchors.point) s

/-- The test inputs on the slice of a chosen family give those on the slice of
the whole family, which is smaller. -/
theorem testInputsSel.toTestInputs {h : I.Earlier E} {dim : I.k = E.k} {p : CommonInputs U E R.mode.fresh}
    (test : R.testInputsSel fr h dim p pw) : R.testInputs h dim p pw := by
  obtain ⟨one, ret, lim, units, room₁, room₂, tracks⟩ := test
  exact ⟨one, ret, lim, units,
    room₁.slice_mono fun i => frozenSlice_subset_comp (fun j => Fin.cast dim (R.retention.free j)) fr _ i,
    room₂.slice_mono fun i => frozenSlice_subset_comp (fun j => Fin.cast dim (R.retention.free j)) fr _ i,
    tracks⟩

theorem comparedAtSel.test_inputs {old : J.Earlier U} {after : U.Earlier D}
    {proj : CommonInputs J I 1} {cnt budget : ℕ} {γ : Fin cnt → Space U.m}
    (row : R.comparedAtSel fr h dim old after p proj time R.ambientReferenceTransverse pw budget γ)
    (power : 1 ≤ pw) : R.testInputsSel fr h dim p pw := by
  obtain ⟨_, _, keep, _, _, lim, units, ⟨_, _, tr, room, target, _⟩, _⟩ := row
  have eq : p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) := funext p.project_eq_select
  rw [← eq] at tr target
  exact ⟨power, keep, lim, units, room, target, _, tr⟩

theorem testInputsSel.admitted (test : R.testInputsSel fr h dim p pw) :
    ∀ᶠ i in atTop, p.project (E.anchors.point i) ∈ U.field.core.realDomain := by
  obtain ⟨_, _, _, units, _, ⟨c, hc, ev⟩, _⟩ := test
  filter_upwards [ev, units] with i hi hu
  exact hi ⟨mem_ball_self (mul_pos hc (pow_pos hu.1 _)), frozenSlice_anchor _ _ _⟩

def bothEstimatesSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (h : I.Earlier E) (dim : I.k = E.k)
    (p : CommonInputs U E R.mode.fresh) (pw B order accuracy loss : ℕ)
    (u : Space (U.n + U.k) → ℝ) (v : Space (E.n + E.k) → ℝ) : Prop :=
  let w := R.ambientReferenceTransverse ∘ I.indexAt E h
  let cut := frozenSlice (fun j => Fin.cast dim (R.retention.free (fr j))) E.anchors.point
  p.scalarEstimate E.anchors.point w pw cut order accuracy loss u v ∧
  R.ordinaryJets h p (B + 4) order accuracy loss u v

variable {u : Space (U.n + U.k) → ℝ} {v : Space (E.n + E.k) → ℝ}

theorem bothEstimatesSel.ordinary_scalar {Z : Endpoint source} {tail : E.Earlier Z}
    (fixed : tail.fixedFree) (both : R.bothEstimatesSel fr h dim p pw B order accuracy loss u v) :
    let a := E.inputAt Z tail ∘ Z.anchors.point
    let w := R.currentPower (h.trans tail)
    p.scalarEstimate a w (B + 4) (frozenSlice id a) order accuracy loss u v :=
  both.2 Z tail fixed

theorem bothEstimatesSel.values (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputsSel fr h dim p pw)
    (both : R.bothEstimatesSel fr h dim p pw B order (accuracy + 1) loss u v) :
    R.OrdinaryComparison p accuracy u v := by
  obtain ⟨s, tr⟩ := test.2.2.2.2.2.2
  exact both.2.values calculus equation tr test.admitted

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.test_inputs
#print axioms Hilbert16.CleanRoom.LiftRequest.testInputsSel.admitted
#print axioms Hilbert16.CleanRoom.LiftRequest.bothEstimatesSel.ordinary_scalar
#print axioms Hilbert16.CleanRoom.LiftRequest.bothEstimatesSel.values
#print axioms Hilbert16.CleanRoom.LiftRequest.testInputsSel.toTestInputs
