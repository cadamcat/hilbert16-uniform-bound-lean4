import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CancelDivisor
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectionBound
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.LowerTransfer
import Hilbert16.CleanRoom.OpeningComparison
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryDivisorJets
import Hilbert16.CleanRoom.OrdinaryInverseValue
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryReciprocal
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PairedDivisor
import Hilbert16.CleanRoom.PowerDivisor
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RelativeScalar
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparePlaced
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.InteriorPowers
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PowerDivisor
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.Sel.RelativeScalar
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # The correction of an inverted factor at a paired position, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–332,383–400,425–435,439–493,508–526`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw order budget accuracy cnt size depth B : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {sourceMap : I.Earlier E} {dim : I.k = E.k} {time : ℕ → ℕ}
  {p : CommonInputs U E R.mode.fresh} {old : J.Earlier U} {after : U.Earlier D}
  {proj : CommonInputs J I 1} {γ : Fin cnt → Space U.m}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2600000 in

theorem comparedAtSel.paired_divisor (calculus : Packages.FormulaPacketClosure source)
    (row : R.comparedAtSel fr sourceMap dim old after p proj time R.ambientReferenceTransverse pw budget γ)
    (hm : I.m = E.m) (powers : R.interiorPowersSel fr sourceMap dim pw)
    (equation : R.openingEquation sourceMap time) (power : 1 ≤ pw) (one : 1 ≤ order)
    {ν : Fin size → Space J.m} (stored : R.storedReverse sourceMap depth ν)
    (saved : R.storedProduct sourceMap depth ν)
    (same : J.m = I.m) (other : U.m = J.m) (t : Fin size) (nn : 0 ≤ exponentOfCoordinates J.m (ν t))
    (moderate : Factors.moderate (ν t) (fun i => J.field.scale (R.hit i)) R.referenceTransverse)
    (support : R.inSpan (ν t))
    (low : ∀ᶠ i in atTop, R.referenceTransverse i ^ B ≤ monomialValue J.field (ν t) (R.hit i))
    (enough : order + 1 + divisorAccuracy pw B order accuracy ≤ budget)
    (hd : order + divisorAccuracy pw B order accuracy ≤ depth)
    (prior : R.ordinaryInputs sourceMap old p proj (B + 2 + accuracy + 1 + 1)) :
    let a := (ν t ∘ Fin.cast same.symm) ∘ Fin.cast hm.symm
    let d := -(ν t ∘ Fin.cast other)
    let w := (R.ambientReferenceTransverse ∘ I.indexAt E sourceMap)
    let cut := frozenSlice (fun j => Fin.cast dim (R.retention.free (fr j))) E.anchors.point
    ∃ H : E.Expression,
      let product := H.mul (.monomial (-a))
      R.coveredFormula H ∧ H.calls = [] ∧ Correction E (some H) ∧
      Stage.wellFormed E.slots E.anchors product ∧
      NearIn E.anchors.point w pw cut order accuracy (fun _ => E.history.value product)
        (fun _ => U.history.value (.monomial d) ∘ p.project) ∧
      GrowIn E.anchors.point w pw cut order ((B + 4) * (order + 1))
        (fun _ => U.history.value (.monomial d) ∘ p.project) ∧
      (R.ordinaryInputs sourceMap old p proj (B + 2 + (B + 2 + accuracy) + 1 + 1) →
        R.OrdinaryComparison p accuracy (U.history.value (.monomial d)) (E.history.value product)) ∧
      (order + (accuracy + reciprocalLoss (B + 5) order) ≤ depth →
        R.ordinaryInputJets sourceMap old p proj (B + 4) (order + 1)
          (accuracy + reciprocalLoss (B + 5) order) →
        R.ordinaryJets sourceMap p (B + 4) order accuracy ((B + 5) * (order + 1))
          (U.history.value (.monomial d)) (E.history.value product)) ∧
      ∀ {O Z : Endpoint source} (V' : Segment X I Z) (hk : I.k = O.k),
        V'.retention = R.retention → I.Earlier O → O.Earlier E → E.Earlier Z →
        O.StableThrough Z (fun j => Fin.cast hk (V'.retention.free (fr j)))
          (V'.hitScale R.ambientReferenceTransverse) pw →
        R.correctsSel fr V' R.ambientReferenceTransverse pw order accuracy p d (-a) H := by
  intro a d w cut
  obtain ⟨H, cost, calls, test, formed, estimate, grow, read⟩ :=
    row.divisor calculus hm powers equation power one stored saved same other t nn moderate support low enough hd
  have large : B + 2 + (B + 2 + accuracy) + 1 < depth := by
    have pay : accuracy + reciprocalLoss (B + 4) order ≤ divisorAccuracy pw B order accuracy :=
      le_max_right _ _
    have step : B + 4 + 1 ≤ (B + 4 + 1) * (order + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos order)
    unfold reciprocalLoss at pay
    omega
  obtain ⟨_, _, _, lower, _, lim, units, ⟨_, _, tr, room, target, _⟩, _⟩ := row
  have eq : p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) := funext p.project_eq_select
  rw [← eq] at tr target
  have inside : ∀ᶠ i in atTop, p.project (E.anchors.point i) ∈ U.field.core.realDomain := by
    obtain ⟨c, hc, ev⟩ := target
    filter_upwards [ev, units] with i hi hu
    exact hi ⟨Metric.mem_ball_self (mul_pos hc (pow_pos hu.1 _)), frozenSlice_anchor _ _ _⟩
  refine ⟨H, cost, calls, test, formed, estimate, grow, ?_, ?_, ?_⟩
  · intro prior'
    have ordinary' := ordinary_reciprocal (h := sourceMap) calculus equation tr inside lower same other
      hm.symm nn low prior' large test read
    exact ordinary'.inverse_value calculus same hm.symm low
  · intro length jets
    exact jets.divisor calculus equation one tr inside lower same other hm.symm nn low length test read
  have ordinary := ordinary_reciprocal (h := sourceMap) calculus equation tr inside lower same other
    hm.symm nn low prior (by omega) test read
  have positive : 0 ≤ exponentOfCoordinates E.m a :=
    exponent_nonnegative_cast hm (ν t ∘ Fin.cast same.symm) (exponent_nonnegative_cast same _ nn)
  have closer := NearIn.cancel_divisor (g := U.history.value (.monomial d) ∘ p.project)
    (f := H) calculus a positive lim units room estimate
  have unitRoom : RoomIn E.anchors.point w pw cut {x | 1 / 2 ≤ |E.history.value H x|} := by
    obtain ⟨c, hc, bound⟩ := test.room_bound power lim units room
    exact ⟨c, hc, bound.mono fun _ hi x hx => (hi x hx).1.trans (le_abs_self _)⟩
  have pos := units.mono fun _ hi => hi.1.le
  intro O Z V' hk sameRet init start tail stable
  refine ⟨negative_cast same other hm (ν t), test,
    relative_of_comparison_sel init stable start tail dim ordinary
      (by norm_num : (0 : ℝ) < 1 / 2) ?_ ?_ pos⟩
  · rw [sameRet]
    exact (room.inter target pos).inter unitRoom pos
  · rw [sameRet]
    exact closer

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.paired_divisor
