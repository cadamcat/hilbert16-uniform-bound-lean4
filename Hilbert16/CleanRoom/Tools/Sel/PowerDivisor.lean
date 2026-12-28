import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LowerTransfer
import Hilbert16.CleanRoom.OpeningSides
import Hilbert16.CleanRoom.PowerDivisor
import Hilbert16.CleanRoom.ReciprocalGrowth
import Hilbert16.CleanRoom.ReciprocalNear
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionPolynomial
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.ComparePlaced
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.InteriorPowers
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.StoredLower
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # Replay of a divided monomial at a pair of positions, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–317,319–332,425–435,508–526`.  -/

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
  {sourceMap : I.Earlier E} {dim : I.k = E.k} {time : ℕ → ℕ}
  {p : CommonInputs U E R.mode.fresh} {old : J.Earlier U} {after : U.Earlier D}
  {proj : CommonInputs J I 1} {γ : Fin cnt → Space U.m}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2300000 in

theorem comparedAtSel.divisor (calculus : Packages.FormulaPacketClosure source)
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
    (hd : order + divisorAccuracy pw B order accuracy ≤ depth) :
    let a := ν t ∘ Fin.cast same.symm
    let d := monomialValue U.field (-(ν t ∘ Fin.cast other)) ∘ p.project
    let w := (R.ambientReferenceTransverse ∘ I.indexAt E sourceMap)
    let cut := frozenSlice (fun j => Fin.cast dim (R.retention.free (fr j))) E.anchors.point
    ∃ H : PacketFormula (E.d + 1) E.n E.m E.k,
      let product := H.mul (.monomial (-(a ∘ Fin.cast hm.symm)))
      R.coveredFormula H ∧ H.calls = [] ∧ Correction E (some H) ∧
      Stage.wellFormed E.slots E.anchors product ∧
      NearIn E.anchors.point w pw cut order accuracy (fun _ => E.history.value product)
        (fun _ => d) ∧
      GrowIn E.anchors.point w pw cut order ((B + 4) * (order + 1)) (fun _ => d) ∧
      ∀ y ∈ E.field.core.realDomain, E.history.value product y =
        (reverseTaylor R.augmented.transverseIndex depth (monomialValue I.field a) (I.inputAt E sourceMap y))⁻¹ := by
  intro a d w cut
  have above : pw < divisorAccuracy pw B order accuracy := Nat.lt_of_succ_le (le_max_left _ _)
  have pay : accuracy + reciprocalLoss (B + 4) order ≤ divisorAccuracy pw B order accuracy :=
    le_max_right _ _
  have small := powers.1
  obtain ⟨lowT, H, cost, calls, test, formed, read⟩ :=
    row.stored_lower calculus hm powers equation power stored saved (by omega) same t moderate support low
  obtain ⟨_, _, _, lower, _, lim, units, ⟨_, _, tr, room, target, _⟩, inputs⟩ := row
  have eq : p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) := funext p.project_eq_select
  rw [← eq] at tr target
  obtain ⟨cmp, grow⟩ := inputs.monomial_polynomial calculus R.augmented lower tr room target
    lim units small power one enough above hd same (ν t) nn
  have paid : B + 3 < divisorAccuracy pw B order accuracy := by
    have step : B + 4 + 1 ≤ (B + 4 + 1) * (order + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos order)
    unfold reciprocalLoss at pay
    omega
  have lowerOld := lowT.transfer cmp.symm paid lim units
  have inv := lowerOld.reciprocal_near (cmp.of_le le_rfl pay units) grow lim units
  have nonneg := units.mono fun _ hi => hi.1.le
  let oldD := monomialValue J.field (ν t) ∘ J.inputAt U old ∘ p.project
  have openU : IsOpen (p.project ⁻¹' U.field.core.realDomain) := by
    rw [eq]
    exact U.field.core.realDomain_open.preimage (ContinuousLinearMap.continuous _)
  have oldEq : EqOn (fun y => (oldD y)⁻¹) d (p.project ⁻¹' U.field.core.realDomain) := by
    intro y hy
    change (monomialValue J.field (ν t) (J.inputAt U old (p.project y)))⁻¹ =
      Factors.exponential (-(ν t ∘ Fin.cast other)) (U.field.scale (p.project y))
    rw [Factors.exponential_neg, ← old.monomial_back other (ν t) _ hy]
    rfl
  refine ⟨H, cost, calls, test, formed, ?_, ?_, read⟩
  · have both := room.inter target nonneg
    exact NearIn.of_room inv both (E.field.core.realDomain_open.inter openU)
      (fun _ _ hy => (read _ hy.1).symm) (fun _ _ hy => oldEq hy.2) nonneg
  · obtain ⟨c, hc, ev⟩ := target
    refine (grow.reciprocal lowerOld units).congr ⟨c, hc, ?_⟩ nonneg
    filter_upwards [ev] with i hi x hx
    filter_upwards [openU.mem_nhds (hi hx)] with y hy
    exact oldEq hy

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.divisor
