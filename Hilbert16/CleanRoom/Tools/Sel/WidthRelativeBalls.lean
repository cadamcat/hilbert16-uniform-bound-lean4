import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.CancelDivisor
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonMultiplier
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReciprocalGrowth
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.RegularFactorRoom
import Hilbert16.CleanRoom.RelativeScalar
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothArithmetic
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparePlaced
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.InteriorPowers
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.Sel.RelativeInverted
import Hilbert16.CleanRoom.Tools.Sel.RelativeScalar
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.WidthRelativeBalls
import Hilbert16.CleanRoom.WidthRelativeOrdinary
import Hilbert16.Retest.PrefixSupport
/-! # The width comparison on the final independent balls, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:295–306,425–450,508–526`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B a loss count : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {hk : I.k = E.k} {time : ℕ → ℕ} {p : CommonInputs U E R.mode.fresh}
  {f : Space (U.n + U.k) → ℝ} {ν : Space J.m} {v : StageWidth E}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem testInputsSel.factor_lower (test : R.testInputsSel fr h hk p pw)
    (powers : R.interiorPowersSel fr h hk pw)
    (same : J.m = I.m) (dim : E.m = I.m)
    (moderate : Factors.moderate ν (fun i => J.field.scale (R.hit i)) R.referenceTransverse)
    (low : ∀ᶠ i in atTop, R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (exp : v.exponent = (ν ∘ Fin.cast same.symm) ∘ Fin.cast dim) :
    LowerIn E.anchors.point (R.ambientReferenceTransverse ∘ I.indexAt E h) pw
      (frozenSlice (fun j => Fin.cast hk (R.retention.free (fr j))) E.anchors.point) (B + 2)
      (fun _ => monomialValue E.field v.exponent) := by
  obtain ⟨_, _, _, units, ⟨c, hc, room⟩, _⟩ := test
  obtain ⟨d, hd, below⟩ := powers.2 same ν B moderate low
  refine ⟨min c d, lt_min hc hd, ?_⟩
  filter_upwards [units, room, below] with i hi hr hb x hx
  have pos := pow_nonneg hi.1.le pw
  have mem := hr (mem_region_of_le pos (min_le_left _ _) hx)
  rw [exp, h.monomial_back dim _ _ mem]
  exact hb x (mem_region_of_le pos (min_le_right _ _) hx)

set_option maxHeartbeats 2600000 in

theorem relative_width_sel (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputsSel fr h hk p pw)
    (powers : R.interiorPowersSel fr h hk pw)
    (same : J.m = I.m) (dim : E.m = I.m)
    (moderate : Factors.moderate ν (fun i => J.field.scale (R.hit i)) R.referenceTransverse)
    (low : ∀ᶠ i in atTop, R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (reg : v.Regular E) (exp : v.exponent = (ν ∘ Fin.cast same.symm) ∘ Fin.cast dim)
    (enough : widthAccuracy B order accuracy ≤ a)
    (both : R.bothEstimatesSel fr h hk p pw count order a loss f (v.current E))
    (V : Segment X I Z) (valid : R.continuationSel fr V E pw) :
    R.relativeSel fr V p R.ambientReferenceTransverse pw order accuracy f v.exponent v.unit := by
  obtain ⟨⟨_, ordered⟩, tail, W, dim', init, start, stable⟩ := valid
  obtain ⟨paid, jets⟩ := max_le_iff.mp enough
  have near := (both.weaken calculus equation test le_rfl paid le_rfl).values calculus equation test
  have ordinary := ordinaryRelative.width calculus h same dim low reg exp near
  have below := test.factor_lower powers same dim moderate low exp
  obtain ⟨power, _, lim, units, room, target, _⟩ := test
  obtain ⟨ε, he, bound⟩ := reg.lower_room calculus power lim units room
  have grow := E.grow_monomial calculus v.exponent v.strict.le lim units room order
  have inv := grow.reciprocal below units
  have pos := units.mono fun _ hi => hi.1.le
  refine relative_of_comparison_sel init stable start tail hk ordinary he ?_ ?_ pos
  · rw [ordered.1]
    exact (room.inter target pos).inter bound pos
  rw [ordered.1]
  have divided := (both.1.1.of_le le_rfl jets units).mul_shared inv
    (Nat.le_add_left _ _) (units.mono fun _ hi => hi.1)
  rw [Nat.add_sub_cancel] at divided
  refine divided.congr ⟨1, one_pos, Eventually.of_forall fun _ _ _ => ?_⟩ pos
  constructor
  · exact Eventually.of_forall fun y => by
      change E.history.value v.unit y * monomialValue E.field v.exponent y *
        (monomialValue E.field v.exponent y)⁻¹ = E.history.value v.unit y
      exact mul_inv_cancel_right₀ (Real.exp_ne_zero _) _
  · exact Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.testInputsSel.factor_lower
#print axioms Hilbert16.CleanRoom.LiftRequest.relative_width_sel
