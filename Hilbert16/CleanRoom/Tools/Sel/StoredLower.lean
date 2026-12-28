import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectionBound
import Hilbert16.CleanRoom.CorrectionProduct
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
import Hilbert16.CleanRoom.OpeningCorrection
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.ProductInverse
import Hilbert16.CleanRoom.ReciprocalGrowth
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredLower
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StoredTaylorUnit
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
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.UnitCalls
/-! # The polynomial denominator after each paired change, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–317,319–332,425–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw budget cnt size depth B : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {sourceMap : I.Earlier E} {dim : I.k = E.k} {time : ℕ → ℕ}
  {p : CommonInputs U E R.mode.fresh} {old : J.Earlier U} {after : U.Earlier D}
  {proj : CommonInputs J I 1} {γ : Fin cnt → Space U.m}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 1400000 in

theorem comparedAtSel.stored_lower (calculus : Packages.FormulaPacketClosure source)
    (row : R.comparedAtSel fr sourceMap dim old after p proj time R.ambientReferenceTransverse pw budget γ)
    (hm : I.m = E.m) (powers : R.interiorPowersSel fr sourceMap dim pw)
    (equation : R.openingEquation sourceMap time) (power : 1 ≤ pw)
    {ν : Fin size → Space J.m} (stored : R.storedReverse sourceMap depth ν)
    (saved : R.storedProduct sourceMap depth ν)
    (hd : 0 < depth) (same : J.m = I.m) (t : Fin size) (moderate : Factors.moderate (ν t)
      (fun i => J.field.scale (R.hit i)) R.referenceTransverse)
    (support : R.inSpan (ν t))
    (low : ∀ᶠ i in atTop, R.referenceTransverse i ^ B ≤ monomialValue J.field (ν t) (R.hit i)) :
    let a := ν t ∘ Fin.cast same.symm
    let T := reverseTaylor R.augmented.transverseIndex depth (monomialValue I.field a) ∘ (I.inputAt E sourceMap)
    LowerIn E.anchors.point (R.ambientReferenceTransverse ∘ I.indexAt E sourceMap) pw
      (frozenSlice (fun j => Fin.cast dim (R.retention.free (fr j))) E.anchors.point) (B + 3) (fun _ => T) ∧
    ∃ H : PacketFormula (E.d + 1) E.n E.m E.k,
      let product := H.mul (.monomial (-(a ∘ Fin.cast hm.symm)))
      R.coveredFormula H ∧ H.calls = [] ∧ Correction E (some H) ∧
      Stage.wellFormed E.slots E.anchors product ∧
      ∀ y ∈ E.field.core.realDomain, E.history.value product y = (T y)⁻¹ := by
  obtain ⟨G, _, _, _, _, _, test, _, _, read⟩ :=
    storedReverse.correction calculus sourceMap hm stored equation hd same t moderate support
  have lower := powers.2 same (ν t) B moderate low
  obtain ⟨_, _, _, _, _, lim, units, ⟨_, _, _, room, _⟩, _⟩ := row
  obtain ⟨H, cost, calls, inv, value⟩ :=
    saved.individual calculus stored equation hd same t moderate support
  refine ⟨test.lower power lim units room lower (fun y hy => (read y hy).1),
    H, cost, calls, inv, ⟨inv.formed, trivial⟩, ?_⟩
  intro y hy
  let δ := ν t ∘ Fin.cast same.symm
  let x := I.inputAt E sourceMap y
  have nz : monomialValue I.field δ x ≠ 0 := (Real.exp_pos _).ne'
  change E.history.value H y * Factors.exponential (-(δ ∘ Fin.cast hm.symm)) (E.field.scale y) = _
  rw [value y hy, Factors.exponential_neg]
  have equal : Factors.exponential (δ ∘ Fin.cast hm.symm) (E.field.scale y) =
      monomialValue I.field δ x := sourceMap.monomial_back hm.symm δ y hy
  rw [equal, taylorRatio, inv_div, div_eq_mul_inv]
  change (monomialValue I.field δ x * _) * (monomialValue I.field δ x)⁻¹ = _
  rw [mul_comm (monomialValue I.field δ x), mul_assoc, mul_inv_cancel₀ nz, mul_one] <;> rfl

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.stored_lower
