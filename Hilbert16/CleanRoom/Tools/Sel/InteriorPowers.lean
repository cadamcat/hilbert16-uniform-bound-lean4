import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.InteriorPowers
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.LowerKept
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReciprocalGrowth
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.ComparedDivisor
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
/-! # The transverse and divisor bounds before a regular solve, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,295–332,425–435,508–526`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw budget cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {time : ℕ → ℕ} {h : I.Earlier E} {hk : I.k = E.k}
  {proj : CommonInputs J I 1} {γ : Fin cnt → Space U.m}
  {old : J.Earlier U} {after : U.Earlier D}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

def interiorPowersSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (h : I.Earlier E) (hk : I.k = E.k) (pw : ℕ) : Prop :=
  let w := R.ambientReferenceTransverse ∘ I.indexAt E h
  let free := fun j => Fin.cast hk (R.retention.free (fr j))
  (∃ K : ℝ, ∀ᶠ i in atTop, |I.inputAt E h (E.anchors.point i) R.augmented.transverseIndex| ^ 1 ≤
    K * w i) ∧
  ∀ (same : J.m = I.m) (ν : Space J.m) (B : ℕ),
    Factors.moderate ν (fun t => J.field.scale (R.hit t)) R.referenceTransverse →
    (∀ᶠ i in atTop, R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i)) →
    LowerIn E.anchors.point w pw (frozenSlice free E.anchors.point) (B + 2)
      (fun _ => monomialValue I.field (ν ∘ Fin.cast same.symm) ∘ I.inputAt E h)

theorem comparedSel.interior_powers (calculus : Packages.FormulaPacketClosure source)
    {p : CommonInputs U E R.mode.fresh}
    (row : R.comparedSel fr V old after p proj time R.ambientReferenceTransverse pw budget γ)
    (equation : R.openingEquation V.earlier time) (enough : 2 ≤ budget) (power : 1 ≤ pw) :
    R.interiorPowersSel fr V.earlier V.sameFree pw := by
  refine ⟨row.transverse_size calculus equation enough, fun same ν B moderate low => ?_⟩
  have bound := row.monomial_lower calculus equation enough power same moderate low
  unfold Segment.oldFree at bound
  rw [row.1] at bound
  exact bound

theorem interiorPowersSel.extend (prior : R.interiorPowersSel fr h hk pw)
    {step : E.Earlier W} (kept : E.AnchorsKept W step)
    {dim : I.k = W.k} {p : CommonInputs U W R.mode.fresh}
    (row : R.comparedAtSel fr (h.trans step) dim old after p proj time R.ambientReferenceTransverse pw budget γ) :
    R.interiorPowersSel fr (h.trans step) dim pw := by
  obtain ⟨⟨K, size⟩, lower⟩ := prior
  obtain ⟨_, _, _, _, _, _, units, ⟨_, _, _, room, _⟩, _⟩ := row
  have clock : R.ambientReferenceTransverse ∘ I.indexAt W (h.trans step) =
      (R.ambientReferenceTransverse ∘ I.indexAt E h) ∘ E.indexAt W step := by
    rw [Endpoint.indexAt_trans h step]
    rfl
  change RoomIn W.anchors.point (R.ambientReferenceTransverse ∘ I.indexAt W (h.trans step)) _ _ _ at room
  rw [clock] at units room
  constructor
  · refine ⟨K, ?_⟩
    filter_upwards [kept, (Endpoint.indexAt_strictMono step).tendsto_atTop.eventually size]
      with i hi hs
    rw [Endpoint.inputAt_trans h step, Endpoint.indexAt_trans h step, Function.comp_apply,
      Function.comp_apply, hi]
    exact hs
  · intro same ν B moderate low
    have result := (lower same ν B moderate low).kept kept (fun _ => rfl) room units
    rw [clock, Endpoint.inputAt_trans h step]
    exact result

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedSel.interior_powers
#print axioms Hilbert16.CleanRoom.LiftRequest.interiorPowersSel.extend
