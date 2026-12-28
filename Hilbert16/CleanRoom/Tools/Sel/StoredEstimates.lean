import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.OpeningSides
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryStored
import Hilbert16.CleanRoom.ReciprocalGrowth
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionPolynomial
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.StoredEstimates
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
/-! # The two comparisons of a fixed stored value, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,305–332,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw order budget accuracy cnt depth : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {dim : I.k = E.k} {time : ℕ → ℕ}
  {p : CommonInputs U E R.mode.fresh} {old : J.Earlier U} {after : U.Earlier D}
  {proj : CommonInputs J I 1} {γ : Fin cnt → Space U.m}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

def storedEstimatesSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (h : I.Earlier E) (dim : I.k = E.k)
    (p : CommonInputs U E R.mode.fresh) (pw order accuracy : ℕ)
    (u : Space (U.n + U.k) → ℝ) (v : Space (E.n + E.k) → ℝ) : Prop :=
  let w := R.ambientReferenceTransverse ∘ I.indexAt E h
  let cut := frozenSlice (fun j => Fin.cast dim (R.retention.free (fr j))) E.anchors.point
  NearIn E.anchors.point w pw cut order accuracy (fun _ => v) (fun _ => u ∘ p.project) ∧
  GrowIn E.anchors.point w pw cut order 0 (fun _ => u ∘ p.project) ∧
  R.OrdinaryComparison p accuracy u v

set_option maxHeartbeats 2200000 in

theorem comparedAtSel.stored_estimates (calculus : Packages.FormulaPacketClosure source)
    (row : R.comparedAtSel fr h dim old after p proj time R.ambientReferenceTransverse pw budget γ)
    (powers : R.interiorPowersSel fr h dim pw) (equation : R.openingEquation h time)
    (power : 1 ≤ pw) (one : 1 ≤ order) (enough : order + 1 + accuracy ≤ budget)
    (paid : pw < accuracy) (hd : order + accuracy ≤ depth)
    (prior : R.ordinaryInputs h old p proj (accuracy + 1))
    (f : PacketFormula (I.d + 1) I.n I.m I.k)
    (ok' : (I.history.packet f).isSome) (pf : ((I.history.packet f).get ok').Positive)
    (g : PacketFormula (J.d + 1) J.n J.m J.k)
    (ok : (J.history.packet g).isSome) (pg : ((J.history.packet g).get ok).Positive)
    (atZero : ∀ x, proj.project x ∈ J.field.core.realDomain →
      J.history.value g (proj.project x) =
        I.history.value f (transverseCenter R.augmented.transverseIndex x))
    (u : Space (U.n + U.k) → ℝ)
    (oldValue : ∀ x ∈ U.field.core.realDomain, u x = J.history.value g (J.inputAt U old x))
    (v : Space (E.n + E.k) → ℝ)
    (read : ∀ x ∈ E.field.core.realDomain,
      v x = reverseTaylor R.augmented.transverseIndex depth (I.history.value f) (I.inputAt E h x)) :
    R.storedEstimatesSel fr h dim p pw order accuracy u v := by
  obtain ⟨_, _, _, _, _, lim, units, ⟨_, _, tr, room, target, _⟩, inputs⟩ := row
  have eq : p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) := funext p.project_eq_select
  rw [← eq] at tr target
  obtain ⟨cmp, grow⟩ := inputs.section_polynomial R.augmented tr room target lim units
    powers.1 power one enough paid hd f ok' pf g ok pg atZero
  have nonneg := units.mono fun _ hi => hi.1.le
  have openU : IsOpen (p.project ⁻¹' U.field.core.realDomain) := by
    rw [eq]
    exact U.field.core.realDomain_open.preimage (ContinuousLinearMap.continuous _)
  refine ⟨?_, ?_, ?_⟩
  · exact NearIn.of_room cmp (room.inter target nonneg) (E.field.core.realDomain_open.inter openU)
      (fun _ x hx => (read x hx.1).symm) (fun _ x hx => (oldValue _ hx.2).symm) nonneg
  · obtain ⟨c, hc, ev⟩ := target
    refine grow.congr ⟨c, hc, ?_⟩ nonneg
    filter_upwards [ev] with i hi x hx
    filter_upwards [openU.mem_nhds (hi hx)] with y hy
    exact (oldValue _ hy).symm
  · have inside : ∀ᶠ i in atTop, p.project (E.anchors.point i) ∈ U.field.core.realDomain := by
      obtain ⟨c, hc, ev⟩ := target
      filter_upwards [ev, units] with i hi hu
      exact hi ⟨Metric.mem_ball_self (mul_pos hc (pow_pos hu.1 _)), frozenSlice_anchor _ _ _⟩
    exact prior.stored calculus equation tr inside (by omega : accuracy < depth)
      f ok' pf g ok pg atZero u oldValue v read

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.stored_estimates
