import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientSquare
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.ApproximateAnchor
import Hilbert16.CleanRoom.CalibratedError
import Hilbert16.CleanRoom.CalibratedPowers
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ConditionedSelection
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectSquare
import Hilbert16.CleanRoom.CorrectedPlacement
import Hilbert16.CleanRoom.CorrectionPowers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.LowerSelect
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PhysicalCorrection
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedEstimates
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StartFree
import Hilbert16.CleanRoom.ThicknessEquation
/-! # Correcting a calibrated thickness comparison

The powers of the corrected layout are fixed before the accuracy
and the actual comparison. Replaying with that accuracy and placing
the ratio at the completed center hit give the small error on the
physical image. The quantitative inverse then chooses a single
continuation giving all required precisions.
Source: `05-elimination.tex:233–245,319–352,383–400,425–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source}

set_option maxHeartbeats 3000000 in
theorem conditioned_thickness (calculus : Packages.FormulaPacketClosure source)
    (order pw : ℕ) (initial : Powers)
    (le : initial.availableSource ≤ pw) (reserve : initial.inverseSource + initial.inverseJacobian ≤ initial.image) :
    ∃ out : Powers, out = Layout.correctionPowers order pw initial ∧ out.availableSource = pw ∧ pw < out.inverseSource ∧
    ∀ {I Y J D E : Endpoint source} {e r e' r' : ℕ}
      {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
      {V : Segment X I E} (M : Layout V e' r') {time : ℕ → ℕ}
      {d l : ℕ} {u : Space 1} {a : Space l} {t : ThicknessFloor d l I.m I.k}
      {old : Powers} {initialOrder oldOrder radius accuracy precision threshold : ℕ}
      {fresh : Fin E.n} (p : CommonInputs D E R.mode.fresh) (w : ℕ → ℝ),
      R.mode = .thickness a u t → R.Calibrated → R.keepsAt M time →
      C.Hits → L.Bounds (w ∘ R.referenceIndex) oldOrder old none →
      V.retention = R.retention → V.clock = R.clock → V.InitialReadings →
      V.noRestriction → (∀ j c, V.changes[j]? = some c → V.validChange j c) →
      r' = V.promotionCount →
      V.earlier.StoresOrdinary → 1 ≤ initialOrder →
      M.Bounds (V.hitScale w) initialOrder initial none →
      Tendsto (V.hitScale w) atTop (𝓝 0) →
      (∀ᶠ i in atTop, 0 < V.hitScale w i ∧ V.hitScale w i ≤ 1) →
      R.ThicknessEquation V.earlier (u 0) time fresh → p.retains →
      (∀ᶠ i in atTop, p.project (E.anchors.point i) = D.anchors.point (time i)) →
      R.inputsAtAnchor V D E w radius order accuracy →
      comparisonPower old initial out pw precision < accuracy →
      ∃ (s : ℕ → ℕ) (B' : PacketRegimeWitness E.field.core) (H' : StageHistory source E.slots B')
        (S : Segment E E H'.endpoint) (M' : Layout (V.extend S) e' r'),
        StrictMono s ∧ (S.retention = Retention.identity E ∧ S.clock = id) ∧ S.changes = [.select, .adjust] ∧
        E.indexAt H'.endpoint S.earlier = s ∧ E.inputAt H'.endpoint S.earlier = id ∧
        M'.perm = M.perm ∧ M'.records = M.records ∧ M'.exogenous = M.exogenous ∧
        R.keepsAt M' (time ∘ s) ∧ M'.Regular ∧
        M'.Bounds ((V.extend S).hitScale w) order out none ∧
        R.correction M' w old out threshold precision ∧
        (R.lowerRecords M w pw pw precision → R.lowerRecords M' w pw pw precision) ∧
        ∀ {O : Endpoint source} (hk : I.k = O.k),
          O.StableThrough E (fun j => Fin.cast hk (V.retention.free j)) (V.hitScale w) pw →
          O.StableThrough H'.endpoint (fun j => Fin.cast hk (V.retention.free j))
            ((V.extend S).hitScale w) pw := by
  obtain ⟨out, pinned, size, gap, correct⟩ := Layout.conditioned_selection (X := X) order pw initial le reserve
  refine ⟨out, pinned, size, gap, ?_⟩
  intro I Y J D E e r e' r' C L R V M time d l u a t old initialOrder oldOrder radius accuracy
    precision threshold fresh p w mode cal layout hits earlier retain clock reads full valid count
    stores one bounds lim unit equation keep aligned estimate depth
  have thick : R.mode.fresh = 1 := by rw [mode]; rfl
  have approx := layout.approximate_anchor thick cal equation p keep aligned
  have props := layout
  obtain ⟨_, _, _, _, ht, _, _, _, _, _, index⟩ := props
  have center : ∀ᶠ i in atTop, M.assemble i (M.anchor i) = E.anchors.point i := by
    filter_upwards [aligned] with i hi
    exact M.assemble_anchor_of_free i (R.start_free_of_tracking V retain clock hits p i (time i) (index i) hi)
  have ambient := calibrated_error calculus mode cal p keep ht.tendsto_atTop index aligned
    (equation.at_anchors cal) estimate lim (unit.mono fun _ h => h.1) depth
  have residual := R.square_error M hits retain clock ht.tendsto_atTop index center ambient
  obtain ⟨s, B', H', S, M', K, hs, hK, plain, ch, idx, inp, perm, records, extra, square, output,
    hit, later, move, correction, stable⟩ :=
    correct M w (R.reference_extra M time) one stores center bounds lim unit
      (residual.lower (comparisonPower.source _ _ _ _ _) unit)
  have regular := Segment.regular_after_selection M' reads ch full valid count hit later
  refine ⟨s, B', H', S, M', hs, plain, ch, idx, inp, perm, records, extra,
    layout.select hs idx perm records extra, regular, later, ?_,
    fun lower => lower.select hs idx square output later size unit move, stable⟩
  intro _
  refine ⟨fun _ => regular, ?_⟩
  intro j hj _
  exact selected_estimates layout regular hits p keep earlier later unit aligned center approx
    hs idx perm records extra square output
    (ambient.lower (comparisonPower.precision _ _ _ _ hj) unit)
    (residual.lower (comparisonPower.image _ _ _ _ hj) unit) hK correction

#print axioms conditioned_thickness

end Hilbert16.CleanRoom.LiftRequest
