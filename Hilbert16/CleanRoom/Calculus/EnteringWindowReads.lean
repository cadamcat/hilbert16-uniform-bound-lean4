import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.EnteringMatchedInputs
import Hilbert16.CleanRoom.Calculus.EnteringNumericalTrials
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringServedTrials
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.RootChartServed
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The rejoined read of a served two-column window

The served strip uses rate and gap comparisons, preserves the real
graph input at the safe column and the exact complex input at the
target, and carries the matched entering background values.
Source: `03-separation.tex:91–112,149–172`;
`04-calculus.tex:101–127,795–855,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {C : PacketCore Tag F (n + q) (Fin.append b u)} {R : PacketRequest m n k b}
  {W : PacketRequest m (n + q) k (Fin.append b u)}
  {ι : Type} {A : ControlledPacketTests F b R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace (n + q))}
  {order : ℕ} {X : WindowFrameTrials C near order A}

namespace WindowFrameServing

variable (S : WindowFrameServing C mark power W X)

theorem strip_room_growth (H : RateThreshold m) : OrdinaryRoomGrowth S.actual.test H := by
  refine OrdinaryRoomGrowth.of_deriv_bound S.actual.test H 8 S.buffers X.tests.bound (fun i sign j z hz _ _ => ?_)
  have domain := ((S.actual.test i).room_ordinary_range hz).1
  rw [S.ordinary i, X.tests.test_domain] at domain
  rw [S.ordinary i, X.tests.test_value]
  exact X.tests.slope_bound i z domain

/-- Only the numerical comparisons are needed on the rejoined strips.
Their original seeds, ordinary tests and paths are unchanged. -/
def rateGapOnly : WindowFrameServing C mark power W X := by
  classical
  let actual := rateGapInput S.actual ⟨[]⟩ CommonFar.nil (S.strip_room_growth ⟨[]⟩)
  refine { S with
    actual := actual
    threshold_rateGap := rateGapInput_rates S.actual CommonFar.nil (S.strip_room_growth ⟨[]⟩)
    ready := fun i e he rates => ?_
    taylor := S.taylor.map (fun T => { T with }) }
  have hd : e ∈ S.actual.threshold.comparisons := by
    change e ∈ [] ++ S.actual.threshold.comparisons.filter (fun v => decide (RateGapExpression v.1)) at he
    exact (List.mem_filter.mp (by simpa only [List.nil_append] using he)).1
  exact S.ready i e hd rates

theorem rateGapOnly_rates : CommonFar S.rateGapOnly.actual S.rateGapOnly.actual.threshold :=
  rateGapInput_rates S.actual CommonFar.nil (S.strip_room_growth ⟨[]⟩)

/-- Rate and gap readiness agrees at each target column. -/
theorem ready_iff {late : RateThreshold m} (common : CommonFar S.actual late) (i : ι) :
    late.Ready (S.actual.test i).path (X.point i).re ↔ late.Ready (A.test i).path (X.point i).re := by
  have same (e) (he : e ∈ late.comparisons) := (common e he).eval_congr (P := (A.test i).path) (Q := (S.actual.test i).path)
    (u := (X.point i).re) fun l => ⟨S.logarithm_eq i l, S.rate_eq i l⟩
  exact ⟨fun h e he => (h e he).trans_eq (same e he), fun h e he => (h e he).trans_eq (same e he).symm⟩

/-- At the target column the zero-th real background jets match. -/
theorem referenceBackground_at_trial (i : ι) :
    (S.actual.test i).path.referenceBackground (X.point i).re =
      (A.test i).path.referenceBackground (X.point i).re := by
  funext l
  have h := S.background_jets i l (Nat.zero_le order)
  simp only [realJet, Function.iterate_zero, id_eq] at h
  exact Complex.ofReal_injective h

/-- At the other real column the ordinary correction pays the exact old
real input, with the original free logarithms. -/
theorem rejoined_real_input (D : RejoinedTrialData S.actual)
    {branch : Space (n + k) → Space q} (i : ι) (t : ℝ)
    (matched : X.tests.reference i t = compositeOldReference (A.test i) branch t) :
    packetRealSourcePath (D.family.test i) t =
      realOrdinaryGraphInput (packetRealSourcePath (A.test i) t) (branch (packetRealSourcePath (A.test i) t)) := by
  change Fin.append ((S.actual.test i).ordinary.real_reference t)
    (fun j => (Complex.exp ((S.actual.test i).path.freeLog t j)).re) = _
  rw [S.ordinary, X.tests.test_reference, S.free_log, matched]
  exact freePathInput_composite (A.test i) branch t

/-- The matched real graph input has the same chart background at the
safe column. -/
theorem rejoined_background_at_column
    (D : RejoinedTrialData S.actual) {branch : Space (n + k) → Space q} (i : ι) (t : ℝ)
    (past : (D.geometry i).commonStart < t)
    (matched : X.tests.reference i t = compositeOldReference (A.test i) branch t)
    (reference : (A.test i).path.referenceBackground t = C.realBackgroundFunction
      (realOrdinaryGraphInput (packetRealSourcePath (A.test i) t) (branch (packetRealSourcePath (A.test i) t)))) :
    (S.actual.test i).path.referenceBackground t = (A.test i).path.referenceBackground t := by
  have cut : (S.actual.test i).workingAnchor - W.backstep < t :=
    (sub_le_sub_right (D.later i) W.backstep).trans_lt ((D.start i).symm.trans_lt past)
  have old := (S.references i t cut).2
  change _ = C.realBackgroundFunction (packetRealSourcePath (D.family.test i) t) at old
  rw [S.rejoined_real_input D i t matched] at old
  exact old.trans reference.symm

theorem rejoined_input_point (D : RejoinedTrialData S.actual) (i : ι) :
    (D.family.test i).input (X.point i) = X.input i := S.input_point i

/-- The served window can be rejoined at the prescribed predecessor
angle with one reserve for the two real columns and the old sweep. -/
theorem exists_entering_rejoin (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts S.actual) (p : Fin m)
    {ε span : ℝ} (ε0 : 0 < ε) (span0 : 0 ≤ span) (angle : 4 * ε ≤ W.maximumJoinEpsilon p) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ (ν : Type) (index : ν → ι),
        (∀ i, (S.actual.test (index i)).geometry.commonStart + span + 5 < (X.point (index i)).re ∧
          gate.Ready (A.test (index i)).path (X.point (index i)).re) →
        ∃ D : RejoinedTrialData (S.rateGapOnly.actual.reindex index), D.family.InAngularRooms ∧
          ∀ i, (D.geometry i).commonStart = (X.point (index i)).re - span ∧
            (D.geometry i).epsilon p = ε ∧
            ∀ sign t, (D.geometry i).commonStart < t →
              ((D.geometry i).room sign p).collarWidth t = ε / (4 * ((S.actual.test (index i)).path.rate p t) ^ 2) := by
  let S₀ := S.rateGapOnly
  obtain ⟨gate, common, rejoin⟩ := exists_rejoin_at_columns S₀.actual S₀.angular S.rateGapOnly_rates shape floor
    (fun i => (X.point i).re) p ε0 span0 (fun i => by rw [S₀.joins i]; exact angle)
  refine ⟨gate, common, fun ν index paid => rejoin ν index (fun i => ?_)⟩
  exact ⟨(paid i).1, (S₀.ready_iff common (index i)).mpr (paid i).2⟩

end WindowFrameServing

#print axioms WindowFrameServing.rateGapOnly
#print axioms WindowFrameServing.ready_iff
#print axioms WindowFrameServing.referenceBackground_at_trial
#print axioms WindowFrameServing.rejoined_real_input
#print axioms WindowFrameServing.rejoined_background_at_column
#print axioms WindowFrameServing.rejoined_input_point
#print axioms WindowFrameServing.exists_entering_rejoin

end Hilbert16.CleanRoom
