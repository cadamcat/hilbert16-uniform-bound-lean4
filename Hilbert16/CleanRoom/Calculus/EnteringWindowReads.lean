import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.EnteringFrameTrial
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TrialPlaces
import Hilbert16.CleanRoom.Calculus.EnteringServedTrials
import Hilbert16.CleanRoom.Calculus.WindowServingReads
/-! # The rejoined read of a served two-column window

The served strip uses rate and gap comparisons, preserves the real
graph input at the safe column and the exact complex input at the
target, and carries the matched entering background values.
Source: `03-separation.tex:91–112,149–172`;
`04-calculus.tex:101–127,795–855,1077–1086`.
-/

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

theorem rejoined_input_point (D : RejoinedTrialData S.actual) (i : ι) :
    (D.family.test i).input (X.point i) = X.input i := S.input_point i

end WindowFrameServing

end Hilbert16.CleanRoom
