import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.CleanedReads
import Hilbert16.CleanRoom.Calculus.MatchedCleanedSteps
import Hilbert16.CleanRoom.Calculus.MatchedFlagScales
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
/-! # Cleaned transitions between two served window trials

The ordinary answer and the cleaned angular answer need only agree
at the marked points of the owning bands. The angular trial
pays the lead from its own cut.
Source: `04-calculus.tex:42–77,95–109,494–537,839–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {n₀ n₁ : ℕ} {b₀ : Space n₀} {b₁ : Space n₁}
  {R₀ : PacketRequest m n₀ k b₀} {R₁ : PacketRequest m n₁ k b₁}
  {ι κ : Type} {A : ControlledPacketTests F b₀ R₀ ι} {T : ControlledPacketTests F b₁ R₁ κ}
  {room room' : Set (ComplexSpace n)} {order order' : ℕ}
  {X : WindowFrameTrials C room order A} {Y : WindowFrameTrials C room' order' T}
  {mark mark' : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power power' : ℝ}
  {V : PacketAtlas Tag F n b} {log : Bool → Fin m → LiftedFunction Tag (n + k)}
  {srcNext : κ → Bool → Fin m → Tag} {trim : Bool} {Z : List (TransitionRequest m)}
  {d : ℕ} {H : RateThreshold m} {K : ℝ}

/-- The cleaned estimate on the selected angular window pays the same
marked step on the ordinary window. Rate and gap comparisons are
read at the matched coordinates. -/
private theorem step_paid_at_of_matched_window
    (S : WindowFrameServing C mark power R X) (U : WindowFrameServing C mark' power' W Y)
    (i : ι) (a : κ)
    (input : Y.input a = X.input i)
    (owners : (Y.sign a, Y.band a) = (X.sign i, X.band i))
    (lifts : (U.seed a).lift = (S.seed i).lift)
    (common : CommonFar U.actual H)
    (rates : ∀ e, RateGapExpression e →
      e.eval (T.test a).path (Y.point a).re =
        e.eval (S.actual.test i).path (X.point i).re)
    (upper :
      ((S.actual.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re < signedHeight (X.sign i) (X.point i) →
      ((T.test a).geometry.room (Y.sign a) (Y.band a)).good (Y.point a).re -
          ((T.test a).geometry.room (Y.sign a) (Y.band a)).collarWidth (Y.point a).re <
        signedHeight (Y.sign a) (Y.point a))
    (paid : StepsPaidAt U.actual Y.point (fun i => (Y.sign i, Y.band i))
      (fun i => (U.seed i).lift) srcNext log V trim Z d H K) :
    ∀ t ∈ Z, (X.sign i, X.band i) = (t.sign, t.band) →
      StepPaidAt S.actual (fun l => (S.seed l).lift) (fun _ => srcNext a) log V trim d H K i t (X.point i) := by
  intro t ht own clear high ready
  have own' := owners.trans own
  have hxSign : X.sign i = t.sign := congrArg Prod.fst own
  have hxBand : X.band i = t.band := congrArg Prod.snd own
  have hySign : Y.sign a = t.sign := congrArg Prod.fst own'
  have hyBand : Y.band a = t.band := congrArg Prod.snd own'
  have paidClear : ClearPoint (U.actual.test a) t.sign t.band (Y.point a) := by
    simpa only [hySign, hyBand] using U.clearPoint a
  let highAt {I : Type} {W : PacketRequest m n k b} (A : ControlledPacketTests F b W I)
      (i : I) (z : ℂ) (sign : Bool) (j : Fin m) :=
    ((A.test i).geometry.room sign j).good z.re < signedHeight sign z
  have above := upper ((congrArg₂ (highAt S.actual i (X.point i)) hxSign hxBand).mpr high)
  have paidHigh := (congrArg₂ (highAt U.actual a (Y.point a)) hySign hyBand).mp
    (U.above a (Y.band a) above)
  have atRates : H.Ready (T.test a).path (Y.point a).re := by
    intro e he
    rw [rates e.1 (common e he)]
    exact ready.2.2 e he
  have sameInput : (U.actual.test a).input (Y.point a) = (S.actual.test i).input (X.point i) :=
    (U.input_point a).trans (input.trans (S.input_point i).symm)
  have sameLift := congrFun (congrFun lifts t.sign) t.band
  have scale := scale_eq_of_matched_flags (U.seed a) (S.seed i) paidClear.usable.1 clear.usable.1
    sameInput sameLift t.band
  obtain ⟨cut, small, step⟩ := paid a t ht own' paidClear paidHigh (U.target_of_ready common a atRates)
  simp only [sameInput, sameLift, scale] at step
  exact ⟨cut, small, step⟩

/-- The cleaned estimate on the selected angular window pays the same
marked step on the ordinary window. Rate and gap comparisons are
read at the matched coordinates. -/
theorem steps_paid_at_of_matched_windows
    (S : WindowFrameServing C mark power R X) (U : WindowFrameServing C mark' power' W Y)
    (pick : ι → κ)
    (input : ∀ i, Y.input (pick i) = X.input i)
    (owners : ∀ i, (Y.sign (pick i), Y.band (pick i)) = (X.sign i, X.band i))
    (lifts : ∀ i, (U.seed (pick i)).lift = (S.seed i).lift)
    (common : CommonFar U.actual H)
    (rates : ∀ i e, RateGapExpression e →
      e.eval (T.test (pick i)).path (Y.point (pick i)).re =
        e.eval (S.actual.test i).path (X.point i).re)
    (upper : ∀ i,
      ((S.actual.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re < signedHeight (X.sign i) (X.point i) →
      ((T.test (pick i)).geometry.room (Y.sign (pick i)) (Y.band (pick i))).good (Y.point (pick i)).re -
          ((T.test (pick i)).geometry.room (Y.sign (pick i)) (Y.band (pick i))).collarWidth (Y.point (pick i)).re <
        signedHeight (Y.sign (pick i)) (Y.point (pick i)))
    (paid : StepsPaidAt U.actual Y.point (fun i => (Y.sign i, Y.band i))
      (fun i => (U.seed i).lift) srcNext log V trim Z d H K) :
    StepsPaidAt S.actual X.point (fun i => (X.sign i, X.band i))
      (fun i => (S.seed i).lift) (fun i => srcNext (pick i)) log V trim Z d H K :=
  fun i => step_paid_at_of_matched_window S U i (pick i) (input i) (owners i) (lifts i)
    common (rates i) (upper i) paid

/-- Only ready points of the ordinary trials need a matching angular trial.
On those points the retained next mark is the ordinary trial's next mark. -/
theorem steps_paid_at_of_matched_window_cover
    (S : WindowFrameServing C mark power R X) (U : WindowFrameServing C mark' power' W Y)
    {gate : RateThreshold m} (readyGate : CommonFar S.actual gate)
    (common : CommonFar U.actual H) (far : CommonFar S.actual H)
    (last : κ → Bool → Tag) (fallback : ι → Bool → Tag)
    (cover : ∀ i, gate.Ready (S.actual.test i).path (X.point i).re →
      ∃ a : κ, Y.input a = X.input i ∧ (Y.sign a, Y.band a) = (X.sign i, X.band i) ∧
        (U.seed a).lift = (S.seed i).lift ∧
        (∀ e, RateGapExpression e →
          e.eval (T.test a).path (Y.point a).re = e.eval (S.actual.test i).path (X.point i).re) ∧
        (((S.actual.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re <
            signedHeight (X.sign i) (X.point i) →
          ((T.test a).geometry.room (Y.sign a) (Y.band a)).good (Y.point a).re -
            ((T.test a).geometry.room (Y.sign a) (Y.band a)).collarWidth (Y.point a).re <
              signedHeight (Y.sign a) (Y.point a)))
    (paid : StepsPaidAt U.actual Y.point (fun i => (Y.sign i, Y.band i)) (fun i => (U.seed i).lift)
      (fun i => nextTag (U.seed i).lift (last i)) log V trim Z d H K) :
    ∃ next : ι → Bool → Fin m → Tag,
      (∀ i sign j (h : j.val + 1 < m), next i sign j = (S.seed i).lift sign ⟨j.val + 1, h⟩) ∧
      CommonFar S.actual ⟨gate.comparisons ++ H.comparisons⟩ ∧
      StepsPaidAt S.actual X.point (fun i => (X.sign i, X.band i))
        (fun i => (S.seed i).lift) next log V trim Z d ⟨gate.comparisons ++ H.comparisons⟩ K := by
  classical
  let terminal (i : ι) : Bool → Tag :=
    if h : gate.Ready (S.actual.test i).path (X.point i).re then last (cover i h).choose else fallback i
  let next (i : ι) := nextTag (S.seed i).lift (terminal i)
  refine ⟨next, fun i sign j h => by simp [next, nextTag, h], readyGate.append far, ?_⟩
  intro i t ht own clear high ready
  obtain ⟨onGate, onStep⟩ := (RateThreshold.ready_append gate H).mp ready.2.2
  obtain ⟨input, owners, lifts, rates, upper⟩ := (cover i onGate).choose_spec
  have step := step_paid_at_of_matched_window S U i (cover i onGate).choose input owners lifts
    common rates upper paid t ht own clear high ⟨ready.1, ready.2.1, onStep⟩
  simp only [next, terminal, dite_eq_left onGate, lifts] at step ⊢
  exact step

#print axioms steps_paid_at_of_matched_windows
#print axioms steps_paid_at_of_matched_window_cover

end Hilbert16.CleanRoom.Series
