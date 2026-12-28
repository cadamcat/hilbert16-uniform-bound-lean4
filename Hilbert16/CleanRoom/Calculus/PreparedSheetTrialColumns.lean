import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NearCutTrialColumns
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.SegmentTrials
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
/-! # Prescribed sheet targets over a prepared reference
Source: `04-calculus.tex:46–77,663–709,795–855,889–925`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁}
  {ι κ : Type} {A : ControlledPacketTests F b₁ R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
  {order J : ℕ} {M E : ℝ} {N : Set (Space n)}

/-- A target column of the reading family keeps its prescribed jets when the
trial uses the selected earlier reference. Their background germs agree at
each usable target, which lies strictly past the reading cut. -/
def TargetData.onPreparedColumn (T : TargetData C order J M E N A κ) (slow : T.SlowAll)
    (P : PreparedBeforeData A reserve nonnegative) :
    TrialColumnData C P.reference T.member (fun a => (T.point a).re) order J M N where
  curve := T.curve
  smooth := T.smooth
  value := T.value
  jets := T.jets
  small := by
    obtain ⟨modulus, bound⟩ := slow
    exact ⟨modulus, fun a => (bound a).2⟩
  background a l e he := by
    have past := (A.test (T.member a)).cut_lt_re_of_mem_room (T.usable a).1
    have germ : (fun t => ((P.reference.test (T.member a)).path.referenceBackground t l : ℂ)) =ᶠ[𝓝 (T.point a).re]
        fun t => ((A.test (T.member a)).path.referenceBackground t l : ℂ) := by
      filter_upwards [Ioi_mem_nhds past] with t ht
      exact congrArg (fun x : Space m => (x l : ℂ)) (P.backgrounds (T.member a) ht)
    unfold freePathInput
    rw [P.freeLog (T.member a)]
    exact (T.background a l e he).trans
      (Hilbert16.OneRateLayers.PathSupply.realJet_congr_nhds germ e).symm

/-- One frame family meets every point of the prescribed segments. Each
trial starts at the same fixed distance before its target column. -/
theorem TargetData.preparedSegments (T : TargetData C order J M E N A κ) (slow : T.SlowAll)
    (P : PreparedBeforeData A reserve nonnegative) {near box : Set (ComplexSpace n)}
    {height span step : ℝ} {gate : RateThreshold m}
    (frames : PreparedTrialFrames C near box N A P.reference order J M E height span step gate)
    (ready : ∀ a, gate.Ready (A.test (T.member a)).path (T.point a).re)
    (heightFit : ∀ a, |(T.point a).im| ≤ height)
    (other : κ → ComplexSpace n) (error : ∀ a j,
      ‖other a j - realTaylor (J + 2) (fun t => (T.curve a t j : ℂ)) (T.point a).re (T.point a).im‖ ≤
        E * |(T.point a).im| ^ (J + 3)) :
    ∃ X : FrameTrials C near order (P.reference.reindex (T.segment other error).member),
      X.box ⊆ box ∧ X.sign = (fun a => T.sign a.1) ∧ X.band = (fun a => T.band a.1) ∧
      X.point = (fun a => T.point a.1) ∧ X.start = (fun a => (T.point a.1).re - span) ∧
      (∀ start, X.tests.SlowAfter start) ∧ (∀ a t, X.tests.reference a t ∈ C.ordinaryDomain) ∧
      (∀ a, FreeRay C (P.reference.test (T.member a.1)).path (X.start a - step)) ∧
      (∀ a, X.tests.reference a (T.point a.1).re = T.curve a.1 (T.point a.1).re) ∧
      ∀ a, X.input a = Fin.append (segmentAt (T.target a.1) (other a.1) a.2)
        (fun l => Complex.exp ((A.test (T.member a.1)).path.freeLog (T.point a.1) l)) := by
  let data := T.segment other error
  have past (a : κ × Icc (0 : ℝ) 1) :
      (A.test (data.member a)).workingAnchor - R.backstep ≤ (data.point a).re :=
    ((A.test (data.member a)).cut_lt_re_of_mem_room (data.usable a).1).le
  exact (frames data.member (fun a => (data.point a).re) past (fun a => ready a.1)
    (data.onPreparedColumn (TargetData.segment_slow slow other error) P)).1
      data.sign data.band data.point data.target (fun _ => rfl) data.usable data.upward
      (fun a => heightFit a.1) data.error

#print axioms TargetData.onPreparedColumn
#print axioms TargetData.preparedSegments

end Hilbert16.CleanRoom
