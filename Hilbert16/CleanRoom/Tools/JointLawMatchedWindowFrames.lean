import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.MatchedOrdinaryWindowTrials
import Hilbert16.CleanRoom.Calculus.OrdinaryColumnAnchorWindows
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawTwoPointWindowStrips
/-! # Frames for the two prescribed points on the original path anchors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The two-point interpolation and the real background identification
supply frame trials over all the requested positions of the given
family. The admissible heights are chosen before the requested columns.
Source: `02-flags.tex:352–364,735–772`, `04-calculus.tex:46–77,695–819`. -/
theorem exists_twoPointWindowFrames (A : ControlledPacketTests F b R ι) (references : FrameReferences C A)
    {M order s : ℕ} (T : OrdinaryTaylorControl A M) (orders : order + 1 + s + 3 ≤ M)
    (room : OrdinaryRoom n b) {near : Set (ComplexSpace n)} (nearRoom : RealNeighbourhood C near)
    (fit : closure room.larger ⊆ near) {sep : ℝ} (sep0 : 0 < sep) :
    ∃ least : ℝ, 0 < least ∧
      ∀ (κ : Type) (member : κ → ι) (point second : κ → ℂ) (sign sign' : κ → Bool) (band band' : κ → Fin m)
        (start shift : κ → ℝ),
        (∀ a, (point a).im ≠ 0) → (∀ a, |(point a).im| ≤ least) →
        (∀ a, point a ∈ usablePacketBand (A.test (member a)) (sign a) (band a)) →
        (∀ a, 0 ≤ signedHeight (sign a) (point a)) →
        (∀ a, (second a).re = (point a).re) → (∀ a, |(second a).im| ≤ least) →
        (∀ a, second a ∈ ((A.test (member a)).geometry.room (sign' a) (band' a)).domain) →
        (∀ a, second a = point a ∨ ((second a).im ≠ 0 ∧
          sep * |(second a).im| ^ s ≤ |(point a).im ^ 2 - (second a).im ^ 2|)) →
        (∀ a, complexify ((A.test (member a)).ordinary.real_reference (point a).re) ∈ room.smaller) →
        (∀ a, 0 ≤ shift a) → (∀ a, (point a).re - shift a ≤ start a) →
        (∀ a, (A.test (member a)).workingAnchor - R.backstep ≤ start a) →
        (∀ a, start a < (point a).re) →
        ∃ X : WindowFrameTrials C near order (A.reindex member),
          X.start = start ∧ X.point = point ∧ X.sign = sign ∧ X.band = band ∧ X.box = closure room.larger ∧
          (∀ a, X.tests.value a (point a) = (A.test (member a)).ordinary.value (point a)) ∧
          (∀ a, X.tests.value a (second a) = (A.test (member a)).ordinary.value (second a)) ∧
          (∀ a e, e ≤ order → ∀ j,
            realJet e (fun t => (X.tests.reference a t j : ℂ)) (point a).re =
              realJet e (fun t => ((A.test (member a)).ordinary.real_reference t j : ℂ)) (point a).re) ∧
          (∀ a, X.tests.start a ≤ (point a).re - shift a) ∧
          X.tests.SlowAbout (fun a => (A.test (member a)).path.anchor) X.tests.start := by
  obtain ⟨back, least, back0, _, least0, make⟩ :=
    controlledFamily_twoPointWindowStrips A T (order + 1) s orders room sep0
  refine ⟨least, least0, ?_⟩
  intro κ member point second sign sign' band band' start shift nonreal thin usable up re thin' inside' apart
    real shift0 early after before
  have inside (a : κ) := (usable a).1
  obtain ⟨O, _, range, atPoint, atSecond, jets, starts, _, small⟩ :=
    make κ shift shift0 member point second sign sign' band band' nonreal thin inside re thin' inside' apart real
  have moduli := ordinaryColumnModulus_aboutPathAnchors A T member point second sign sign' band band' inside inside' re
  have stripStarted (a : κ) : O.start a ≤ start a := by
    rw [starts a]
    linarith [early a]
  have ray (a : κ) : FreeRay C (A.test (member a)).path (start a) := by
    intro t past
    have old := ((C.real_domain_product _).mp (references (member a) t ((after a).trans_lt past)).1).2
    simpa only [packetRealSourcePath, Fin.append_right] using old
  have window := small (fun a => (A.test (member a)).path.anchor) moduli
  let X := WindowFrameTrials.ofMatchedOrdinary (A.reindex member) (fun a => references (member a))
    O room.larger_compact_closure nearRoom fit (fun a z hz => subset_closure (range a hz))
    sign band point usable up start before after stripStarted
    (window.later stripStarted) ray
    (fun a e he j => jets a e (Nat.lt_succ_of_le he) j)
  refine ⟨X, rfl, rfl, rfl, rfl, rfl, fun a => (atPoint a).2, fun a => (atSecond a).2,
    (fun a e he j => jets a e (Nat.lt_succ_of_le he) j), fun a => ?_, window⟩
  change O.start a ≤ (point a).re - shift a
  rw [starts a]
  linarith

#print axioms exists_twoPointWindowFrames

end Hilbert16.CleanRoom.JointGrowth
