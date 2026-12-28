import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.EnteringPreparedTargets
import Hilbert16.CleanRoom.Calculus.EnteringWindowCorrection
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceWindowTrials
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Exact two-column trials from prepared target strips

The trial at the complex point comes with enough real jets to
prescribe a second real column. The chosen strips are served from
the later start with a fixed earlier lead, on the same free paths.
Source: `03-separation.tex:91–112,149–172`;
`04-calculus.tex:101–127,663–709,839–869,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff Topology

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁}
  {ι κ : Type} {A : ControlledPacketTests F b₁ R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
  {earlier : PreparedReferenceData A reserve nonnegative} {box near' : Set (ComplexSpace n)}
  {order J : ℕ} {M E : ℝ} {N : Set (Space n)}
  {T : TargetData C (order + 3) J M E N A κ}

/-- Select the late corrected strips, preserving each exact complex
input and the high real background jets. Their earlier lower end pays
the lead and their ordinary path hits the prescribed real column. -/
theorem ReferenceTrials.PreparedWindowTrialData.exists_paired_frame {span step : ℝ}
    (span0 : 0 < span) (step0 : 0 ≤ step)
    (V : ReferenceTrials.PreparedWindowTrialData T earlier box (fun a => (T.point a).re - (span + step)))
    (compact : IsCompact box) (opened : IsOpen near') (fit : box ⊆ near')
    (ordinary : ∀ x ∈ near', (fun j => (x j).re) ∈ C.ordinaryDomain)
    (narrow : V.strips.width ≤ 1) (u : κ → ℝ)
    (height : ∀ i, |(T.point i).im| ≤ 1) (close : ∀ i, |u i - (T.point i).re| ≤ 1)
    (modulus : VanishingModulus) (short : ∀ i, |u i - (T.point i).re| ≤ modulus.value (T.point i).re)
    {B : ℝ} (B0 : 0 ≤ B)
    (smooth : ∀ i j t, t ∈ uIcc (T.point i).re (u i) → ContDiffAt ℝ (order + 4 : ℕ) (fun s => T.curve i s j) t)
    (bounds : ∀ i j t, t ∈ uIcc (T.point i).re (u i) →
      ‖realJet (order + 4) (fun s => (T.curve i s j : ℂ)) t‖ ≤ B) :
    ∃ U : ℝ, ∀ {ν : Type} (pick : ν → κ), (∀ i, U ≤ (T.point (pick i)).re) →
      ∃ Y : WindowFrameTrials C near' order ((earlier.reference.reindex T.member).reindex pick),
        (∀ i, Y.start i = (T.point (pick i)).re - span) ∧
        Y.sign = (fun i => T.sign (pick i)) ∧ Y.band = (fun i => T.band (pick i)) ∧ Y.point = (fun i => T.point (pick i)) ∧
        (∀ i, Y.input i = Fin.append (T.target (pick i))
          (fun l => Complex.exp ((A.test (T.member (pick i))).path.freeLog (T.point (pick i)) l))) ∧
        (∀ i, Y.tests.reference i (u (pick i)) = T.curve (pick i) (u (pick i))) ∧
        Y.tests.SlowAbout (fun i => (earlier.reference.test (T.member (pick i))).path.anchor) (fun i => Y.start i - step) ∧
        ∀ i t, Y.start i - step < t →
          freePathInput (earlier.reference.test (T.member (pick i))).path (Y.tests.reference i) t ∈ C.realDomain := by
  let X := (V.toFrame (near := near') compact fit).lowerOrder (Nat.le_add_right order 3)
  obtain ⟨U, make⟩ := X.exists_match_two_columns opened fit ordinary (V.slowFrom V.strips.start) narrow u T.curve
    height close modulus short B0 smooth (fun i j e he => (V.jets i e he j).symm) bounds
  refine ⟨U, fun {ν} pick late => ?_⟩
  obtain ⟨Y₀, start₀, sign, band, point, _, input, real⟩ := make pick late
  let start (i : ν) := (T.point (pick i)).re - span
  have before (i : ν) : start i < (Y₀.point i).re := by
    rw [point]
    exact sub_lt_self _ span0
  have atLead (i : ν) : Y₀.start i = start i - step := by
    rw [start₀]
    change (T.point (pick i)).re - (span + step) = (T.point (pick i)).re - span - step
    ring
  let Y := Y₀.later start (fun i => (atLead i).trans_le (sub_le_self _ step0)) before
  refine ⟨Y, fun _ => rfl, sign, band, point, fun i => ?_, real, ?_, ?_⟩
  · exact (input i).trans (V.input (pick i)).2
  · change Y₀.tests.SlowAbout (fun i => (earlier.reference.test (T.member (pick i))).path.anchor) (fun i => start i - step)
    rw [← funext atLead]
    exact Y₀.slow
  · intro i t past
    exact Y₀.real_room i t ((atLead i).trans_lt past)

#print axioms ReferenceTrials.PreparedWindowTrialData.exists_paired_frame

end Hilbert16.CleanRoom
