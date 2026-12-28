import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.CorrectedStrips
import Hilbert16.CleanRoom.Calculus.EnteringCorrectionReads
import Hilbert16.CleanRoom.Calculus.EnteringTwoColumnFrames
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Two-column corrections on the original anchor windows

At a late target, the real column can be prescribed by an ordinary
correction that vanishes at the complex point and preserves its real
jets. The old strip and correction keep small jets on the original
anchor windows. Source: `03-separation.tex:149–172`;
`04-calculus.tex:101–127,663–709,839–869,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff Topology

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁}
  {ι : Type} {A : ControlledPacketTests F b₁ R ι}
  {near near' : Set (ComplexSpace n)} {order : ℕ}

/-- Read the same prepared trial at a lower identifying order. Its
ordinary strips and its original anchor controls are unchanged. -/
def WindowFrameTrials.lowerOrder {d : ℕ} (X : WindowFrameTrials C near order A) (le : d ≤ order) :
    WindowFrameTrials C near d A where
  tests := X.tests
  box := X.box
  box_compact := X.box_compact
  box_near := X.box_near
  range := X.range
  sign := X.sign
  band := X.band
  point := X.point
  usable := X.usable
  upward := X.upward
  start := X.start
  start_before := X.start_before
  start_after := X.start_after
  tests_started := X.tests_started
  slow := X.slow
  real_room := X.real_room
  background_jets i l a ha := X.background_jets i l a (ha.trans le)

/-- The corrected strip keeps the target, original anchor and the chart
backgrounds through the identifying order. -/
def WindowFrameTrials.corrected (X : WindowFrameTrials C near order A)
    (ψ : StripCorrections n ι) (narrow : X.tests.width ≤ 1)
    (slow : X.tests.SlowAbout (fun i => (A.test i).path.anchor) X.tests.start)
    (small : ∃ μ : VanishingModulus, ∀ i, ψ.size i ≤ μ.value (ψ.centre i))
    {box : Set (ComplexSpace n)} (compact : IsCompact box) (inside : box ⊆ near')
    (range : ∀ i, MapsTo ((correctedStrips X.tests ψ narrow).value i) (interpolationStrip X.tests.width) box)
    (ordinary : ∀ x ∈ box, (fun j => (x j).re) ∈ C.ordinaryDomain)
    (jets : ∀ i a, a ≤ order → ∀ j,
      realJet a (fun t => ((correctedStrips X.tests ψ narrow).reference i t j : ℂ)) (X.point i).re =
        realJet a (fun t => (X.tests.reference i t j : ℂ)) (X.point i).re) :
    WindowFrameTrials C near' order A := by
  let O := correctedStrips X.tests ψ narrow
  have room (i : ι) (t : ℝ) (past : X.start i < t) :
      freePathInput (A.test i).path (O.reference i) t ∈ C.realDomain :=
    X.tests.corrected_real_room ψ narrow range ordinary (X.real_room i t past)
  have slowO : O.SlowAbout (fun i => (A.test i).path.anchor) O.start := by
    obtain ⟨μ, hμ⟩ := small
    exact slowAbout_correctedStrips narrow slow (fun _ => ⟨μ, fun i _ => hμ i⟩)
  exact {
    tests := O
    box := box
    box_compact := compact
    box_near := inside
    range := range
    sign := X.sign
    band := X.band
    point := X.point
    usable := X.usable
    upward := X.upward
    start := X.start
    start_before := X.start_before
    start_after := X.start_after
    tests_started := X.tests_started
    slow := slowO.later X.tests_started
    real_room := room
    background_jets := fun i l a ha =>
      (X.tests.background_jets_eq O ((X.start_after i).trans_lt (X.start_before i))
        (room i _ (X.start_before i)) (jets i) l a ha).trans (X.background_jets i l a ha) }

/-- Late selections of prepared trials can hit a prescribed second
real input with one compact ordinary range, preserving the complex
targets, starts and background jets. -/
theorem WindowFrameTrials.exists_match_two_columns (X : WindowFrameTrials C near order A)
    (opened : IsOpen near') (fit : X.box ⊆ near')
    (ordinary : ∀ x ∈ near', (fun j => (x j).re) ∈ C.ordinaryDomain)
    (slow : X.tests.SlowAbout (fun i => (A.test i).path.anchor) X.tests.start)
    (narrow : X.tests.width ≤ 1) (u : ι → ℝ) (curve : ι → ℝ → Space n)
    (height : ∀ i, |(X.point i).im| ≤ 1) (close : ∀ i, |u i - (X.point i).re| ≤ 1)
    (modulus : VanishingModulus) (short : ∀ i, |u i - (X.point i).re| ≤ modulus.value (X.point i).re)
    {B : ℝ} (B0 : 0 ≤ B)
    (smooth : ∀ i j t, t ∈ uIcc (X.point i).re (u i) → ContDiffAt ℝ (order + 4 : ℕ) (fun s => curve i s j) t)
    (jets : ∀ i j e, e ≤ order + 3 →
      realJet e (fun s => (curve i s j : ℂ)) (X.point i).re =
        realJet e (fun s => (X.tests.reference i s j : ℂ)) (X.point i).re)
    (bounds : ∀ i j t, t ∈ uIcc (X.point i).re (u i) →
      ‖realJet (order + 4) (fun s => (curve i s j : ℂ)) t‖ ≤ B) :
    ∃ U : ℝ, ∀ {κ : Type} (pick : κ → ι), (∀ i, U ≤ (X.point (pick i)).re) →
      ∃ Y : WindowFrameTrials C near' order (A.reindex pick),
        Y.start = (fun i => X.start (pick i)) ∧ Y.sign = (fun i => X.sign (pick i)) ∧
        Y.band = (fun i => X.band (pick i)) ∧ Y.point = (fun i => X.point (pick i)) ∧
        Y.tests.start = (fun i => X.tests.start (pick i)) ∧
        (∀ i, Y.input i = X.input (pick i)) ∧
        ∀ i, Y.tests.reference i (u (pick i)) = curve (pick i) (u (pick i)) := by
  obtain ⟨U, box, compact, inside, correct⟩ := X.tests.exists_two_column_corrections X.box_compact opened fit
    X.range narrow (order + 1) X.point u curve height close modulus short B0 smooth jets bounds
  refine ⟨U, fun {κ} pick big => ?_⟩
  let X₀ := X.reindex pick
  obtain ⟨ψ, μ, size, range, exactTarget, exactColumn, preserved⟩ := correct pick big
  let Y := X₀.corrected ψ narrow (slow.reindex pick) ⟨μ, size⟩ compact inside range (fun x hx => ordinary _ (inside hx))
    (fun i e he j => preserved i j e (Nat.lt_succ_iff.mpr he))
  refine ⟨Y, rfl, rfl, rfl, rfl, rfl, fun i => ?_, exactColumn⟩
  exact congrArg (fun x => Fin.append x (fun l => Complex.exp ((A.test (pick i)).path.freeLog (X.point (pick i)) l)))
    (exactTarget i)

#print axioms WindowFrameTrials.lowerOrder
#print axioms WindowFrameTrials.corrected
#print axioms WindowFrameTrials.exists_match_two_columns

end Hilbert16.CleanRoom
