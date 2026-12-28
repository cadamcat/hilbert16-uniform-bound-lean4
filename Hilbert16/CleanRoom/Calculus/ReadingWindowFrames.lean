import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Window trials read on a shorter reference interval

The strips can be prepared on a longer reference interval. At the
reading points, the ordinary trial keeps its original start and
strip, with the same free path and the same reference contours.
Source: `02-flags.tex:288–322,366–387`; `03-separation.tex:91–147`;
`04-calculus.tex:34–77,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order : ℕ}
  {n₀ : ℕ} {b₀ : Space n₀} {R Q : PacketRequest m n₀ k b₀} {ι : Type}
  {A : ControlledPacketTests F b₀ R ι} {B : ControlledPacketTests F b₀ Q ι}
  (X : WindowFrameTrials C near order B)
  (paths : ∀ i, (A.test i).path = (B.test i).path)
  (room : ∀ i, X.point i ∈ usablePacketBand (A.test i) (X.sign i) (X.band i))
  (start : ∀ i, (A.test i).workingAnchor - R.backstep ≤ X.start i)

/-- The same strips at starts belonging to the reading reference. -/
def WindowFrameTrials.reading : WindowFrameTrials C near order A where
  tests := X.tests
  box := X.box
  box_compact := X.box_compact
  box_near := X.box_near
  range := X.range
  sign := X.sign
  band := X.band
  point := X.point
  usable := room
  upward := X.upward
  start := X.start
  start_before := X.start_before
  start_after := start
  tests_started := X.tests_started
  slow := by simpa only [paths] using X.slow
  real_room i t past := by rw [paths]; exact X.real_room i t past
  background_jets i l a le := by rw [paths]; exact X.background_jets i l a le

theorem WindowFrameTrials.reading_input (i : ι) :
    (X.reading paths room start).input i = X.input i := by
  simp only [WindowFrameTrials.input, WindowFrameTrials.reading, paths]

/-- Retain the actual serving when viewing its strips at the
reading reference. Contours at the trial points and the entire
free path are the ones of the same prepared reference. -/
def WindowFrameServing.reading {W : PacketRequest m n k b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
    (S : WindowFrameServing C mark power W X)
    (edge : ∀ i p,
      ((A.test i).geometry.room (X.sign i) p).good (X.point i).re -
        ((A.test i).geometry.room (X.sign i) p).collarWidth (X.point i).re =
      ((B.test i).geometry.room (X.sign i) p).good (X.point i).re -
        ((B.test i).geometry.room (X.sign i) p).collarWidth (X.point i).re) :
    WindowFrameServing C mark power W (X.reading paths room start) where
  actual := S.actual
  free_log i := by rw [paths]; exact S.free_log i
  anchor i := by rw [paths]; exact S.anchor i
  marks i := by rw [paths]; exact S.marks i
  free_reference i l := by rw [paths]; exact S.free_reference i l
  joins := S.joins
  side_power := S.side_power
  buffers := S.buffers
  ordinary := S.ordinary
  started := S.started
  before := S.before
  references := S.references
  logarithm_eq i l := by rw [paths]; exact S.logarithm_eq i l
  rate_eq i l := by rw [paths]; exact S.rate_eq i l
  usable := S.usable
  clear i p := by
    change ((A.test i).geometry.room (X.sign i) p).good (X.point i).re -
        ((A.test i).geometry.room (X.sign i) p).collarWidth (X.point i).re < signedHeight (X.sign i) (X.point i) → _
    rw [edge i p]
    exact S.clear i p
  threshold_rateGap := S.threshold_rateGap
  ready := S.ready
  angular := S.angular
  taylor := S.taylor
  seed := S.seed
  lifts i := by rw [paths]; exact S.lifts i
  real_lift := S.real_lift
  growth := S.growth
  growth_pos := S.growth_pos
  grows i r := by
    revert r
    rw [WindowFrameTrials.reading_input X paths room start i]
    change ∀ r : RepresentativeAt (C.logarithm (X.sign i) (X.band i) (X.band i))
      (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
      GrowthAt F ((C.logarithm (X.sign i) (X.band i) (X.band i)).value r.representative)
        (X.input i) (X.band i) S.growth ((A.test i).path.referenceLog (X.band i) (X.point i).re)
    rw [paths i]
    exact S.grows i

#print axioms WindowFrameTrials.reading
#print axioms WindowFrameServing.reading

end Hilbert16.CleanRoom
