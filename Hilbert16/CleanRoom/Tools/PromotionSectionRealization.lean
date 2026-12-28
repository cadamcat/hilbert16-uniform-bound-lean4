import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PhysicalFloor
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PromotionPhysicalSectionWidth
import Hilbert16.CleanRoom.Tools.PromotionSectionDisplacement
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The realized floor on the selected lower section

The actual prescribed width equals the transverse absolute value
at the physical references. On the lower section its contraction
along the one-coordinate displacement gives the required numerical
floor comparison, with the original selected clock retained.
Source: `05-elimination.tex:120–135,233–252,593–605,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X L V I J : Endpoint source} {B : Segment X L V} {δ : NumericalWidth} (R : FloorPlan L)

/-- The selected numerical lower width, obtained by restriction of
the physically calibrated width, is a realization of the original
floor. No record perturbation enters the contraction. -/
theorem selected_physical_section_comparison (calculus : Packages.FormulaPacketClosure source)
    (h : SectionOf I J) (t : ℕ → ℕ) (ht : StrictMono t)
    (w : StageWidth I) (v : StageWidth J) (regular : w.Regular I)
    (read : ∀ x ∈ J.field.core.realDomain, v.current J x = w.current I (I.inputAt J h.2.2.2.1 x))
    (value : ∀ a, R.value a = v.current J (J.anchors.point (t a)))
    (physical : ∀ᶠ a in atTop, w.current I (I.anchors.point (I.indexAt J h.2.2.2.1 (t a))) =
      δ.value (B.clock (R.extension.subsequence a)))
    (transverse : ∀ᶠ a in atTop, |I.anchors.point (I.indexAt J h.2.2.2.1 (t a)) h.transverseIndex| =
      δ.value (B.clock (R.extension.subsequence a))) :
    ∀ᶠ a in atTop, dist (R.value a) (δ.value (B.clock (R.extension.subsequence a))) ≤
      δ.value (B.clock (R.extension.subsequence a)) / 2 := by
  let s := I.indexAt J h.2.2.2.1 ∘ t
  let x := I.anchors.point ∘ s
  let y := I.inputAt J h.2.2.2.1 ∘ J.anchors.point ∘ t
  have strict : StrictMono s := (Endpoint.indexAt_strictMono h.2.2.2.1).comp ht
  have track : Tracks I.anchors.point I.b x s := Tracks.self strict.tendsto_atTop I.anchors.ordinary_converges
  have inside : ∀ᶠ a in atTop, x a ∈ I.field.core.realDomain := Eventually.of_forall fun a => I.anchors.admissible (s a)
  have free : ∀ᶠ a in atTop, y a ∈ frozenSlice id x a := by
    apply Eventually.of_forall
    intro a j
    exact (h.zero_section_displacement (t a)).1 j
  have actual : ∀ᶠ a in atTop, w.current I (y a) = R.value a := by
    apply Eventually.of_forall
    intro a
    exact (read _ (J.anchors.admissible (t a))).symm.trans (value a).symm
  have shift : ∀ᶠ a in atTop, dist (y a) (x a) ≤ δ.value (B.clock (R.extension.subsequence a)) := by
    filter_upwards [transverse] with a ha
    exact ((h.zero_section_displacement (t a)).2.trans ha).le
  exact close_at_section calculus regular track inside free physical actual shift

theorem realizes_selected_physical_section (calculus : Packages.FormulaPacketClosure source)
    (h : SectionOf I J) (t : ℕ → ℕ) (ht : StrictMono t)
    (w : StageWidth I) (v : StageWidth J) (regular : w.Regular I)
    (read : ∀ x ∈ J.field.core.realDomain, v.current J x = w.current I (I.inputAt J h.2.2.2.1 x))
    (value : ∀ a, R.value a = v.current J (J.anchors.point (t a)))
    (physical : ∀ᶠ a in atTop, w.current I (I.anchors.point (I.indexAt J h.2.2.2.1 (t a))) =
      δ.value (B.clock (R.extension.subsequence a)))
    (transverse : ∀ᶠ a in atTop, |I.anchors.point (I.indexAt J h.2.2.2.1 (t a)) h.transverseIndex| =
      δ.value (B.clock (R.extension.subsequence a))) : R.Realizes B δ :=
  realizes_of_half (R.selected_physical_section_comparison calculus h t ht w v regular read value physical transverse)

#print axioms selected_physical_section_comparison
#print axioms realizes_selected_physical_section

end Hilbert16.CleanRoom.FloorPlan
