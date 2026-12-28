import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PromotionCutProfile
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.SelectedProfileAgreement
/-! # Generators and agreement of a calculation followed by a reading cut

The selected product cut keeps the scales of the final chart on the selected
product, which contains the selected anchors. So a generator moderate at the
final anchors along the clock of the calculation is moderate at the selected
anchors along the selected clock. A profile which agrees with the calculation
agrees with it followed by the cut, and a profile agrees with the chronological
suffix of a calculation and has the same generators there.
Source: `04-calculus.tex:223–241`, `05-elimination.tex:383–400,408–435,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

variable {X Y I E : Endpoint source}

/-- The generator tests depend only on the stage. -/
theorem generatorsAt_stage_congr (C : Segment X I E) {Z Z' : Endpoint source} (h : Z = Z')
    {ρ : ℕ → ℝ} {D : PrefixData I} : C.GeneratorsAt Z ρ D ↔ C.GeneratorsAt Z' ρ D := by
  subst h
  exact Iff.rfl

/-- The generator tests at the last boundary are those at the end. -/
theorem generatorsAt_last (C : Segment X I E) {ρ : ℕ → ℝ} {D : PrefixData I}
    (h : C.GeneratorsAt (C.stage C.changes.length) ρ D) : C.GeneratorsAt E ρ D :=
  (C.generatorsAt_stage_congr C.stage_last).mp h

/-- The suffix has the generator tests of the calculation. -/
theorem suffix_generatorsAt (C : Segment Y I E) {Z : Endpoint source} {ρ : ℕ → ℝ} {D : PrefixData I} :
    C.suffix.GeneratorsAt Z ρ D ↔ C.GeneratorsAt Z ρ D :=
  Iff.rfl

/-- A profile which agrees with a calculation agrees with its suffix. -/
theorem suffix_agrees (C : Segment Y I E) {D : PrefixData I} (h : D.agrees C) : D.agrees C.suffix :=
  h

set_option backward.isDefEq.respectTransparency false in
/-- A generator moderate at the end of a calculation is moderate at the end of
the calculation followed by a reading cut. -/
theorem GeneratorsAt.readingCut (V : Segment X I E) {ρ : ℕ → ℝ} {D : PrefixData I}
    (gen : V.GeneratorsAt E ρ D) {t : ℕ → ℕ} (ht : StrictMono t) {U : Set (Space E.n)}
    {W : Set (Space E.k)} (cut : Stage.cuttable E.slots U W)
    (points : ∀ a, E.anchors.point (t a) ∈ productSet U W) :
    (V.extend (E.readingSegment ht cut points)).GeneratorsAt (E.selectedCut ht cut points).endpoint ρ D := by
  let S := E.readingSegment ht cut points
  let Z := (E.selectedCut ht cut points).endpoint
  obtain ⟨h, same, mod⟩ := gen
  have inside : Inside (E.slots 0).core U W := cut.choose 0
  have sub : productSet U W ⊆ (E.slots 0).core.realDomain := inside.2.2.2
  have hscale : ∀ x ∈ productSet U W, (Z.slots 0).scale x = (E.slots 0).scale x := by
    intro x hx
    funext l
    unfold RealPacketField.scale
    rw [dif_pos (show x ∈ (Z.slots 0).core.realDomain from hx), dif_pos (sub hx)]
    rfl
  have sameIndex : I.indexAt Z (V.earlier.trans S.earlier) = I.indexAt E V.earlier ∘ t := by
    rw [Endpoint.indexAt_trans V.earlier S.earlier, (E.readingSegment_maps ht cut points).2]
  refine ⟨Or.inl rfl, same, fun γ mem => ?_⟩
  refine ((mod γ mem).comp_strictMono ht).congr (fun a => ?_) (fun a => ?_)
  · funext i
    rw [Endpoint.inputAt_refl, Endpoint.inputAt_refl]
    change (Z.slots 0).scale (E.anchors.point (t a)) (Fin.cast same i) =
      (E.slots 0).scale (E.anchors.point (t a)) (Fin.cast same i)
    rw [hscale _ (points a)]
  · change ρ (I.indexAt Z (V.earlier.trans S.earlier) a) = ρ ((I.indexAt E V.earlier ∘ t) a)
    rw [sameIndex]

end Segment

#print axioms Segment.generatorsAt_stage_congr
#print axioms Segment.generatorsAt_last
#print axioms Segment.suffix_generatorsAt
#print axioms Segment.suffix_agrees
#print axioms Segment.GeneratorsAt.readingCut

end Hilbert16.CleanRoom
