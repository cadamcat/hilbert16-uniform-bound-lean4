import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameLead
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftAtAnswer
/-! # The bounded point lift in the ordinary room of the chosen answer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C}
  {near near' : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

/-- The same finite real estimate reads strips in a smaller ordinary
neighbourhood. -/
theorem WindowBackgroundsIn.on_subset {J : ℕ} (h : WindowBackgroundsIn C near J) (fit : near' ⊆ near) :
    WindowBackgroundsIn C near' J := by
  obtain ⟨jets, read⟩ := h
  refine ⟨jets, fun {n₁} {b₁} {R₁} {ι} A jet taylor tuned O box compact nearBox range slow => ?_⟩
  exact read A jet taylor tuned O box compact (nearBox.trans fit) range slow

/-- The bounded initial family is tracked inside the actual answer's
ordinary room. The original frame lead and request are used.
Source: `03-separation.tex:91–112,142–172,1211–1299`; `04-calculus.tex:46–77,695–817`. -/
theorem windowTrackedLiftThrough_of_localFrameService_withGeometry (P : OwnAnswers V growth) (a : P.answers.Answer)
    (regime : PacketRegimeWitness C₀) {depth : RayDepth V.chart} {side lead : ℝ} {jets : ℕ}
    (service : WindowServesRoomsAt V.chart V.mark V.order V.power near depth jets (P.answers.working a) side lead)
    (lead0 : 0 ≤ lead) (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (within : (P.answers.working a).ordinary.larger ⊆ near) (room : RealNeighbourhood V.chart near)
    (outputTaylor : 10 ≤ (P.answers.working a).taylorOrder) :
    WindowTrackedLiftThroughWithGeometry P (P.answers.working a).ordinary.larger a := by
  let R := P.answers.working a
  have served : WindowServesRoomsAt V.chart V.mark V.order V.power R.ordinary.larger depth jets R side lead :=
    service.raiseLead le_rfl within
  have localRoom : RealNeighbourhood V.chart R.ordinary.larger :=
    ⟨R.ordinary.larger_open, R.ordinary.closure_inside (subset_closure R.ordinary.contains_germ),
      fun x hx => room.real x (within hx)⟩
  exact windowTrackedLiftThrough_of_frameService_withGeometry P a regime served lead0 (backgrounds.on_subset within)
    Subset.rfl localRoom outputTaylor

/-- The first lift restricted to the ordinary room of the chosen answer. -/
theorem windowTrackedLiftThrough_of_localFrameService (P : OwnAnswers V growth) (a : P.answers.Answer)
    (regime : PacketRegimeWitness C₀) {depth : RayDepth V.chart} {side lead : ℝ} {jets : ℕ}
    (service : WindowServesRoomsAt V.chart V.mark V.order V.power near depth jets (P.answers.working a) side lead)
    (lead0 : 0 ≤ lead) (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (within : (P.answers.working a).ordinary.larger ⊆ near) (room : RealNeighbourhood V.chart near)
    (outputTaylor : 10 ≤ (P.answers.working a).taylorOrder) :
    WindowTrackedLiftThrough P (P.answers.working a).ordinary.larger a :=
  WindowTrackedLiftThroughWithGeometry.forget P _ a
    (windowTrackedLiftThrough_of_localFrameService_withGeometry P a regime service lead0 backgrounds within room outputTaylor)

#print axioms WindowBackgroundsIn.on_subset
#print axioms windowTrackedLiftThrough_of_localFrameService_withGeometry
#print axioms windowTrackedLiftThrough_of_localFrameService

end Hilbert16.CleanRoom.JointGrowth
