import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPrescribedChildReply
import Hilbert16.CleanRoom.Calculus.AngularSelectedWindowAngles
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRaySamplesWithSide
import Hilbert16.CleanRoom.Calculus.WindowRoomRaysWithSide
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
/-! # The prescribed rays of the selected word frame

At each selected answer its actual room service supplies a ray family at
any positive vector below the answer's angular bounds. The side weight
and history length are fixed before the tracked family.
Source: 02-flags.tex:581–634; 03-separation.tex:91–112,142–147;
04-calculus.tex:34–77,223–241,663–694,795–855.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- The window fixes its history length before the numerical angles
and the side weight. All these admissions use the same calibration. -/
theorem raySamples_fixedHistory_of_localWindow
    (V : ServedChart C) {near : Set (ComplexSpace n)} (room : RealNeighbourhood V.chart near)
    (regime : PacketRegimeWitness C) (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (W model : PacketRequest m n k b) (sameClass : model.SameBeforeCeiling W)
    {depth : RayDepth V.chart} {jets : ℕ}
    (service : WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets model)
    : ∃ history : ℝ, 0 ≤ history ∧
      ∀ (angle : Fin m → ℝ) (sideFloor : ℝ), (∀ j, 0 < angle j) →
        (∀ j, angle j ≤ model.maximumJoinEpsilon j) → (∀ j, angle j ≤ W.maximumJoinEpsilon j) →
      ∃ weight : ℝ, sideFloor ≤ weight ∧
      ∀ {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
        {O : StripTests n b ι} {box : Set (ComplexSpace n)},
        R.backstep < W.backstep → box ⊆ W.ordinary.larger →
        WindowTrackedPath V near A O box →
        WindowRaySamplesAtAngles V near W angle history weight A O box := by
  obtain ⟨lead, lead0, rooms⟩ := service
  let history := lead + 1 + 1
  have history0 : 0 ≤ history := by dsimp only [history]; linarith
  refine ⟨history, history0, fun angle sideFloor positive modelCap below => ?_⟩
  let Q : PacketRequest m n k b := ({ W with
    maximumJoinEpsilon := angle
    maximumJoinEpsilon_positive := positive } : PacketRequest m n k b).raiseSideWeight sideFloor
  have same : W.SameBeforeCeiling Q :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨weight, serves⟩ := rooms Q (sameClass.trans same) modelCap
  refine ⟨max weight sideFloor, le_max_right _ _, fun {R ι A O box} later within tracked => ?_⟩
  obtain ⟨far, common, rays, weightBound⟩ := windowRoomRays_of_explicitAtWithSide room lead0
    serves backgrounds V.room regime A later tracked.explicit O box tracked.compact tracked.inside within
    tracked.range tracked.slow
  have fit : W.Refines Q :=
    ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_max_left _ _,
      below,
      fun _ h => h, subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩
  exact WindowRaySamplesAtAngles.of_weaken fit rfl rfl
    (tracked.samples_of_raysWithSide history0 common rays (fun i => (weightBound i).trans (le_max_left _ _)))

#print axioms raySamples_fixedHistory_of_localWindow

/-- A window calibrated below the answer's angular bounds serves the
prescribed vector on the original admission. The bounded-window room
is used only for the strip of this step. -/
theorem raySamples_atVector_of_localWindow
    (V : ServedChart C) {near : Set (ComplexSpace n)} (room : RealNeighbourhood V.chart near)
    (regime : PacketRegimeWitness C) (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (W model : PacketRequest m n k b) (sameClass : model.SameBeforeCeiling W)
    {depth : RayDepth V.chart} {jets : ℕ}
    (service : WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets model)
    (angle : Fin m → ℝ) (sideFloor : ℝ) (positive : ∀ j, 0 < angle j)
    (modelCap : ∀ j, angle j ≤ model.maximumJoinEpsilon j)
    (below : ∀ j, angle j ≤ W.maximumJoinEpsilon j) :
    ∃ history weight : ℝ, 0 ≤ history ∧ sideFloor ≤ weight ∧
      ∀ {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
        {O : StripTests n b ι} {box : Set (ComplexSpace n)},
        R.backstep < W.backstep → box ⊆ W.ordinary.larger →
        WindowTrackedPath V near A O box →
        WindowRaySamplesAtAngles V near W angle history weight A O box := by
  obtain ⟨history, history0, select⟩ :=
    raySamples_fixedHistory_of_localWindow V room regime backgrounds W model sameClass service
  obtain ⟨weight, above, serve⟩ := select angle sideFloor positive modelCap below
  exact ⟨history, weight, history0, above, serve⟩

/-- The selected word frame supplies fresh contours at the prescribed
vector, keeping the complete working room of its actual answer. -/
theorem PreparedWindowWordFrame.raySamples_atVector_withSideFloor (P : PreparedWindowWordFrame C growth)
    (a : P.answers.Answer) (angle : Fin m → ℝ) (sideFloor : ℝ) (positive : ∀ j, 0 < angle j)
    (below : ∀ j, angle j ≤ (P.answers.admission a).maximumJoinEpsilon j) :
    ∃ history weight : ℝ, 0 ≤ history ∧ sideFloor ≤ weight ∧
      ∀ {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
        {O : StripTests n b ι} {box : Set (ComplexSpace n)},
        R.backstep < (P.answers.admission a).backstep → box ⊆ (P.answers.admission a).ordinary.larger →
        WindowTrackedPath P.chart P.near A O box →
        WindowRaySamplesAtAngles P.chart P.near (P.answers.admission a) angle history weight A O box := by
  let W := P.answers.admission a
  obtain ⟨order, jet, taylor, capped⟩ := P.below a
  obtain ⟨depth, jets, serves⟩ := P.window order W jet taylor capped
  exact raySamples_atVector_of_localWindow P.chart P.service.neighbourhood P.regime P.backgrounds
    W W (PacketRequest.SameBeforeCeiling.refl W) serves angle sideFloor positive below below

/-- The selected word frame supplies fresh contours at the prescribed
vector, keeping the complete working room of its actual answer. -/
theorem PreparedWindowWordFrame.raySamples_atVector (P : PreparedWindowWordFrame C growth)
    (a : P.answers.Answer) (angle : Fin m → ℝ) (positive : ∀ j, 0 < angle j)
    (below : ∀ j, angle j ≤ (P.answers.admission a).maximumJoinEpsilon j) :
    ∃ history weight : ℝ, 0 ≤ history ∧
      ∀ {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
        {O : StripTests n b ι} {box : Set (ComplexSpace n)},
        R.backstep < (P.answers.admission a).backstep → box ⊆ (P.answers.admission a).ordinary.larger →
        WindowTrackedPath P.chart P.near A O box →
        WindowRaySamplesAtAngles P.chart P.near (P.answers.admission a) angle history weight A O box := by
  obtain ⟨history, weight, nonnegative, _, serve⟩ :=
    PreparedWindowWordFrame.raySamples_atVector_withSideFloor P a angle (P.answers.admission a).minimumSideWeight positive below
  exact ⟨history, weight, nonnegative, serve⟩

#print axioms raySamples_atVector_of_localWindow
#print axioms PreparedWindowWordFrame.raySamples_atVector_withSideFloor
#print axioms PreparedWindowWordFrame.raySamples_atVector

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
