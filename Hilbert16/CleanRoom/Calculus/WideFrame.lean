import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # A chart whose frame is served over a whole far region

The logarithms and the backgrounds of a chart are defined on complex domains. A later cut of its real room
does not change them. The frame is wide when some packet with this frame, over a free room which contains a
whole far region, serves the frame and has slow real backgrounds. This property reads the frame alone.
Source: `02-flags.tex:33–71,305–322`; `04-calculus.tex:46–77,95–127,223–241,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The frame of a chart is served over a whole far region. -/
def WideFrame (C : PacketCore Tag F n b) : Prop := Nonempty (WideChart C)

/-- The frame of a chart is wide exactly when it has a served chart. -/
theorem wideFrame_iff_servedChart {C : PacketCore Tag F n b} : WideFrame C ↔ Nonempty (ServedChart C) := by
  refine ⟨fun ⟨V⟩ => ?_, fun ⟨V⟩ => ⟨V.toWideChart⟩⟩
  obtain ⟨mark, order, power, room, serves_at_power, first_mark⟩ := V.served
  exact ⟨{ V with mark, order, power, room, serves_at_power, first_mark }⟩

/-- The families which a served chart carries. They run over paths which follow the explicit rules down to the cut of
their tests (`02-flags.tex:286–336`), with a side power of at most that of the chart. Their reference backgrounds are the real backgrounds of the chart along the worked rays, and their
ordinary tests have the Taylor controls of the request.
Source: `02-flags.tex:305–336,659–697`; `04-calculus.tex:36–77,223–241,663–694,795–811`. -/
structure ServedChart.Carries {C : PacketCore Tag F n b} (V : ServedChart C) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) : Prop where
  tuned : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - W.backstep)
  side_power : ∀ i, (A.test i).geometry.sidePower ≤ V.power
  references : FrameReferences V.chart A
  taylor : Nonempty (OrdinaryTaylorControl A W.taylorOrder)

/-- The old form: the paths of a family which a served chart carries follow the tuned free rules. -/
theorem ServedChart.Carries.tunedRules {C : PacketCore Tag F n b} {V : ServedChart C} {W : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b W ι} (h : V.Carries A) (i : ι) : TunedFreeRules (A.test i).path :=
  (h.tuned i).tuned

/-- The chart carries the families through the targets which it serves.
Source: `04-calculus.tex:46–77,663–694,795–855`. -/
theorem ServedChart.carries_serving {C : PacketCore Tag F n b} (V : ServedChart C) {W : PacketRequest m n k b}
    {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}
    {near : Set (ComplexSpace n)} {X : FrameTrials V.chart near V.order A} (S : FrameServing V.chart V.mark V.power W X)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R₁.backstep))
    (rising : ∀ i l, MonotoneOn ((A.test i).path.referenceLog (F.freeNode l)) (Set.Ioi (A.test i).path.start)) :
    V.Carries S.actual :=
  ⟨fun i => S.explicitRules i (explicit i) (rising i), fun i => (S.side_power i).le, S.references, S.taylor⟩

/-- The wide frame reads the backgrounds, the logarithms and the real determination only.
Source: `04-calculus.tex:95–127,223–241`. -/
theorem WideFrame.of_frame {C D : PacketCore Tag F n b} (wide : WideFrame C) (background : D.background = C.background)
    (logarithm : D.logarithm = C.logarithm) (inside : D.realDomain ⊆ C.realDomain)
    (lift : ∀ x ∈ D.realDomain, D.realLift x = C.realLift x) : WideFrame D := by
  obtain ⟨W⟩ := wide
  exact ⟨{ W with
    background := W.background.trans background.symm
    logarithm := W.logarithm.trans logarithm.symm
    lift := fun x hx => (W.lift x (inside hx)).trans (lift x hx).symm }⟩

#print axioms wideFrame_iff_servedChart
#print axioms ServedChart.Carries.tunedRules
#print axioms ServedChart.carries_serving
#print axioms realBackground_at
#print axioms WideFrame.of_frame

end Hilbert16.CleanRoom
