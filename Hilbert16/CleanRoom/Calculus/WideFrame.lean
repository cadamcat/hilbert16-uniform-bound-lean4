import Hilbert16.CleanRoom.Calculus.ChartFrame
/-! # A chart whose frame is served over a whole far region

The logarithms and the backgrounds of a chart are defined on complex domains. A later cut of its real room
does not change them. The frame is wide when some packet with this frame, over a free room which contains a
whole far region, serves the frame and has slow real backgrounds. This property reads the frame alone.
Source: `02-flags.tex:33–71,305–322`; `04-calculus.tex:46–77,95–127,223–241,663–694`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The frame of a chart is served over a whole far region. -/
def WideFrame (C : PacketCore Tag F n b) : Prop := Nonempty (WideChart C)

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

end Hilbert16.CleanRoom
