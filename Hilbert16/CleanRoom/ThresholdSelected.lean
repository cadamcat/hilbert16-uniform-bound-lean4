import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.StartThreshold
import Hilbert16.CleanRoom.ThresholdBounds
/-! # Selected histories at the original numerical threshold -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StartThreshold

open Filter Set Hilbert16.Blueprint

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {C : PacketCore T F n b}
  {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
  {V : PacketAvailability C plan} {r : ℝ} (A B : SelectedHistoryFamily V r R)
  {s a : ℕ → ℝ}
  (cut : ∀ q, PacketTestStartRestriction (A.family.test q) (B.family.test q) (s q) (a q))

/-- Retain all the chosen histories of the later family but use
the original comparison thresholds. The two lists have exactly
the same expressions, so the common forward bounds still apply.
Source: `03-separation.tex:91–112,1211–1218`, `04-calculus.tex:46–77`. -/
def selected (next : ExpressionsKept A.family B.family) (back : ExpressionsKept B.family A.family) :
    SelectedHistoryFamily V r R where
  family := family A.family B.family cut
  evaluation := B.evaluation
  bounds := bounds A.family B.family cut B.evaluation back B.bounds
  history := B.history
  request := B.request
  tests := B.tests
  lifts := B.lifts
  forward := by
    intro H free listed
    apply B.forward H free
    intro e he
    obtain ⟨t,ht,eq⟩ := listed e he
    obtain ⟨u,hu,eq'⟩ := next t ht
    exact ⟨u,hu,eq.trans eq'⟩
  clock_split := A.clock_split
  controls := { B.controls with start := B.controls.start }
  anchors_far := B.anchors_far
  rate := B.rate

theorem selected_growth (next : ExpressionsKept A.family B.family)
    (back : ExpressionsKept B.family A.family)
    {g : PacketRequest m n k b → ℝ} (h : B.LabelGrowth g) :
    (selected A B cut next back).LabelGrowth g := by
  intro L le
  obtain ⟨H,listed,atH⟩ := h L le
  exact ⟨H,keeps A.family B.family cut back H listed,
    ⟨atH.raw_growth,atH.side_growth,atH.background_raw_growth,atH.background_raw_side⟩⟩

#print axioms selected
#print axioms selected_growth

end Hilbert16.CleanRoom.StartThreshold
