import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Rate and gap comparisons for old strip trials

The derivative bound of the ordinary strip gives room growth on every
forward room. The old trial can therefore be used with just its numerical
rate and gap comparisons, retaining the inputs and marks.
Source: `02-flags.tex:581–630`; `04-calculus.tex:46–77,101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁} {W : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b₁ R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
  {near : Set (ComplexSpace n)} {order : ℕ} {X : FrameTrials C near order A}

theorem FrameServing.strip_room_growth (S : FrameServing C mark power W X) (H : RateThreshold m) :
    OrdinaryRoomGrowth S.actual.test H := by
  refine OrdinaryRoomGrowth.of_deriv_bound S.actual.test H 8 S.buffers X.tests.bound (fun i sign j z hz _ _ => ?_)
  have domain := ((S.actual.test i).room_ordinary_range hz).1
  rw [S.ordinary i, X.tests.test_domain] at domain
  rw [S.ordinary i, X.tests.test_value]
  exact X.tests.slope_bound i z domain

/-- Use the same served strips and marks with only numerical flag comparisons. -/
def FrameServing.rateGapOnly (S : FrameServing C mark power W X) : FrameServing C mark power W X := by
  classical
  let actual := rateGapInput S.actual ⟨[]⟩ CommonFar.nil (S.strip_room_growth ⟨[]⟩)
  refine { S with actual := actual, ready := fun i e he rates => ?_, taylor := S.taylor.map (fun T => { T with }) }
  have hd : e ∈ S.actual.threshold.comparisons := by
    change e ∈ [] ++ S.actual.threshold.comparisons.filter (fun v => decide (RateGapExpression v.1)) at he
    exact (List.mem_filter.mp (by simpa only [List.nil_append] using he)).1
  exact S.ready i e hd rates

theorem FrameServing.rateGapOnly_rates (S : FrameServing C mark power W X) :
    CommonFar S.rateGapOnly.actual S.rateGapOnly.actual.threshold :=
  rateGapInput_rates S.actual CommonFar.nil (S.strip_room_growth ⟨[]⟩)

#print axioms FrameServing.strip_room_growth
#print axioms FrameServing.rateGapOnly
#print axioms FrameServing.rateGapOnly_rates

end Hilbert16.CleanRoom
