import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BoundedStripReadback
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Numerical controls of a prepared bounded strip

Selecting members, advancing their starting points, and reading the
selected finite request all retain the controls of the original family.
Source: 03-separation.tex:91–112,142–147,1335–1392;
04-calculus.tex:46–77,735–787,795–817.
-/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι κ : Type}
  {A : ControlledPacketTests F b W ι} {K : ComplexPathLiftControl} {H : RateThreshold m} {side : ℝ}

/-- The bounds of the family itself control all selected members with a
side weight below the chosen bound. -/
theorem WithinControls.of_sideBound (weight : ∀ i, (A.test i).geometry.sideWeight ≤ side) :
    WithinControls A ⟨A.commonBound, A.commonBound_positive, A.smallJets, A.geometry_error, A.polylogBound, A.bufferBound⟩
      A.threshold side := by
  exact ⟨fun _ h => h, le_rfl, fun _ _ => le_rfl, fun _ => le_rfl,
    fun i => ⟨A.polylog_bound i, A.buffer_bound i, weight i⟩⟩

/-- A selected family keeps the common comparison list and moduli. -/
theorem WithinControls.select (within : WithinControls A K H side) (index : κ → ι) :
    WithinControls (A.reindex index) K H side :=
  ⟨within.1, within.2.1, within.2.2.1, within.2.2.2.1, fun q => within.2.2.2.2 (index q)⟩

/-- The later starting points keep every bound in the controls. -/
theorem WithinControls.on_start_restriction (within : WithinControls A K H side)
    {s a : ι → ℝ} (cut : ControlledPacketStartRestriction A s a) :
    WithinControls cut.family K H side := by
  obtain ⟨threshold, bound, jets, error, geometry⟩ := within
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cut.threshold]
    exact threshold
  · rw [cut.commonBound]
    exact bound
  · rw [cut.smallJets]
    exact jets
  · rw [cut.geometry_error]
    exact error
  · intro i
    rw [(cut.tests i).polylogPower, (cut.tests i).bufferPower, (cut.tests i).sideWeight]
    exact geometry i

/-- Dropping the extra comparisons leaves the same bounds and side
weights on the literal tests. -/
theorem WithinControls.rateFamily (within : WithinControls A K H side) :
    WithinControls (RateFamily.rateFamily A) K H side :=
  ⟨fun e h => within.1 ((rateGapThreshold_shape A h).2),
    within.2.1, within.2.2.1, within.2.2.2.1, within.2.2.2.2⟩

/-- Reading the shorter request keeps the numerical controls of the
earlier family on its own selected tests. -/
theorem WithinControls.weaken (within : WithinControls A K H side)
    (fit : R.Refines W) (order : R.taylorOrder = W.taylorOrder) :
    WithinControls (A.weaken fit order) K H side :=
  within

/-- An interpolation strip has a common derivative bound on its entire
forward ordinary domain. -/
theorem WindowTrackedPath.boundedTestStrips {V : ServedChart C} {near : Set (ComplexSpace n)}
    {O : StripTests n b ι} {box : Set (ComplexSpace n)} (tracked : WindowTrackedPath V near A O box) :
    BoundedTestStrips A.test := by
  refine ⟨O.width, O.bound, O.width_positive, O.bound_positive.le, fun i z _ narrow => ?_⟩
  rw [tracked.ordinary i, O.test_domain, O.test_value]
  exact ⟨narrow, O.slope_bound i z narrow⟩

#print axioms WithinControls.of_sideBound
#print axioms WithinControls.select
#print axioms WithinControls.on_start_restriction
#print axioms WithinControls.rateFamily
#print axioms WithinControls.weaken
#print axioms WindowTrackedPath.boundedTestStrips

end Hilbert16.CleanRoom
