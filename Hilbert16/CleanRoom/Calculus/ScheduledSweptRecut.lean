import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledClassRecut
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledUnreservedClasses
import Hilbert16.CleanRoom.Calculus.SweptListRecut
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawListRecut
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
/-! # The source floor on a common product restriction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C} {U : Set (Space n)} {X : Set (Space k)}

/-- At the product restriction of a primitive library, all the old
thresholds and source rates still suffice. The columns use the old
sweeps and the packet evaluations on the restricted product.
Source: `04-calculus.tex:34–77,95–127,223–241,623–652`. -/
theorem MeasuredSweptList.recut (law : MeasuredSweptList V near order Y) (context : Inside C U X)
    (inside : ∀ i, Inside (Y i).core U X) (nonempty : X.Nonempty)
    (regime : Nonempty (PacketRegimeWitness (Hilbert16.CleanRoom.recut C U X context))) :
    MeasuredSweptList (V.recut context) near order (fun i => recutAtom (Y i) context (inside i)) := by
  obtain ⟨c, same⟩ := law.frame
  obtain ⟨G, shape, answers, short, initial, later⟩ := law.selected
  refine ⟨law.finite.recut context inside nonempty, law.one, law.windows, law.backgroundJets, law.common,
    regime,
    ⟨c, recut_congr same (inside c)⟩, G, shape, answers.recut context inside nonempty,
    short.recut context inside nonempty, answers.measuredInitial_recut context inside nonempty initial,
    answers.measuredLater_recut context inside nonempty later⟩

#print axioms MeasuredSweptList.recut

end Hilbert16.CleanRoom.JointGrowth
