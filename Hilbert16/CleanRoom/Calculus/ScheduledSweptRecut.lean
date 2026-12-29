import Hilbert16.CleanRoom.Calculus.ScheduledClassRecut
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
/-! # The source floor on a common product restriction -/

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

end Hilbert16.CleanRoom.JointGrowth
