import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawListRecut
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptListedLaw
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.RequestRooms.AngularRooms
/-! # The swept answers on a common real product room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open private productOfInside from Hilbert16.CleanRoom.Tools.JointLawGrowthRecut

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {U : Set (Space n)} {X : Set (Space k)}

/-- The selected answers on the smaller real product room keep their
actual short windows and the evaluations on them.
Source: `03-separation.tex:91–112,149–172` and
`04-calculus.tex:46–77,95–127,223–241`. -/
theorem ListAnswers.ShortWindows.recut {S : ListAnswers V Y G} (short : S.ShortWindows)
    (context : Inside C U X) (inside : ∀ i, Inside (Y i).core U X) (nonempty : X.Nonempty) :
    (S.recut context inside nonempty).ShortWindows where
  fits a := short.fits a.1
  orders a := short.orders a.1
  reply a _ index on ι A angular carried seed lifts δ positive := by
    let room (i : Fin v) : ProductRoom (Y i).core := productOfInside (inside i) nonempty
    have old := short.reply a.1 index on ι A angular
      ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
      (fun e i => (room (index e)).ofFlagEval (seed e i)) lifts δ positive
    exact old.product (productOfInside context nonempty) (fun e => room (index e)) fun _ => rfl

/-- On the common smaller real room the swept list uses its original
finite service and the restricted answers, with the supplied anchor regime.
Source: `03-separation.tex:91–112` and `04-calculus.tex:46–77,223–241`. -/
theorem SweptListedLaw.recut (law : SweptListedLaw C Y) (context : Inside C U X)
    (inside : ∀ i, Inside (Y i).core U X) (nonempty : X.Nonempty)
    (regime : Nonempty (PacketRegimeWitness (Hilbert16.CleanRoom.recut C U X context))) :
    SweptListedLaw (Hilbert16.CleanRoom.recut C U X context)
      (fun i => recutAtom (Y i) context (inside i)) := by
  obtain ⟨V, near, order, finite, one, _, ⟨c, same⟩, G, shape, answers, short⟩ := law
  have head : (recutAtom (Y c) context (inside c)).core = Hilbert16.CleanRoom.recut C U X context :=
    recut_congr same (inside c)
  exact ⟨V.recut context, near, order, finite.recut context inside nonempty, one, regime,
    ⟨c, head⟩, G, shape, answers.recut context inside nonempty, short.recut context inside nonempty⟩

#print axioms ListAnswers.ShortWindows.recut
#print axioms SweptListedLaw.recut

end Hilbert16.CleanRoom.JointGrowth
