import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.WeightedCurves.SweptListedLaw
/-! # The swept answers on a common real product room -/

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

end Hilbert16.CleanRoom.JointGrowth
