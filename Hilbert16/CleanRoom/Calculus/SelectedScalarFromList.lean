import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.SelectedAnswerPrecision
import Hilbert16.CleanRoom.Calculus.SelectedReplyPrecision
import Hilbert16.CleanRoom.Calculus.SelectedScalarLaterPrecision
import Hilbert16.CleanRoom.Calculus.SelectedScalarPrecision
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.RequestRooms.AngularRooms
/-! # The rates of a later scalar from its selected list answer
Source: `03-separation.tex:91–112,1357–1392`; `04-calculus.tex:95–127,223–241`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- Select the actual later list answer first, then use its precision at the
angles read by the scalar continuation. -/
theorem ListAnswers.preciseLaterAt_scalar (P : ListAnswers V L G)
    (shape : ∀ e Q Q', Q.SameGrowthShape Q' → G e Q = G e Q')
    (precision : ∀ (a : P.Answer) (angles : Fin m → ℝ), (∀ j, 0 < angles j) →
      ∃ source join : Fin v → ℝ, (∀ e, 0 < source e ∧ 0 < join e) ∧ P.PreciseAt a angles source join)
    (e : Fin v) (a : (P.scalar shape rfl e).Answer) (R' : PacketRequest m n k b)
    (eps extra : Fin m → ℝ) (eps0 : ∀ j, 0 < eps j) (extra0 : ∀ j, 0 < extra j)
    (later : LaterRequestExtension ((P.scalar shape rfl e).working a) R')
    (fit : OrdinaryRoomFits (L e).core (((P.scalar shape rfl e).working a).withRoom R'.ordinary) R') :
    (P.scalar shape rfl e).PreciseLaterAt a R' eps extra := by
  classical
  rcases a with ⟨⟨a, O⟩, on, small, large⟩
  let R := ((P.working a).member e).withRoom O
  let Q := withPhase R' (R.backstep + 1)
  have extend : LaterRequestExtension R Q := withPhase_later _ later
  have original : LaterRequestExtension ((P.working a).member e) Q :=
    laterRequest_of_smallerRoom small large extend
  obtain ⟨next, on', each, joins, fits⟩ := P.later a {e} (ListRequest.common v Q) ⟨e, rfl⟩ on
    (by rintro e' (rfl : e' = e); exact original)
  obtain ⟨paid, nextExt⟩ := each e rfl
  have reqFits : OrdinaryRoomFits (L e).core (((P.working a).member e).withRoom Q.ordinary) Q :=
    withPhase_fits _ fit
  obtain ⟨room, member⟩ := fits (by rintro e' (rfl : e' = e); exact reqFits)
  let W := (P.working next).member e
  let angles j :=
    if j ∈ R.retainedJoins then eps j else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j)
  have positive (j : Fin m) : 0 < angles j := by
    dsimp [angles]
    split
    · exact eps0 j
    · exact lt_min (lt_min (W.maximumJoinEpsilon_positive j) (half_pos (eps0 j))) (extra0 j)
  obtain ⟨source, join, low, answer⟩ := precision next angles positive
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, beforeSmall, beforeLarge, _⟩ := extend.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, afterSmall, afterLarge, _⟩ := paid.refines
  have extension : LaterRequestExtension R W :=
    laterRequest_to_smallerRoom nextExt (afterSmall.trans beforeSmall) (afterLarge.trans beforeLarge)
  refine ⟨⟨⟨next, (P.working next).controls.ordinary⟩, on', Subset.rfl, Subset.rfl⟩,
    source e, join e, paid, extension, joins, room, member e rfl, (low e).1, (low e).2, ?_⟩
  intro A angular carried exactAngles flags
  let B : ControlledPacketTests F b (P.working next).controls ℕ := A.withItems (P.working next).controls
  have held : V.carrier.Carries B := ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  have single : P.On next (range fun _ : Fin 1 => e) :=
    P.on_subset next _ _ (range_subset_iff.mpr fun _ => mem_singleton e) on'
  exact (answer (fun _ : Fin 1 => e) single ℕ B angular held exactAngles (fun _ => flags)
    (fun _ _ _ => rfl) 1 one_pos).member 0

#print axioms ListAnswers.preciseLaterAt_scalar

end Hilbert16.CleanRoom.JointGrowth
