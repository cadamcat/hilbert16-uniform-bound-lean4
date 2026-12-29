import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.AngularPreparedNegativeLabel
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.AngularPreparedNativeWindowDatum
import Hilbert16.CleanRoom.Calculus.PreparedRouteCanonicalRecord
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.WindowWorkingNegativeConfiguration
import Hilbert16.CleanRoom.Calculus.AngularOwnAnswerReceipt
import Hilbert16.CleanRoom.Calculus.FixedCutLabelValues
import Hilbert16.CleanRoom.Calculus.AngularScheduledRoomTransport
/-! # The initial answer of a finite label schedule

The working cut of the selected list occurrence is fixed before the
finite schedule is fitted to a bounded chart service.
Source: 03-separation.tex:91–112,142–147,1211–1224;
04-calculus.tex:34–77,199–241,505–534.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K} {L : Fin v → FrameAtom K}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- Select the seed of the actual scalar occurrence using only the
finite list's initial selector and the germ neighbourhood. -/
theorem PreparedListAnswers.exists_finiteScalarSeed (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (R : PacketRequest m n k b) {near : Set (ComplexSpace n)} (opened : IsOpen near) (centre : Blueprint.complexify b ∈ near) :
    let P := S.scalar (X := V.carrier) shape rfl e
    ∃ a : P.Answer, PaysFiniteRequest R (P.working a) ∧ (P.working a).retainedJoins = R.retainedJoins ∧
      (P.working a).ordinary.larger ⊆ near ∧ 10 ≤ (P.working a).taylorOrder := by
  dsimp only
  let P := S.scalar (X := V.carrier) shape rfl e
  obtain ⟨U, paidU, joinsU, insideU, orderU, _⟩ :=
    exists_paidRequestIn R opened centre (fun _ => 1) (fun _ => one_pos)
  obtain ⟨ceiling, positive, initial⟩ := S.initial U
  obtain ⟨_, _, _, _, _, serve⟩ := initial U (PacketRequest.SameItems.refl U)
  obtain ⟨a, W, on, same, later, joins, _, _, _, _⟩ :=
    serve (U.lowerAngles ceiling positive) (U.sameBeforeCeiling_lowerAngles ceiling positive)
      (fun j _ => U.lowerAngles_below ceiling positive j)
  let selected : P.Answer :=
    ⟨(a, (S.working a).controls.ordinary), S.on_subset a _ _ (subset_univ _) on, Subset.rfl, Subset.rfl⟩
  have read : P.working selected = W := same e
  have payment : PaysFiniteRequest U W := (U.pays_lowerAngles ceiling positive).trans (pays_of_later later)
  refine ⟨selected, ?_⟩
  rw [read]
  exact ⟨paidU.trans payment, joins.trans joinsU,
    payment.refines.2.2.2.2.2.2.2.2.2.2.2.2.1.trans insideU,
    orderU.trans payment.refines.2.2.2.2.2.2.2.2.2.1⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
