import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedCeilingAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledInternalItems
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # The angular ceilings of the old working answers

For each active member impose a ceiling on the free angles at its
actual working order. Before selecting an answer, take the minimum
for the finite list and the finite range of possible orders. An
angle already retained by the parent is unchanged.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,223–241,494–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {S : PreparedListAnswerData V L G}
  (ceiling : Fin v → ℕ → Fin m → ℝ)

theorem commonCeiling (positive : ∀ i t j, 0 < ceiling i t j) (B : ℕ) :
    ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧ ∀ i t, t ≤ B → ∀ j, cap j ≤ ceiling i t j := by
  let keys := (Finset.univ : Finset (Fin v)) ×ˢ Finset.range (B + 1)
  let cap := fun j => keys.fold min 1 fun x => ceiling x.1 x.2 j
  refine ⟨cap, fun j => (Finset.lt_fold_min _).mpr ⟨one_pos, fun x _ => positive x.1 x.2 j⟩, ?_⟩
  intro i t bound j
  exact (Finset.fold_min_le _).mpr (Or.inr ⟨(i, t), Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.lt_succ_of_le bound)⟩, le_rfl⟩)

def belowFree (S : PreparedListAnswerData V L G) (ceiling : Fin v → ℕ → Fin m → ℝ) :
    PreparedListAnswerData V L G where
  Answer := S.Answer
  working := S.working
  On a P := S.On a P ∧ ∀ e ∈ P, let O := (S.working a).controls
    ∀ j ∉ O.retainedJoins, O.maximumJoinEpsilon j ≤ ceiling e (max O.jetOrder O.taylorOrder) j
  on_subset a P Q sub on := ⟨S.on_subset a P Q sub on.1, fun e he => on.2 e (sub he)⟩
  cuts a e on := S.cuts a e on.1
  cuts_canonical a e on := S.cuts_canonical a e on.1
  ordinary a e on := S.ordinary a e on.1
  fits a e on := S.fits a e on.1
  good := S.good
  reserve := S.reserve
  reserve_nonnegative := S.reserve_nonnegative
  reply a _ index on := S.reply a index on.1

theorem ShortWindows.belowFree (short : S.ShortWindows) : (S.belowFree ceiling).ShortWindows where
  fits := short.fits
  orders := short.orders
  reply a _ index on := short.reply a index on.1

theorem FullFloor.belowFree {a : S.Answer} {part : Set (Fin v)} {r : ℝ} {pos : 0 < r}
    (paid : S.FullFloor a part r pos) : (S.belowFree ceiling).FullFloor a part r pos :=
  fun family _ index on => paid family index on.1

theorem UniformFloors.belowFree (positive : ∀ i t j, 0 < ceiling i t j)
    (measured : S.UniformFloors) : (S.belowFree ceiling).UniformFloors where
  initial R := by
    obtain ⟨cls, r, pos, select⟩ := measured.initial R
    obtain ⟨cap, low, all⟩ := commonCeiling ceiling positive cls.orderBound
    have serve : ∀ Q, R.SameBeforeCeiling Q → (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ cls.ceiling j) →
        ∃ a W, (S.belowFree ceiling).On a univ ∧ (∀ e, (S.working a).member e = W) ∧
          LaterRequestExtension Q W ∧ W.retainedJoins = Q.retainedJoins ∧ cls.room ⊆ W.ordinary.larger ∧
          W.jetOrder ≤ cls.orderBound ∧ W.taylorOrder ≤ cls.orderBound ∧ cls.model.SameBeforeCeiling W ∧
          S.reserve a ≤ cls.reserveBound ∧ S.FullFloor a univ r pos := by
      intro Q same under
      let U := Q.lowerAnglesOutside Q.retainedJoins cap low
      have move : LaterRequestExtension Q U :=
        ⟨(pays_lowerAnglesOutside _ _ _ _).refines,
          fun j hj => (lowerAnglesOutside_of_mem Q _ cap low hj).ge, fun _ h => h, le_rfl, le_rfl,
          fun _ h fresh => (fresh h).elim, fun _ h _ => h⟩
      obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, floor⟩ :=
        select U (same.trans (lowerAnglesOutside_sameBeforeCeiling _ _ _ _))
          (fun j hj => ((refines_iff.mp move.1).1.angle j).trans (under j hj))
      refine ⟨a, W, ⟨on, ?_⟩, common, laterExtension_trans move advance, joins, fits, jet, taylor, shaped,
        reserve, floor False.elim⟩
      intro i _ O j free
      change ((S.working a).member i).maximumJoinEpsilon j ≤
        ceiling i (max ((S.working a).member i).jetOrder ((S.working a).member i).taylorOrder) j
      change j ∉ ((S.working a).member i).retainedJoins at free
      rw [common i, joins] at free
      rw [common i]
      exact ((refines_iff.mp advance.1).1.angle j).trans
        ((lowerAnglesOutside_of_not_mem Q _ cap low free).trans (all i _ (max_le jet taylor) j))
    refine ⟨⟨cls.ceiling, cls.ceiling_positive, cls.room, cls.room_open, cls.room_contains, cls.orderBound,
      cls.model, cls.reserveBound, cls.reserve_nonnegative, ?_⟩, r, pos, ?_⟩
    · intro Q same under
      obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, _⟩ := serve Q same under
      exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve⟩
    · intro Q same under
      obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, floor⟩ := serve Q same under
      exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, fun _ => floor.belowFree ceiling⟩
  later a part some on R₀ T := by
    obtain ⟨B, r, pos, select⟩ := measured.later a part some on.1 R₀ T
    obtain ⟨cap, low, all⟩ := commonCeiling ceiling positive B
    refine ⟨B, r, pos, ?_⟩
    intro R joins items jet taylor advance held entries
    let J := (S.working a).controls.retainedJoins
    let Q : ListRequest m n k v b := ⟨R.controls.lowerAnglesOutside J cap low, R.items⟩
    obtain ⟨x, ⟨active, paid, equal, keep⟩, floor, orders⟩ :=
      select Q joins items jet taylor (fun e he => later_lowerAnglesOutside (advance e he) cap low)
        (fun e he => (held e he).reitem Q.controls) (fun e he j hj => entries e he j hj)
    refine ⟨x, ⟨⟨active, ?_⟩, fun e he =>
      ⟨(pays_lowerAnglesOutside (R.member e) J cap low).trans (paid e he).1, (paid e he).2⟩,
      equal, keep⟩, floor.belowFree ceiling, orders⟩
    intro i hi O j free
    have prev : j ∉ J := fun h => free ((paid i hi).2.1.2.1 h)
    exact ((refines_iff.mp (paid i hi).1.refines).1.angle j).trans
      ((lowerAnglesOutside_of_not_mem R.controls J cap low prev).trans (all i _ (max_le orders.1.1 orders.1.2) j))

#print axioms commonCeiling
#print axioms belowFree
#print axioms ShortWindows.belowFree
#print axioms UniformFloors.belowFree

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
