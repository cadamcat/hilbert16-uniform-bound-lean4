import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.RequestRooms.AngularRooms
/-! # Answers below one ceiling at the retained joins

The weaker form of one ceiling before the orders (`RetainedCeilingRooms`): the angles of the retained joins lie below one
common ceiling, the other angles below a ceiling which may depend on the bound of the orders. Rooms below one ceiling
(`OneCeilingRooms`) have this form. The answers of a scalar stay below such ceilings through every later request when the
orders of the later answers are bounded before their angles: the later request keeps the angles of the old joins, which
lie below the common ceiling, and its other angles are lowered to the ceilings of the bound. A later answer after a join
whose orders rise has to lower its free angles to the ceiling of its new orders, so the bound is asked at every answer,
not only at the joinless ones (`ScalarAnswers.JoinlessLaterBounded`).
Source: `03-separation.tex:91–112,132–147,191–204`; `04-calculus.tex:34–39,223–231,494–537,528–534,660–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {growth : PacketRequest m n k b → ℝ}

/-- The rooms of the service in one neighbourhood of the ordinary point with one depth and one positive ceiling of the
angles of the retained joins, and, for each bound of the orders, one positive ceiling of the other angles and one number
of jets for all finite requests with orders at most the bound and angles below these ceilings. -/
def RetainedCeilingRooms (V : ServedChart C) (near : Set (ComplexSpace n)) : Prop :=
  ∃ depth : RayDepth V.chart, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧ ∀ T : ℕ, ∃ (free : Fin m → ℝ) (jets : ℕ),
    (∀ j, 0 < free j) ∧ ∀ W : PacketRequest m n k b, W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j ∈ W.retainedJoins, W.maximumJoinEpsilon j ≤ ceiling j) →
      (∀ j, j ∉ W.retainedJoins → W.maximumJoinEpsilon j ≤ free j) →
        ServesRoomsWith V.chart V.mark V.order V.power near depth jets W

/-- Rooms below one ceiling are rooms below one ceiling at the retained joins. -/
theorem OneCeilingRooms.retainedCeilingRooms {V : ServedChart C} {near : Set (ComplexSpace n)}
    (one : OneCeilingRooms V near) : RetainedCeilingRooms V near := by
  obtain ⟨depth, ceiling, positive, serve⟩ := one
  refine ⟨depth, ceiling, positive, fun T => ?_⟩
  obtain ⟨jets, served⟩ := serve T
  refine ⟨ceiling, jets, positive, fun W jet taylor retained free => served V.power V.room le_rfl W jet taylor fun j => ?_⟩
  by_cases h : j ∈ W.retainedJoins
  · exact retained j h
  · exact free j h

/-- A request below one ceiling at its retained joins and, elsewhere, below the ceiling of a bound of its orders. -/
def BelowRetainedCeilings (ceiling : Fin m → ℝ) (free : ℕ → Fin m → ℝ) (W : PacketRequest m n k b) : Prop :=
  ∃ T : ℕ, W.jetOrder ≤ T ∧ W.taylorOrder ≤ T ∧ (∀ j ∈ W.retainedJoins, W.maximumJoinEpsilon j ≤ ceiling j) ∧
    ∀ j, j ∉ W.retainedJoins → W.maximumJoinEpsilon j ≤ free T j

/-- The same request with its angles outside a set of bands lowered to a positive ceiling. -/
def _root_.Hilbert16.Blueprint.PacketRequest.lowerAnglesOutside (R : PacketRequest m n k b) (J : Finset (Fin m))
    (c : Fin m → ℝ) (positive : ∀ j, 0 < c j) : PacketRequest m n k b :=
  { R with
    maximumJoinEpsilon := fun j => if j ∈ J then R.maximumJoinEpsilon j else min (R.maximumJoinEpsilon j) (c j)
    maximumJoinEpsilon_positive := fun j => by
      show 0 < (if j ∈ J then R.maximumJoinEpsilon j else min (R.maximumJoinEpsilon j) (c j))
      by_cases h : j ∈ J
      · rw [if_pos h]
        exact R.maximumJoinEpsilon_positive j
      · rw [if_neg h]
        exact lt_min (R.maximumJoinEpsilon_positive j) (positive j) }

section Lowered

variable (R : PacketRequest m n k b) (J : Finset (Fin m)) (c : Fin m → ℝ) (positive : ∀ j, 0 < c j)

theorem lowerAnglesOutside_le (j : Fin m) :
    (R.lowerAnglesOutside J c positive).maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j := by
  show (if j ∈ J then R.maximumJoinEpsilon j else min (R.maximumJoinEpsilon j) (c j)) ≤ _
  by_cases h : j ∈ J
  · rw [if_pos h]
  · rw [if_neg h]
    exact min_le_left _ _

theorem lowerAnglesOutside_of_mem {j : Fin m} (h : j ∈ J) :
    (R.lowerAnglesOutside J c positive).maximumJoinEpsilon j = R.maximumJoinEpsilon j :=
  if_pos h

theorem lowerAnglesOutside_of_not_mem {j : Fin m} (h : j ∉ J) :
    (R.lowerAnglesOutside J c positive).maximumJoinEpsilon j ≤ c j := by
  show (if j ∈ J then R.maximumJoinEpsilon j else min (R.maximumJoinEpsilon j) (c j)) ≤ _
  rw [if_neg h]
  exact min_le_right _ _

theorem lowerAnglesOutside_sameBeforeCeiling : R.SameBeforeCeiling (R.lowerAnglesOutside J c positive) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pays_lowerAnglesOutside : PaysFiniteRequest R (R.lowerAnglesOutside J c positive) :=
  ⟨⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, lowerAnglesOutside_le R J c positive, fun _ h => h,
    subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩, fun _ h => h, le_rfl, le_rfl⟩

end Lowered

/-- A later request stays later with its angles outside the old joins lowered. -/
theorem later_lowerAnglesOutside {U R : PacketRequest m n k b} (later : LaterRequestExtension U R) (c : Fin m → ℝ)
    (positive : ∀ j, 0 < c j) : LaterRequestExtension U (R.lowerAnglesOutside U.retainedJoins c positive) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, kept, rest⟩ := later
  exact ⟨⟨h1, h2, h3, h4, h5, fun j => (lowerAnglesOutside_le R _ c positive j).trans (h6 j), h7, h8, h9, h10, h11, h12,
    h13, h14⟩, fun j held => (kept j held).trans_eq (lowerAnglesOutside_of_mem R _ c positive held).symm, rest⟩

/-- The later answers of every answer have their orders bounded before the angles of the later request: one bound for
the later requests which agree before the ceiling. -/
def ScalarAnswers.LaterBounded {chart : FamilyCarrier C} {Out : PacketCore Tag F n b}
    (P : ScalarAnswers chart Out growth) : Prop :=
  ∀ a R, LaterRequestExtension (P.working a) R → ∃ bound : ℕ,
    ∀ R', R.SameBeforeCeiling R' → LaterRequestExtension (P.working a) R' →
      ∃ a', PaysFiniteRequest R' (P.working a') ∧ LaterRequestExtension (P.working a) (P.working a') ∧
        (P.working a').retainedJoins = R'.retainedJoins ∧
        (OrdinaryRoomFits Out ((P.working a).withRoom R'.ordinary) R' →
          R'.ordinary.larger ⊆ (P.working a').ordinary.larger ∧
          OrdinaryRoomFits Out ((P.working a).withRoom R'.ordinary) (P.working a')) ∧
        (P.working a').jetOrder ≤ bound ∧ (P.working a').taylorOrder ≤ bound

/-- The answers of a scalar below one ceiling at their retained joins and, elsewhere, below the ceiling of a bound of
their orders. A later answer keeps the angles of the old joins and lowers the others to the ceilings of the bound of
its class; this needs the bound at every answer, also after a join.
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:34–77,494–537`. -/
def ScalarAnswers.belowRetained {chart : FamilyCarrier C} {Out : PacketCore Tag F n b}
    (P : ScalarAnswers chart Out growth) (ceiling : Fin m → ℝ) (free : ℕ → Fin m → ℝ)
    (ceilingPositive : ∀ j, 0 < ceiling j) (freePositive : ∀ T j, 0 < free T j) (bounded : P.LaterBounded) :
    ScalarAnswers chart Out growth where
  Answer := {a : P.Answer // BelowRetainedCeilings ceiling free (P.working a)}
  working a := P.working a.1
  cuts a := P.cuts a.1
  ordinary a := P.ordinary a.1
  background a := P.background a.1
  later a R extension := by
    obtain ⟨bound, answer⟩ := bounded a.1 R extension
    have cPositive : ∀ j, 0 < min (ceiling j) (free bound j) := fun j => lt_min (ceilingPositive j) (freePositive bound j)
    obtain ⟨a', paid, later, joins, room, jet, taylor⟩ :=
      answer (R.lowerAnglesOutside (P.working a.1).retainedJoins _ cPositive)
        (lowerAnglesOutside_sameBeforeCeiling R _ _ _) (later_lowerAnglesOutside extension _ _)
    obtain ⟨_, _, _, retained, _⟩ := a.2
    refine ⟨⟨a', bound, jet, taylor, fun j held => ?_, fun j notHeld => ?_⟩,
      (pays_lowerAnglesOutside R _ _ _).trans paid, later, joins, fun fits => room fits⟩
    · by_cases old : j ∈ (P.working a.1).retainedJoins
      · exact (later.1.2.2.2.2.2.1 j).trans (retained j old)
      · exact (paid.refines.2.2.2.2.2.1 j).trans
          ((lowerAnglesOutside_of_not_mem R _ _ cPositive old).trans (min_le_left _ _))
    · have old : j ∉ (P.working a.1).retainedJoins := fun h => notHeld (later.1.2.1 h)
      exact (paid.refines.2.2.2.2.2.1 j).trans
        ((lowerAnglesOutside_of_not_mem R _ _ cPositive old).trans (min_le_right _ _))
  reply a := P.reply a.1

namespace ReserveDraft

def PreparedScalarAnswers.LaterBounded {chart : FamilyCarrier C} {Out : PacketCore Tag F n b}
    (P : PreparedScalarAnswers chart Out growth) : Prop :=
  ∀ a R, LaterRequestExtension (P.working a) R → ∃ bound : ℕ,
    ∀ R', R.SameBeforeCeiling R' → LaterRequestExtension (P.working a) R' →
      ∃ a', PaysFiniteRequest R' (P.working a') ∧ LaterRequestExtension (P.working a) (P.working a') ∧
        (P.working a').retainedJoins = R'.retainedJoins ∧
        (OrdinaryRoomFits Out ((P.working a).withRoom R'.ordinary) R' →
          R'.ordinary.larger ⊆ (P.working a').ordinary.larger ∧
          OrdinaryRoomFits Out ((P.working a).withRoom R'.ordinary) (P.working a')) ∧
        (P.working a').jetOrder ≤ bound ∧ (P.working a').taylorOrder ≤ bound

/-- Keep each selected answer's reserve under the retained angle ceilings. -/
def PreparedScalarAnswers.belowRetained {chart : FamilyCarrier C} {Out : PacketCore Tag F n b}
    (P : PreparedScalarAnswers chart Out growth) (ceiling : Fin m → ℝ) (free : ℕ → Fin m → ℝ)
    (ceilingPositive : ∀ j, 0 < ceiling j) (freePositive : ∀ T j, 0 < free T j) (bounded : P.LaterBounded) :
    PreparedScalarAnswers chart Out growth where
  Answer := {a : P.Answer // BelowRetainedCeilings ceiling free (P.working a)}
  working a := P.working a.1
  cuts a := P.cuts a.1
  ordinary a := P.ordinary a.1
  background a := P.background a.1
  later a R extension := by
    obtain ⟨bound, answer⟩ := bounded a.1 R extension
    have cPositive : ∀ j, 0 < min (ceiling j) (free bound j) := fun j => lt_min (ceilingPositive j) (freePositive bound j)
    obtain ⟨a', paid, later, joins, room, jet, taylor⟩ :=
      answer (R.lowerAnglesOutside (P.working a.1).retainedJoins _ cPositive)
        (lowerAnglesOutside_sameBeforeCeiling R _ _ _) (later_lowerAnglesOutside extension _ _)
    obtain ⟨_, _, _, retained, _⟩ := a.2
    refine ⟨⟨a', bound, jet, taylor, fun j held => ?_, fun j notHeld => ?_⟩,
      (pays_lowerAnglesOutside R _ _ _).trans paid, later, joins, fun fits => room fits⟩
    · by_cases old : j ∈ (P.working a.1).retainedJoins
      · exact (later.1.2.2.2.2.2.1 j).trans (retained j old)
      · exact (paid.refines.2.2.2.2.2.1 j).trans
          ((lowerAnglesOutside_of_not_mem R _ _ cPositive old).trans (min_le_left _ _))
    · have old : j ∉ (P.working a.1).retainedJoins := fun h => notHeld (later.1.2.1 h)
      exact (paid.refines.2.2.2.2.2.1 j).trans
        ((lowerAnglesOutside_of_not_mem R _ _ cPositive old).trans (min_le_right _ _))
  reserve a := P.reserve a.1
  reserve_nonnegative a := P.reserve_nonnegative a.1
  reply a := P.reply a.1

#print axioms PreparedScalarAnswers.belowRetained

end ReserveDraft

#print axioms OneCeilingRooms.retainedCeilingRooms
#print axioms Hilbert16.Blueprint.PacketRequest.lowerAnglesOutside
#print axioms later_lowerAnglesOutside
#print axioms pays_lowerAnglesOutside
#print axioms ScalarAnswers.belowRetained

end Hilbert16.CleanRoom.JointGrowth
