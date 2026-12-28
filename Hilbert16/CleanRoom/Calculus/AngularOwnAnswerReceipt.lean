import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.OneCeilingFrameDatum
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
/-! # Receipts for the selected scalar answers

Source: 03-separation.tex:91–112,1236–1287,1335–1427;
04-calculus.tex:46–77,504–537. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {V : ServedChart C}

/-- The answers of a member with the core of the frame, at requests whose ordinary rooms lie in a given open set about the
ordinary point, with Taylor orders at least ten, and with all angles below a given positive ceiling which is the same for
every bound of the orders. The orders of the answers are bounded on the requests which agree with a given one before the
ceiling of its angles.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,494–537`. -/
theorem ListAnswers.ownAnswers_exist_oneWithReceiptAndPlans {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
    (S : ListAnswers V L G) (shapes : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (c₀ : Fin v)
    (core : (L c₀).core = C) {near : Set (ComplexSpace n)} (opened : IsOpen near) (contains : complexify b ∈ near)
    (ceiling : ℕ → Fin m → ℝ) (positive : ∀ T j, 0 < ceiling T j) (one : ∀ T, ceiling T = ceiling 0)
    (receipt : ∀ Out : PacketCore Tag F n b, ScalarAnswers V.carrier Out (G c₀) → Prop)
    (paidReceipt : receipt (L c₀).core ((S.scalar shapes rfl c₀).below (ceiling 0))) :
    ∃ P : OwnAnswers V (G c₀), (∀ R, (P.answers.working (P.first R)).ordinary.larger ⊆ near) ∧
      (∀ a, BelowCeilings ceiling (P.answers.working a)) ∧
      (∀ R, 10 ≤ (P.answers.working (P.first R)).taylorOrder) ∧
      (∀ R : PacketRequest m n k b, ∃ bound : ℕ, ∀ R', R.SameBeforeCeiling R' →
        (P.answers.working (P.first R')).jetOrder ≤ bound ∧ (P.answers.working (P.first R')).taylorOrder ≤ bound) ∧
      (∀ R : PacketRequest m n k b, ∃ W₀ : PacketRequest m n k b, ∀ R', R.SameBeforeCeiling R' →
        W₀.SameBeforeCeiling (P.answers.working (P.first R'))) ∧ P.ClassOrders ceiling ∧ receipt C P.answers ∧
      ∀ R, ∃ a : S.Answer, S.On a univ ∧ ∀ i, (S.working a).member i = (P.plan R).working := by
  choose X paidX joinsX insideX ordersX _lowX using fun R => exists_paidRequestIn R opened contains (fun _ => 1)
    (fun _ => one_pos)
  choose top topPositive serveAll using fun Rw : PacketRequest m n k b => S.initial Rw
  choose room roomOpen roomContains bound W₀ serve using
    fun Rw : PacketRequest m n k b => serveAll Rw Rw (PacketRequest.SameItems.refl Rw)
  let Y (R : PacketRequest m n k b) : PacketRequest m n k b := { X R.unitControls with
    minimumSideWeight := max R.minimumSideWeight (X R.unitControls).minimumSideWeight
    minimumSideWeight_positive := lt_max_of_lt_left R.minimumSideWeight_positive
    maximumJoinEpsilon := fun j =>
      min (R.maximumJoinEpsilon j) (min ((X R.unitControls).maximumJoinEpsilon j)
        (min (top (X R.unitControls) j) (ceiling (bound (X R.unitControls)) j)))
    maximumJoinEpsilon_positive := fun j => lt_min (R.maximumJoinEpsilon_positive j)
      (lt_min ((X R.unitControls).maximumJoinEpsilon_positive j)
        (lt_min (topPositive (X R.unitControls) j) (positive _ j)))
    backstep := max R.backstep (X R.unitControls).backstep
    backstep_positive := lt_max_of_lt_left R.backstep_positive }
  have sameY (R : PacketRequest m n k b) : (X R.unitControls).SameBeforeCeiling (Y R) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have paysY (R : PacketRequest m n k b) : PaysFiniteRequest R (Y R) := by
    obtain ⟨⟨labels, joins, derivatives, uses, -, -, transitions, normalizations, jet, taylor, -, smaller, larger,
      requirements⟩, buffers, safe, collar⟩ := paidX R.unitControls
    exact ⟨⟨labels, joins, derivatives, uses, le_max_left _ _, fun _ => min_le_left _ _, transitions, normalizations,
      jet, taylor, le_max_left _ _, smaller, larger, requirements⟩, buffers, safe, collar⟩
  choose a W on same later joins _ jet taylor agree using fun R => serve (X R.unitControls) (Y R) (sameY R)
    fun j _ => (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have paid (R : PacketRequest m n k b) : PaysFiniteRequest R (W R) := (paysY R).trans (pays_of_later (later R))
  let R₀ := S.scalar (X := V.carrier) shapes rfl c₀
  let first (R : PacketRequest m n k b) : R₀.Answer :=
    ⟨(a R, (S.working (a R)).controls.ordinary), S.on_subset _ _ _ (subset_univ _) (on R), Subset.rfl, Subset.rfl⟩
  have working (R : PacketRequest m n k b) : R₀.working (first R) = W R := same R c₀
  have moved : ∀ (Out : PacketCore Tag F n b) (_ : (L c₀).core = Out),
      ∃ P : ScalarAnswers V.carrier Out (G c₀), ∃ f : PacketRequest m n k b → P.Answer, (∀ R, P.working (f R) = W R) ∧ receipt Out (P.below (ceiling 0)) := by
    rintro _ rfl
    exact ⟨R₀, first, working, paidReceipt⟩
  obtain ⟨P, f, read, fixedReceipt⟩ := moved C core
  have low (R : PacketRequest m n k b) : ∀ j, (P.working (f R)).maximumJoinEpsilon j ≤ ceiling 0 j := by
    intro j
    rw [read R, ← one (bound (X R.unitControls))]
    exact ((later R).1.2.2.2.2.2.1 j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have keepsW (R : PacketRequest m n k b) (j : Fin m) (hj : j ∈ R.retainedJoins)
      (hle : R.maximumJoinEpsilon j ≤ min ((X R.unitControls).maximumJoinEpsilon j)
        (min (top (X R.unitControls) j) (ceiling (bound (X R.unitControls)) j))) :
      R.maximumJoinEpsilon j ≤ (P.working (f R)).maximumJoinEpsilon j := by
    rw [read R]
    have hY : j ∈ (Y R).retainedJoins := by
      change j ∈ (X R.unitControls).retainedJoins
      rw [joinsX R.unitControls]
      exact hj
    exact (le_min le_rfl hle).trans ((later R).2.1 j hY)
  let f' (R : PacketRequest m n k b) : (P.below (ceiling 0)).Answer := ⟨f R, low R⟩
  refine ⟨⟨P.below (ceiling 0), shapes c₀, f', fun R => read R ▸ paid R,
    fun R => ((congrArg PacketRequest.retainedJoins (read R)).trans (joins R)).trans (joinsX R.unitControls),
    fun R j => min ((X R.unitControls).maximumJoinEpsilon j)
      (min (top (X R.unitControls) j) (ceiling (bound (X R.unitControls)) j)),
    fun R j => lt_min ((X R.unitControls).maximumJoinEpsilon_positive j)
      (lt_min (topPositive (X R.unitControls) j) (positive _ j)),
    fun R R' h => by simp only [h.unitControls_eq], fun R j hj hle => keepsW R j hj hle⟩,
    fun R => ?_, fun a => ?_, fun R => ?_, fun R => ⟨bound (X R.unitControls), fun R' h => ?_⟩,
    fun R => ⟨W₀ (X R.unitControls), fun R' h => ?_⟩,
    ⟨fun R => bound (X R.unitControls), fun R R' h => by dsimp only; rw [h.unitControls_eq], fun R => ?_, fun R R' h => ?_⟩,
    fixedReceipt, fun R => ⟨a R, on R, fun i => (same R i).trans (read R).symm⟩⟩
  · change (P.working (f R)).ordinary.larger ⊆ near
    rw [read R]
    exact (later R).1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (insideX R.unitControls)
  · exact ⟨max (P.working a.1).jetOrder (P.working a.1).taylorOrder, le_max_left _ _, le_max_right _ _,
      fun j => (a.2 j).trans_eq (congrFun (one _) j).symm⟩
  · change 10 ≤ (P.working (f R)).taylorOrder
    rw [read R]
    exact (ordersX R.unitControls).trans (later R).1.2.2.2.2.2.2.2.2.2.1
  · change (P.working (f R')).jetOrder ≤ _ ∧ (P.working (f R')).taylorOrder ≤ _
    rw [read R']
    have fixed : bound (X R'.unitControls) = bound (X R.unitControls) := by rw [h.unitControls_eq]
    exact ⟨(jet R').trans_eq fixed, (taylor R').trans_eq fixed⟩
  · change (W₀ (X R.unitControls)).SameBeforeCeiling (P.working (f R'))
    rw [read R', ← h.unitControls_eq]
    exact agree R'
  · change (P.working (f R)).jetOrder ≤ _ ∧ (P.working (f R)).taylorOrder ≤ _ ∧
      ∀ j, (P.working (f R)).maximumJoinEpsilon j ≤ _
    refine ⟨?_, ?_, fun j => ?_⟩
    · rw [read R]
      exact jet R
    · rw [read R]
      exact taylor R
    · exact (low R j).trans_eq (congrFun (one _) j).symm
  · change (P.working (f R)).SameBeforeCeiling (P.working (f R'))
    rw [read R, read R']
    have fixed : W₀ (X R'.unitControls) = W₀ (X R.unitControls) := by rw [h.unitControls_eq]
    exact (agree R).symm.trans (fixed ▸ agree R')

/-- The answers of a member with the core of the frame, at requests whose ordinary rooms lie in a given open set about the
ordinary point, with Taylor orders at least ten, and with all angles below a given positive ceiling which is the same for
every bound of the orders. The orders of the answers are bounded on the requests which agree with a given one before the
ceiling of its angles.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,494–537`. -/
theorem ListAnswers.ownAnswers_exist_oneWithReceipt {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
    (S : ListAnswers V L G) (shapes : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (c₀ : Fin v)
    (core : (L c₀).core = C) {near : Set (ComplexSpace n)} (opened : IsOpen near) (contains : complexify b ∈ near)
    (ceiling : ℕ → Fin m → ℝ) (positive : ∀ T j, 0 < ceiling T j) (one : ∀ T, ceiling T = ceiling 0)
    (receipt : ∀ Out : PacketCore Tag F n b, ScalarAnswers V.carrier Out (G c₀) → Prop)
    (paidReceipt : receipt (L c₀).core ((S.scalar shapes rfl c₀).below (ceiling 0))) :
    ∃ P : OwnAnswers V (G c₀), (∀ R, (P.answers.working (P.first R)).ordinary.larger ⊆ near) ∧
      (∀ a, BelowCeilings ceiling (P.answers.working a)) ∧
      (∀ R, 10 ≤ (P.answers.working (P.first R)).taylorOrder) ∧
      (∀ R : PacketRequest m n k b, ∃ bound : ℕ, ∀ R', R.SameBeforeCeiling R' →
        (P.answers.working (P.first R')).jetOrder ≤ bound ∧ (P.answers.working (P.first R')).taylorOrder ≤ bound) ∧
      (∀ R : PacketRequest m n k b, ∃ W₀ : PacketRequest m n k b, ∀ R', R.SameBeforeCeiling R' →
        W₀.SameBeforeCeiling (P.answers.working (P.first R'))) ∧ P.ClassOrders ceiling ∧ receipt C P.answers := by
  obtain ⟨P, within, below, orders, bounds, agree, classes, paid, _⟩ :=
    S.ownAnswers_exist_oneWithReceiptAndPlans shapes c₀ core opened contains ceiling positive one receipt paidReceipt
  exact ⟨P, within, below, orders, bounds, agree, classes, paid⟩

#print axioms ListAnswers.ownAnswers_exist_oneWithReceiptAndPlans
#print axioms ListAnswers.ownAnswers_exist_oneWithReceipt

end Hilbert16.CleanRoom.JointGrowth
