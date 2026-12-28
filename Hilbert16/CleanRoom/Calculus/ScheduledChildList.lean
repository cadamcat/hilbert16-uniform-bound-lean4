import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFactorTransport
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReference
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.ScheduledBandwiseReading
import Hilbert16.CleanRoom.Calculus.ScheduledChildWindow
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.RequestRooms.AngularRooms
/-! # The common negative rate of the operand list

Use one lower bound for the finitely many rates. The trial readings
may each choose their own thresholds. Their intersection of ordinary
rooms and their common angular ceiling depend on the word order.
Source: `03-separation.tex:91–147,1335–1354`, `04-calculus.tex:46–77,494–537,839–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {N : ℕ}

def ChildListWindowAt (H : RegularOperation A B) (V : ServedChart C) (N : ℕ) (rate : ℝ)
    (zone : Set (ComplexSpace n)) (cap : Fin m → ℝ) : Prop :=
  ∃ (bound : ℕ) (minimum : ℝ),
    IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ (∀ j, 0 < cap j) ∧ 0 ≤ minimum ∧
    ∀ (reserve : ℝ) (reserve0 : 0 ≤ reserve), minimum ≤ reserve →
      ∀ back : ℝ, ∃ side : ℝ, ∀ O Q : PacketRequest m n k b,
        O.backstep ≤ back → Q.derivatives.sup List.length ≤ N →
        bound ≤ O.jetOrder → bound ≤ O.taylorOrder → side ≤ O.minimumSideWeight →
        (∀ j, O.maximumJoinEpsilon j ≤ cap j) → closure O.ordinary.larger ⊆ zone →
        ∀ {ι : Type} (family : ControlledPacketTests F b O ι), family.InAngularRooms → V.carrier.Carries family →
          AnalyticLiteralReference family reserve reserve0 → FixedChildrenAt H family Q (fun _ => rate)

def ChildListWindow (H : RegularOperation A B) (V : ServedChart C) (N : ℕ) (rate : ℝ) : Prop :=
  ∃ (zone : Set (ComplexSpace n)) (cap : Fin m → ℝ), ChildListWindowAt H V N rate zone cap

theorem childListWindowAt (H : RegularOperation A B)
    {rates : Fin s → ℝ} {zones : Fin s → Set (ComplexSpace n)} {caps : Fin s → Fin m → ℝ}
    (data : ∀ e, ChildWindowAt V (A.core e) N (rates e) (zones e) (caps e))
    {rate : ℝ} (below : ∀ e ∈ (Set.univ : Set (Fin s)), rate ≤ rates e)
    {cap : Fin m → ℝ} (cap0 : ∀ j, 0 < cap j)
    (angles : ∀ j, ∀ e ∈ (Set.univ : Set (Fin s)), cap j ≤ caps e j) :
    ChildListWindowAt H V N rate (⋂ e, zones e) cap := by
  classical
  choose orders minimum opened centre pos minimum0 atReserve using data
  refine ⟨Finset.univ.sup orders, ∑ e, minimum e,
    isOpen_iInter_of_finite opened, mem_iInter.mpr centre, cap0, Finset.sum_nonneg (fun e _ => minimum0 e), ?_⟩
  intro reserve reserve0 enough back
  choose sides read using fun e => atReserve e reserve reserve0
    ((Finset.single_le_sum (f := minimum) (fun i _ => minimum0 i) (Finset.mem_univ e)).trans enough) back
  refine ⟨∑ e, |sides e|, ?_⟩
  intro O Q before length jet taylor side small inside ι fam angular carried P e E bounds canonical t ht next terms _
  let R := memberDemand H O Q
  have sub : R.derivatives ⊆ Hilbert16.OrdinaryPacketPackages.wordsUpTo N := by
    intro w hw
    exact Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr
      ((Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mp hw).trans length)
  have memberAngular : (memberFamily H fam Q).InAngularRooms :=
    angular.elim fun p h => ⟨p, h.1, fun i => h.2 i⟩
  have memberCarried : V.carrier.Carries (memberFamily H fam Q) :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  let step : TransitionRequest m := ⟨t.sign, t.band, 0, memberBudget A t⟩
  have asked : step ∈ R.transitions :=
    memberDemand_transitions H O Q ht (zero_mem_memberTransitions t)
  have sideFit : sides e ≤ O.minimumSideWeight := (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun i => |sides i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)).trans side)
  have order := Finset.le_sup (f := orders) (Finset.mem_univ e)
  obtain ⟨M, gate, nonnegative, names, decay⟩ :=
    read e R before sub (order.trans jet) (order.trans taylor) sideFit
      (fun j => (small j).trans (angles j e (Set.mem_univ _))) (inside.trans (iInter_subset zones e))
      (memberFamily H fam Q) memberAngular memberCarried (P.withItems _) E bounds t.sign t.band next
      (memberBudget A t) asked (canonical step asked)
  refine ⟨M, gate, nonnegative, names, ?_⟩
  intro i z ready a mem neg w hw
  have cost := room_joinCost_nonneg ((memberFamily H fam Q).test i) t.sign t.band t.band (z := z) ready.1.1
  exact (decay i z ready a mem neg w hw).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (below e (Set.mem_univ _))) cost)) nonnegative)

theorem childListWindow (H : RegularOperation A B)
    (windows : ∀ e, ∃ rate, 0 < rate ∧ ChildWindow V (A.core e) N rate) :
    ∃ rate, 0 < rate ∧ ChildListWindow H V N rate := by
  classical
  choose rates positive data using windows
  obtain ⟨rate, rate0, below⟩ := exists_pos_le_on (Set.finite_univ (α := Fin s)) rates (fun e _ => positive e)
  choose zones caps atOrder using data
  have pos e := (atOrder e).choose_spec.choose_spec.2.2.1
  choose cap cap0 angles using fun j =>
    exists_pos_le_on (Set.finite_univ (α := Fin s)) (fun e => caps e j) (fun e _ => pos e j)
  exact ⟨rate, rate0, _, _, childListWindowAt H atOrder below cap0 angles⟩

theorem commonChildListWindows (H : RegularOperation A B)
    (windows : ∀ e, ∃ rate, 0 < rate ∧ ∃ zone cap, ∀ N, ChildWindowAt V (A.core e) N rate zone cap) :
    ∃ rate, 0 < rate ∧ ∃ zone cap, ∀ N, ChildListWindowAt H V N rate zone cap := by
  classical
  choose rates positive zones caps data using windows
  have pos e := (data e 0).choose_spec.choose_spec.2.2.1
  obtain ⟨rate, rate0, below⟩ := exists_pos_le_on (Set.finite_univ (α := Fin s)) rates (fun e _ => positive e)
  choose cap cap0 angles using fun j =>
    exists_pos_le_on (Set.finite_univ (α := Fin s)) (fun e => caps e j) (fun e _ => pos e j)
  exact ⟨rate, rate0, ⋂ e, zones e, cap, fun N => childListWindowAt H (fun e => data e N) below cap0 angles⟩

#print axioms commonChildListWindows
#print axioms childListWindow

end Hilbert16.CleanRoom.PositiveAnalytic
