import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparationKeepsJoins
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestHeld
import Hilbert16.OwningSymbols.FiniteRequestUnion
/-! # A preparation of the chart-frame library that keeps the retained joins -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {Cr : RealFlagCoordinates F n b}

open Hilbert16.OwningSymbols in
/-- The request obtained from `R` by adjoining, one after another along a list of indices, the
requests `P i R`. -/
private def frameJoinAlong {m n k : ℕ} {b : Space n} {ι : Type}
    (P : ι → PacketRequest m n k b → PacketRequest m n k b)
    (R : PacketRequest m n k b) (l : List ι) : PacketRequest m n k b :=
  l.foldr (fun i acc => unionReq (P i R) acc) R

open Hilbert16.OwningSymbols in
private theorem frameJoinAlong_cons {m n k : ℕ} {b : Space n} {ι : Type}
    (P : ι → PacketRequest m n k b → PacketRequest m n k b) (R : PacketRequest m n k b)
    (a : ι) (l : List ι) :
    frameJoinAlong P R (a :: l) = unionReq (P a R) (frameJoinAlong P R l) :=
  rfl

/-- The base request refines the adjoining along every list. -/
private theorem frameJoinAlong_refines_self {m n k : ℕ} {b : Space n} {ι : Type}
    (P : ι → PacketRequest m n k b → PacketRequest m n k b)
    (R : PacketRequest m n k b) (l : List ι) : R.Refines (frameJoinAlong P R l) := by
  induction l with
  | nil => exact PacketRequest.refines_refl R
  | cons a l ih =>
    exact ih.trans (Hilbert16.OwningSymbols.unionReq_refines_right (P a R) (frameJoinAlong P R l))

/-- Every adjoined request refines the adjoining along a list containing its index. -/
private theorem frameJoinAlong_refines_mem {m n k : ℕ} {b : Space n} {ι : Type}
    (P : ι → PacketRequest m n k b → PacketRequest m n k b)
    (R : PacketRequest m n k b) (l : List ι) :
    ∀ i ∈ l, (P i R).Refines (frameJoinAlong P R l) := by
  induction l with
  | nil =>
    intro i hi
    simp at hi
  | cons a l ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Hilbert16.OwningSymbols.unionReq_refines_left (P i R) (frameJoinAlong P R l)
    · exact (ih i hi).trans
        (Hilbert16.OwningSymbols.unionReq_refines_right (P a R) (frameJoinAlong P R l))

open Hilbert16.OwningSymbols in
/-- Union preserves the earlier join data. Every transition
comes from one of the prepared lists or from the original request.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
private theorem frameJoinAlong_keeps {m n k : ℕ} {b : Space n} {ι : Type}
    (P : ι → PacketRequest m n k b → PacketRequest m n k b)
    (hP : ∀ i, PreparationKeepsJoins (P i)) (R : PacketRequest m n k b) (l : List ι) :
    (frameJoinAlong P R l).retainedJoins = R.retainedJoins ∧
      (∀ j ∈ R.retainedJoins,
        (frameJoinAlong P R l).maximumJoinEpsilon j = R.maximumJoinEpsilon j) ∧
      (∀ r ∈ (frameJoinAlong P R l).normalizations, r ∉ R.normalizations →
        ∀ j ∈ R.retainedJoins, ∀ s, s ≤ j → r.exponent s = 0) ∧
      ∀ L : PacketRequest m n k b, TransitionOrigins L.transitions R.transitions
        (frameJoinAlong P L l).transitions (frameJoinAlong P R l).transitions := by
  classical
  induction l with
  | nil => exact ⟨rfl, fun _ _ => rfl, fun _ hr hnot => absurd hr hnot,
      fun L => TransitionOrigins.identity L.transitions R.transitions⟩
  | cons a l ih =>
    obtain ⟨h₁, h₂, h₃, tail⟩ := ih
    obtain ⟨p₁, p₂, p₃, first⟩ := hP a R
    rw [frameJoinAlong_cons]
    refine ⟨?_, ?_, ?_, fun L => (first L).append (tail L)⟩
    · dsimp only [unionReq]
      rw [p₁, h₁, Finset.union_self]
    · intro j hj
      dsimp only [unionReq]
      rw [p₂ j hj, h₂ j hj, min_self]
    · intro r hr hnot j hj s hs
      dsimp only [unionReq] at hr
      rcases Finset.mem_union.mp hr with h | h
      · exact p₃ r h hnot j hj s hs
      · exact h₃ r h hnot j hj s hs

open Hilbert16.OwningSymbols in
/-- Finitely many request maps that keep the join controls have a common refinement that keeps them:
the adjoining of their requests along a finite enumeration of the index type. -/
private theorem exists_frameJoinAlong_keepsJoins {m n k : ℕ} {b : Space n} {ι : Type} [Finite ι]
    (P : ι → PacketRequest m n k b → PacketRequest m n k b)
    (hP : ∀ i, PreparationKeepsJoins (P i)) :
    ∃ (prepare : PacketRequest m n k b → PacketRequest m n k b)
      (_refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)),
      (∀ i R, (P i R).Refines (prepare R)) ∧ PreparationKeepsJoins prepare := by
  classical
  let f : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun R => frameJoinAlong P R (@Finset.univ ι f).toList,
    fun R => frameJoinAlong_refines_self P R _,
    fun i R => frameJoinAlong_refines_mem P R _ i
      (Finset.mem_toList.mpr (@Finset.mem_univ ι f i)), ?_⟩
  intro R
  exact frameJoinAlong_keeps P hP R _

/- Proof sketch. The members' planned working requests keep the retained joins and the join epsilons
of the request and add only normalizations vanishing up to every retained join
(`ChartFrameMember.plan_joinControls`, Pending/ChartFrameLibraryEstimates.lean, supplied for chart
dispersals from `plan_joins` and `plan_later` in OneRateLayers/ChartFrame.lean). Apply
`exists_finite_request_join_keepsJoins` (Pending/FiniteRequestJoinKeeps.lean) with
`P i R := ((M i).data.plan R).working` and `hP i := (M i).preparationKeepsJoins`: its preparation
refines `R`, is refined by every member's planned working request, and has `PreparationKeepsJoins`.
Source: 03-separation.tex:106–112,1211–1287; 04-calculus.tex:34–42. -/
/-- **A joining preparation of the chart-frame library.** Finitely many chart-frame members have a
preparation refined by each member's planned working request that keeps the retained joins, the
join epsilons and the normalizations of every request.
Source: 03-separation.tex:106–112,1211–1287; 04-calculus.tex:34–42,90–158. -/
theorem exists_chartFrameLibrary_join {E : OneRateLayers.FlagChartExtension Cr}
    {hE : FlagChartRegular E} {ι : Type} [Finite ι]
    {core : ι → PacketCore (OneRateLayers.FlagLift F) F n b}
    (M : ∀ i, ChartFrameMember E hE (core i)) :
    ∃ (prepare : PacketRequest m n k b → PacketRequest m n k b)
      (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)),
      (∀ i R, ((M i).data.plan R).working.Refines (prepare R)) ∧
        PreparationKeepsJoins prepare := by
  exact exists_frameJoinAlong_keepsJoins (fun i R => ((M i).data.plan R).working)
    (fun i => (M i).preparationKeepsJoins)

/-- The literal fold of the selected chart member plans carries forward all
held items of the previous preparation. -/
theorem chartFrameLibrary_join_held {E : OneRateLayers.FlagChartExtension Cr}
    {hE : FlagChartRegular E} {ι : Type}
    {core : ι → PacketCore (OneRateLayers.FlagLift F) F n b}
    (C : PacketCore (OneRateLayers.FlagLift F) F n b)
    (M : ∀ i, ChartFrameMember E hE (core i)) (l : List ι)
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    (literal : ∀ R, prepare R = l.foldr (fun i acc =>
      Hilbert16.OwningSymbols.unionReq ((M i).data.plan R).working acc) R)
    : PreparationKeepsHeld C prepare := by
  classical
  intro R Q zeros kept
  rw [literal R, literal Q]
  clear literal
  let P (i : ι) (S : PacketRequest m n k b) := ((M i).data.plan S).working
  change HeldPreparationItems (frameJoinAlong P R l) (frameJoinAlong P Q l)
  have controls (i : ι) : PreparationKeepsJoins (P i) := (M i).preparationKeepsJoins
  induction l with
  | nil => exact ⟨kept.items, kept.entries⟩
  | cons i l tail =>
    have member : HeldPreparationItems (P i R) (P i Q) :=
      (M i).plan_held (zeros.of_core (core i)) kept
    have same := ((M i).plan_joinControls R).1.trans (frameJoinAlong_keeps P controls R l).1.symm
    exact Hilbert16.OwningSymbols.heldPreparationItems_unionReq_of_paid same member tail

/-- The chart library has a preparation from the finite join of its actual
plans, with both join controls and held item coverage. -/
theorem exists_chartFrameLibrary_join_held {E : OneRateLayers.FlagChartExtension Cr}
    {hE : FlagChartRegular E} {ι : Type} [Finite ι]
    {core : ι → PacketCore (OneRateLayers.FlagLift F) F n b}
    (C : PacketCore (OneRateLayers.FlagLift F) F n b)
    (M : ∀ i, ChartFrameMember E hE (core i)) :
    ∃ (prepare : PacketRequest m n k b → PacketRequest m n k b)
      (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)),
      (∀ i R, ((M i).data.plan R).working.Refines (prepare R)) ∧
        PreparationKeepsJoins prepare ∧
        PreparationKeepsHeld C prepare := by
  classical
  let f : Fintype ι := Fintype.ofFinite ι
  let l := (@Finset.univ ι f).toList
  let P (i : ι) (R : PacketRequest m n k b) := ((M i).data.plan R).working
  let prepare R := frameJoinAlong P R l
  exact ⟨prepare, fun R => frameJoinAlong_refines_self P R l,
    fun i R => frameJoinAlong_refines_mem P R l i (Finset.mem_toList.mpr (@Finset.mem_univ ι f i)),
    fun R => frameJoinAlong_keeps P (fun i => (M i).preparationKeepsJoins) R l,
    chartFrameLibrary_join_held C M l (fun _ => rfl)⟩

#print axioms exists_chartFrameLibrary_join_held
#print axioms chartFrameLibrary_join_held

end Hilbert16.Blueprint
