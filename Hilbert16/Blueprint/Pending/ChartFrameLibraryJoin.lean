import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparationKeepsJoins
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.OwningSymbols.FiniteRequestHeld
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

/- Proof sketch. The members' planned working requests keep the retained joins and the join epsilons
of the request and add only normalizations vanishing up to every retained join
(`ChartFrameMember.plan_joinControls`, Pending/ChartFrameLibraryEstimates.lean, supplied for chart
dispersals from `plan_joins` and `plan_later` in OneRateLayers/ChartFrame.lean). Apply
`exists_finite_request_join_keepsJoins` (Pending/FiniteRequestJoinKeeps.lean) with
`P i R := ((M i).data.plan R).working` and `hP i := (M i).preparationKeepsJoins`: its preparation
refines `R`, is refined by every member's planned working request, and has `PreparationKeepsJoins`.
Source: 03-separation.tex:106–112,1211–1287; 04-calculus.tex:34–42. -/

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

end Hilbert16.Blueprint
