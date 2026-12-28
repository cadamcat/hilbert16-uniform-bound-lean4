import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparationKeepsJoins
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.Blueprint.Pending.ChartFrameLibraryJoin
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestUnion
set_option autoImplicit false
noncomputable section
namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Cr : RealFlagCoordinates F n b}

/-- The request obtained from `R` by adjoining, along a list of indices, the requests `P i R`. -/
private def chartFrameJoinLiteralAlong {m n k : ℕ} {b : Space n} {ι : Type}
    (P : ι → PacketRequest m n k b → PacketRequest m n k b)
    (R : PacketRequest m n k b) (l : List ι) : PacketRequest m n k b :=
  l.foldr (fun i acc => Hilbert16.OwningSymbols.unionReq (P i R) acc) R

private theorem chartFrameJoinLiteralAlong_cons {m n k : ℕ} {b : Space n} {ι : Type}
    (P : ι → PacketRequest m n k b → PacketRequest m n k b) (R : PacketRequest m n k b)
    (a : ι) (l : List ι) :
    chartFrameJoinLiteralAlong P R (a :: l) =
      Hilbert16.OwningSymbols.unionReq (P a R) (chartFrameJoinLiteralAlong P R l) :=
  rfl

/-- The base request refines the adjoining along every list. -/
private theorem chartFrameJoinLiteralAlong_refines_self {m n k : ℕ} {b : Space n} {ι : Type}
    (P : ι → PacketRequest m n k b → PacketRequest m n k b)
    (R : PacketRequest m n k b) (l : List ι) : R.Refines (chartFrameJoinLiteralAlong P R l) := by
  induction l with
  | nil => exact PacketRequest.refines_refl R
  | cons a l ih =>
    exact ih.trans
      (Hilbert16.OwningSymbols.unionReq_refines_right (P a R) (chartFrameJoinLiteralAlong P R l))

/-- Every adjoined request refines the adjoining along a list containing its index. -/
private theorem chartFrameJoinLiteralAlong_refines_mem {m n k : ℕ} {b : Space n} {ι : Type}
    (P : ι → PacketRequest m n k b → PacketRequest m n k b)
    (R : PacketRequest m n k b) (l : List ι) :
    ∀ i ∈ l, (P i R).Refines (chartFrameJoinLiteralAlong P R l) := by
  induction l with
  | nil =>
    intro i hi
    cases hi
  | cons a l ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Hilbert16.OwningSymbols.unionReq_refines_left (P i R)
        (chartFrameJoinLiteralAlong P R l)
    · exact (ih i hi).trans
        (Hilbert16.OwningSymbols.unionReq_refines_right (P a R)
          (chartFrameJoinLiteralAlong P R l))

/-- Union preserves the earlier join data. Every transition
comes from one of the prepared lists or from the original request.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
private theorem chartFrameJoinLiteralAlong_keeps {m n k : ℕ} {b : Space n} {ι : Type}
    (P : ι → PacketRequest m n k b → PacketRequest m n k b)
    (hP : ∀ i, PreparationKeepsJoins (P i)) (R : PacketRequest m n k b) (l : List ι) :
    (chartFrameJoinLiteralAlong P R l).retainedJoins = R.retainedJoins ∧
      (∀ j ∈ R.retainedJoins,
        (chartFrameJoinLiteralAlong P R l).maximumJoinEpsilon j = R.maximumJoinEpsilon j) ∧
      (∀ r ∈ (chartFrameJoinLiteralAlong P R l).normalizations, r ∉ R.normalizations →
        ∀ j ∈ R.retainedJoins, ∀ s, s ≤ j → r.exponent s = 0) ∧
      ∀ L : PacketRequest m n k b, TransitionOrigins L.transitions R.transitions
        (chartFrameJoinLiteralAlong P L l).transitions (chartFrameJoinLiteralAlong P R l).transitions := by
  classical
  induction l with
  | nil => exact ⟨rfl, fun _ _ => rfl, fun _ hr hnot => absurd hr hnot,
      fun L => TransitionOrigins.identity L.transitions R.transitions⟩
  | cons a l ih =>
    obtain ⟨h₁, h₂, h₃, tail⟩ := ih
    obtain ⟨p₁, p₂, p₃, first⟩ := hP a R
    rw [chartFrameJoinLiteralAlong_cons]
    refine ⟨?_, ?_, ?_, fun L => (first L).append (tail L)⟩
    · dsimp only [Hilbert16.OwningSymbols.unionReq]
      rw [p₁, h₁, Finset.union_self]
    · intro j hj
      dsimp only [Hilbert16.OwningSymbols.unionReq]
      rw [p₂ j hj, h₂ j hj, min_self]
    · intro r hr hnot j hj s hs
      dsimp only [Hilbert16.OwningSymbols.unionReq] at hr
      rcases Finset.mem_union.mp hr with h | h
      · exact p₃ r h hnot j hj s hs
      · exact h₃ r h hnot j hj s hs

/- Choose the finite universal index list once before the request.
At each request fold unionReq over the members' plans at that SAME request.
Induct over the list for base/member refinements and retained join controls,
using unionReq_refines_left/right and ChartFrameMember.plan_joinControls.
Keep the covering list and literal fold as outputs of that same construction.
Source: 03-separation.tex:106–112,1211–1287; 04-calculus.tex:34–42,90–158. -/
/-- A joining preparation retains one covering index list and its literal
fold of the original member plans, before a library or its data is chosen.
Source: 03-separation.tex:106–112,1211–1287; 04-calculus.tex:34–42,90–158. -/
theorem exists_chartFrameLibrary_join_literal
    {E : OneRateLayers.FlagChartExtension Cr}
    {hE : FlagChartRegular E} {ι : Type} [Finite ι]
    {core : ι → PacketCore (OneRateLayers.FlagLift F) F n b}
    (M : ∀ i, ChartFrameMember E hE (core i)) :
    ∃ (l : List ι)
      (prepare : PacketRequest m n k b → PacketRequest m n k b)
      (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)),
      (∀ i : ι, i ∈ l) ∧
      (∀ R : PacketRequest m n k b,
        prepare R = l.foldr
          (fun i acc => Hilbert16.OwningSymbols.unionReq
            ((M i).data.plan R).working acc) R) ∧
      (∀ i R, ((M i).data.plan R).working.Refines (prepare R)) ∧
      PreparationKeepsJoins prepare := by
  classical
  let f : Fintype ι := Fintype.ofFinite ι
  let l : List ι := (@Finset.univ ι f).toList
  let P : ι → PacketRequest m n k b → PacketRequest m n k b :=
    fun i R => ((M i).data.plan R).working
  refine ⟨l, fun R => chartFrameJoinLiteralAlong P R l,
    fun R => chartFrameJoinLiteralAlong_refines_self P R l, ?_⟩
  refine ⟨fun i => Finset.mem_toList.mpr (@Finset.mem_univ ι f i), fun _ => rfl,
    fun i R => chartFrameJoinLiteralAlong_refines_mem P R l i
      (Finset.mem_toList.mpr (@Finset.mem_univ ι f i)),
    fun R => chartFrameJoinLiteralAlong_keeps P (fun i => (M i).preparationKeepsJoins) R l⟩

end Hilbert16.Blueprint
