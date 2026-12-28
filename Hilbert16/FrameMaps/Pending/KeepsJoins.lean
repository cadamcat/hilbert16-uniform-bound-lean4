import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparationKeepsJoins
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.RequestUnion
/-! # Preparations that keep the join controls: same controls, unions and composites

Source: 03-separation.tex:106–112,1211–1287; 04-calculus.tex:34–42.
-/

noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/- Proof sketch. `intro R`; rewrite with the three equations of `h R`: the retained joins and epsilons are
`R`'s, and no normalization is new (`r ∈ (Q R).normalizations = R.normalizations` contradicts `r ∉ …`).
Source: 03-separation.tex:106–112; 04-calculus.tex:34–42. -/
/-- A bandwise preparation which preserves the join list, epsilons
and normalizations preserves the full join controls.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem preparationKeepsJoins_of_same (Q : PacketRequest m n k b → PacketRequest m n k b)
    (origins : ∀ L R : PacketRequest m n k b, TransitionOrigins L.transitions R.transitions
      (Q L).transitions (Q R).transitions)
    (h : ∀ R, (Q R).retainedJoins = R.retainedJoins ∧
      (Q R).maximumJoinEpsilon = R.maximumJoinEpsilon ∧ (Q R).normalizations = R.normalizations) :
    PreparationKeepsJoins Q := by
  intro R
  obtain ⟨hJ, hε, hN⟩ := h R
  refine ⟨hJ, fun j _ => congrFun hε j, ?_, fun L => origins L R⟩
  intro r hr hr'
  rw [hN] at hr
  exact absurd hr hr'

/- Proof sketch. `unionReq` (OwningSymbols/RequestUnion.lean) takes the union of the retained joins
(`Finset`, `Finset.union_self` after both rewrites), the pointwise `min` of the epsilons (both are `R`'s at
`j ∈ R.retainedJoins`, `min_self`) and the union of the normalizations (a new one is new for `P R` or for
`Q R`; `Finset.mem_union`).
Source: 03-separation.tex:106–112,1211–1287; 04-calculus.tex:34–42. -/
/-- The union of two preparations that keep the join controls keeps them.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem preparationKeepsJoins_union {P Q : PacketRequest m n k b → PacketRequest m n k b}
    (hP : PreparationKeepsJoins P) (hQ : PreparationKeepsJoins Q) :
    PreparationKeepsJoins (fun R => OwningSymbols.unionReq (P R) (Q R)) := by
  classical
  intro R
  obtain ⟨hPj, hPE, hPN, pOrigins⟩ := hP R
  obtain ⟨hQj, hQE, hQN, qOrigins⟩ := hQ R
  refine ⟨?_, ?_, ?_, fun L => (pOrigins L).append (qOrigins L)⟩
  · -- retained joins: both are `R`'s, and `R ∪ R = R`
    show (P R).retainedJoins ∪ (Q R).retainedJoins = R.retainedJoins
    rw [hPj, hQj, Finset.union_self]
  · -- join epsilons: both are `R`'s at a retained join, and `min R R = R`
    intro j hj
    show min ((P R).maximumJoinEpsilon j) ((Q R).maximumJoinEpsilon j) =
      R.maximumJoinEpsilon j
    rw [hPE j hj, hQE j hj, min_self]
  · -- normalizations: a new one is new for `P R` or for `Q R`
    intro r hr hrR j hj l hl
    have hr' : r ∈ (P R).normalizations ∪ (Q R).normalizations := hr
    rcases Finset.mem_union.mp hr' with hrP | hrQ
    · exact hPN r hrP hrR j hj l hl
    · exact hQN r hrQ hrR j hj l hl

/- Proof sketch. For `R`, `hQ R` gives `(Q R)`'s joins and epsilons, and `hP (Q R)` those of `P (Q R)`
relative to `Q R`; chain the equalities. A normalization of `P (Q R)` not in `R`'s is either in `Q R`'s
(new for `Q`, vanishing up to `R`'s joins by `hQ R`) or new for `P` at `Q R` (vanishing up to `(Q R)`'s
joins, which are `R`'s).
Source: 03-separation.tex:106–112,1211–1287; 04-calculus.tex:34–42. -/
/-- The composite of two preparations that keep the join controls keeps them.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem preparationKeepsJoins_comp {P Q : PacketRequest m n k b → PacketRequest m n k b}
    (hP : PreparationKeepsJoins P) (hQ : PreparationKeepsJoins Q) :
    PreparationKeepsJoins (fun R => P (Q R)) := by
  intro R
  obtain ⟨hPj, hPe, hPn, pOrigins⟩ := hP (Q R)
  obtain ⟨hQj, hQe, hQn, qOrigins⟩ := hQ R
  refine ⟨hPj.trans hQj, fun j hj => ?_, fun r hr hrR => ?_,
    fun L => (qOrigins L).trans (pOrigins (Q L))⟩
  · have hj' : j ∈ (Q R).retainedJoins := by rw [hQj]; exact hj
    exact (hPe j hj').trans (hQe j hj)
  · by_cases hrQ : r ∈ (Q R).normalizations
    · exact hQn r hrQ hrR
    · have h := hPn r hr hrQ
      rw [hQj] at h
      exact h

end Hilbert16.FrameMaps
