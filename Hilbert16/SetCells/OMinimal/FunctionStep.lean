import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Hilbert16.Preparation.RootCells
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.OMinimal.CellCharts
import Hilbert16.SetCells.OMinimal.Definability
import Hilbert16.SetCells.OMinimal.SetStep
import Hilbert16.SetCells.OMinimal.Statements
/-!
# Analytic definable functions on refined cells

Let a definable function be given on the whole space and an analytic cell
`C`. Read through the projection of `C` onto its free coordinates, the
function becomes a definable function on an open definable set, so by
generic analyticity it is analytic outside a definable set with empty
interior. The corresponding bad part of `C` is definable, the function
agrees on `C` with an analytic function near every other point, and no
cell with the same free coordinates as `C` fits inside the bad part,
since such a cell projects onto a nonempty open set.

Refining repeatedly, with the previous cells and their bad parts added to
the family, lowers the number of free coordinates of every cell on which
some function may fail to be analytic. After as many rounds as there are
coordinates, every function is analytic on every cell.
-/

namespace Hilbert16.SetCells.OMinimal

open Hilbert16.Preparation Set

/-- The free projection as a continuous linear map. -/
def freeProjCLM {N : ℕ} (F : Finset (Fin N)) : Space N →L[ℝ] Space F.card :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (F.orderIsoOfFin rfl i : Fin N))

theorem freeProjCLM_apply {N : ℕ} (F : Finset (Fin N)) (z : Space N) :
    freeProjCLM F z = freeProj F z := rfl

/-- The bad part of a cell for one definable function. -/
theorem exists_badPart {N : ℕ} (hΩ : GenericAnalyticity) {C : Set (Space N)}
    (hC : IsAnalyticCell C) (hCdef : GloballySubanalytic C) {g : Space N → ℝ}
    (hg : GloballySubanalyticOn univ g) :
    ∃ Bad : Set (Space N), Bad ⊆ C ∧ GloballySubanalytic Bad ∧
      (∀ z ∈ C, z ∉ Bad → ∃ G : Space N → ℝ, AnalyticAt ℝ G z ∧ ∀ w ∈ C, G w = g w) ∧
      ∀ E : Set (Space N), IsAnalyticCell E → E ⊆ Bad → freeSet E ≠ freeSet C := by
  classical
  let F : Finset (Fin N) := Finset.univ.filter (· ∈ freeSet C)
  have hF : (↑F : Set (Fin N)) = freeSet C := by
    ext k
    simp only [F, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
  let U : Set (Space F.card) := freeProj F '' C
  have hUopen : IsOpen U := isOpen_image_freeProj (hF ▸ IsAnalyticCell.openProj hC)
  have hUdef : GloballySubanalytic U := globallySubanalytic_image_freeProj hCdef F
  have hinj : InjOn (freeProj F) C := freeProj_injOn hF
  let φ : Space F.card → ℝ := fun u =>
    if h : ∃ z, z ∈ C ∧ freeProj F z = u then g h.choose else 0
  have hφ (z : Space N) (hz : z ∈ C) : φ (freeProj F z) = g z := by
    have h : ∃ z', z' ∈ C ∧ freeProj F z' = freeProj F z := ⟨z, hz, rfl⟩
    simp only [φ, h, dite_true]
    rw [hinj h.choose_spec.1 hz h.choose_spec.2]
  have hφdef : GloballySubanalyticOn U φ := by
    have h : Def (fun v : Space (F.card + 1) => ∃ z : Space N,
        z ∈ C ∧ (∀ i, z (F.orderIsoOfFin rfl i) = Fin.init v i) ∧
          (Fin.snoc z (v (Fin.last F.card)) : Space (N + 1)) ∈
            {y : Space (N + 1) | Fin.init y ∈ univ ∧ y (Fin.last N) = g (Fin.init y)}) := by
      refine Def.existsBlock ?_
      refine Def.and ?_ (Def.and ?_ ?_)
      · exact Def.mem hCdef (F := fun j w => Def.rightBlock w j) (fun j => IsPoly.coord _)
      · exact Def.forall_fin (fun i => Def.eq (IsPoly.coord _) (IsPoly.coord _))
      · exact Def.mem_snoc hg (F := fun j w => Def.rightBlock w j) (fun j => IsPoly.coord _)
          (IsPoly.coord _)
    unfold GloballySubanalyticOn
    refine Def.congr h ?_
    intro v
    simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, mem_univ, true_and]
    constructor
    · rintro ⟨z, hz, hzv, hval⟩
      have hpz : freeProj F z = Fin.init v := funext hzv
      refine ⟨⟨z, hz, hpz⟩, ?_⟩
      rw [hval, ← hpz, hφ z hz]
    · rintro ⟨⟨z, hz, hpz⟩, hval⟩
      refine ⟨z, hz, fun i => congrFun hpz i, ?_⟩
      rw [hval, ← hpz, hφ z hz]
  obtain ⟨Z, hZU, hZdef, hZint, hZan⟩ := hΩ _ U φ hUopen hUdef hφdef
  let Bad : Set (Space N) := {z | z ∈ C ∧ freeProj F z ∈ Z}
  refine ⟨Bad, fun z hz => hz.1, ?_, ?_, ?_⟩
  · exact Def.and (Def.of_set hCdef)
      ((Def.mem hZdef (F := fun i (z : Space N) => z (F.orderIsoOfFin rfl i : Fin N))
        (fun i => IsPoly.coord _)).congr (fun z => Iff.rfl))
  · intro z hz hzbad
    refine ⟨φ ∘ freeProjCLM F, ?_, fun w hw => hφ w hw⟩
    have hu : freeProj F z ∈ U := ⟨z, hz, rfl⟩
    have hzZ : freeProj F z ∉ Z := fun h => hzbad ⟨hz, h⟩
    exact (hZan _ hu hzZ).comp ((freeProjCLM F).analyticAt z)
  · intro E hE hEbad hfree
    have hFE : (↑F : Set (Fin N)) = freeSet E := hF.trans hfree.symm
    have hopen : IsOpen (freeProj F '' E) := isOpen_image_freeProj (hFE ▸ IsAnalyticCell.openProj hE)
    have hsub : freeProj F '' E ⊆ interior Z := by
      rw [hopen.subset_interior_iff]
      rintro _ ⟨z, hz, rfl⟩
      exact (hEbad hz).2
    obtain ⟨z, hz⟩ := hE.nonempty
    rw [hZint] at hsub
    exact hsub ⟨z, hz, rfl⟩

/-- A cell of a compatible refinement lies in one cell of the coarser partition. -/
theorem exists_parent_cell {N : ℕ} (D D' : AnalyticCellPartition (univ : Set (Space N)))
    (hcompat : ∀ c' c, D'.cell c' ⊆ D.cell c ∨ Disjoint (D'.cell c') (D.cell c))
    (c' : Fin D'.count) : ∃ c, D'.cell c' ⊆ D.cell c := by
  obtain ⟨z, hz⟩ := (D'.analyticCell c').nonempty
  obtain ⟨c, hc⟩ := (D.cover z).mp (mem_univ z)
  refine ⟨c, ?_⟩
  rcases hcompat c' c with h | h
  · exact h
  · exact absurd hc (disjoint_left.mp h hz)

theorem ncard_freeSet_le {N : ℕ} (C : Set (Space N)) : (freeSet C).ncard ≤ N := by
  calc (freeSet C).ncard ≤ (univ : Set (Fin N)).ncard := ncard_le_ncard (subset_univ _)
    _ = N := by rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Compatible analytic refinement one dimension higher. -/
theorem refinementAt_succ {n : ℕ} (hO : OMinimalLine) (hΩ : GenericAnalyticity)
    (hP : RefinementAt n) (hK : FiniteFiberBound n) : RefinementAt (n + 1) := by
  classical
  intro M Nf A g hA hg
  have claim : ∀ m : ℕ, ∃ D : AnalyticCellPartition (univ : Set (Space (n + 1))),
      (∀ c i, D.cell c ⊆ A i ∨ Disjoint (D.cell c) (A i)) ∧
      ∀ c, n + 2 ≤ (freeSet (D.cell c)).ncard + m → ∀ j, AnalyticOn ℝ (g j) (D.cell c) := by
    intro m
    induction m with
    | zero =>
        obtain ⟨D, hD⟩ := exists_compatible_partition_succ hO hP hK A hA
        refine ⟨D, hD, fun c hc => ?_⟩
        have := ncard_freeSet_le (D.cell c)
        omega
    | succ m ih =>
        obtain ⟨D, hDA, hDgood⟩ := ih
        have hbad (c : Fin D.count) (j : Fin Nf) := exists_badPart hΩ (D.analyticCell c)
          (D.definableCell c) (hg j)
        choose Bad hBadsub hBaddef hBadgood hBadcell using hbad
        let T : Fin M ⊕ Fin D.count ⊕ (Fin D.count × Fin Nf) → Set (Space (n + 1)) :=
          Sum.elim A (Sum.elim D.cell (fun p => Bad p.1 p.2))
        let eT := Fintype.equivFin (Fin M ⊕ Fin D.count ⊕ (Fin D.count × Fin Nf))
        have hT (k) : GloballySubanalytic (T (eT.symm k)) := by
          rcases eT.symm k with i | c | p
          · exact hA i
          · exact D.definableCell c
          · exact hBaddef p.1 p.2
        obtain ⟨D', hD'⟩ := exists_compatible_partition_succ hO hP hK
          (fun k => T (eT.symm k)) hT
        have hdec (c') (a) : D'.cell c' ⊆ T a ∨ Disjoint (D'.cell c') (T a) := by
          have h := hD' c' (eT a)
          simpa only [Equiv.symm_apply_apply] using h
        refine ⟨D', fun c' i => hdec c' (Sum.inl i), fun c' hc' j => ?_⟩
        obtain ⟨c, hcc⟩ := exists_parent_cell D D' (fun c' c => hdec c' (Sum.inr (Sum.inl c))) c'
        have hmono := freeSet_mono hcc
        have hle : (freeSet (D'.cell c')).ncard ≤ (freeSet (D.cell c)).ncard :=
          ncard_le_ncard hmono
        by_cases hpar : n + 2 ≤ (freeSet (D.cell c)).ncard + m
        · exact (hDgood c hpar j).mono hcc
        · have heq : freeSet (D'.cell c') = freeSet (D.cell c) :=
            eq_of_subset_of_ncard_le hmono (by omega)
          rcases hdec c' (Sum.inr (Sum.inr (c, j))) with hsub | hdis
          · exact absurd heq (hBadcell c j _ (D'.analyticCell c') hsub)
          · intro z hz
            have hzC := hcc hz
            have hzbad : z ∉ Bad c j := fun h => disjoint_left.mp hdis hz h
            obtain ⟨G, hG, hGeq⟩ := hBadgood c j z hzC hzbad
            exact hG.analyticWithinAt.congr (fun w hw => (hGeq w (hcc hw)).symm)
              (hGeq z hzC).symm
  obtain ⟨D, hDA, hDgood⟩ := claim (n + 2)
  exact ⟨D, hDA, fun c j => hDgood c (by omega) j⟩

end Hilbert16.SetCells.OMinimal
