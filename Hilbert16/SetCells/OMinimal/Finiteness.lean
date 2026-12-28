import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Hilbert16.Preparation.Cells
import Hilbert16.Preparation.DefinableCells
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.RootCells
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Basic
import Hilbert16.SetCells.OMinimal.CellCharts
import Hilbert16.SetCells.OMinimal.CellClosure
import Hilbert16.SetCells.OMinimal.Definability
import Hilbert16.SetCells.OMinimal.FiberSets
import Hilbert16.SetCells.OMinimal.FunctionStep
import Hilbert16.SetCells.OMinimal.GoodPointFacts
import Hilbert16.SetCells.OMinimal.GoodPoints
import Hilbert16.SetCells.OMinimal.Statements
/-!
# Uniform bounds for finite fibers

Let `Y ⊆ Space (d + 1)` be definable with finite fibers, and assume compatible
analytic refinement in all dimensions up to `d`. Then the fibers of `Y`
have uniformly bounded size.

The proof is by induction on the number of free coordinates of a base
cell. A cell is transported to the open set of its free coordinates. The
non-good points of that open set form a definable set with empty interior:
by the Baire theorem some class of constant fiber size is somewhere dense,
refinement gives an open cell inside it on which the enumerating functions
of the fibers are continuous, and the points of that cell are good. A
refinement deciding the open set and its non-good part has cells of two
kinds. Cells of good points have constant fiber size, since the size is
locally constant at good points and cells are preconnected. Cells of
non-good points have fewer free coordinates, so the induction applies.
-/

namespace Hilbert16.SetCells.OMinimal

open Hilbert16.Preparation Set

/-- If finitely many closures cover a nonempty open set, one has interior points. -/
theorem exists_interior_closure_nonempty {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (F : ι → Set X) {W : Set X} (hW : IsOpen W) (hne : W.Nonempty)
    (hsub : W ⊆ ⋃ i, closure (F i)) : ∃ i, (interior (closure (F i))).Nonempty := by
  classical
  by_contra hall
  push_neg at hall
  have hint : ∀ s : Finset ι, interior (⋃ i ∈ s, closure (F i)) = ∅ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
        rw [Finset.set_biUnion_insert, union_comm,
          interior_union_isClosed_of_interior_empty
            (isClosed_biUnion_finset fun i _ => isClosed_closure)
            (hall a), ih]
  have h := hint Finset.univ
  simp only [Finset.mem_univ, iUnion_true] at h
  have : W ⊆ interior (⋃ i, closure (F i)) := interior_maximal hsub hW
  rw [h] at this
  obtain ⟨x, hx⟩ := hne
  exact this hx

/-- Inside a definable set whose closure contains a nonempty open set lies a
nonempty open cell on which given definable functions are analytic. -/
theorem exists_open_cell {d N : ℕ} (hP : RefinementAt d) {S : Set (Space d)}
    (hS : GloballySubanalytic S) {W : Set (Space d)} (hW : IsOpen W) (hne : W.Nonempty)
    (hsub : W ⊆ closure S) (f : Fin N → Space d → ℝ)
    (hf : ∀ j, GloballySubanalyticOn univ (f j)) :
    ∃ E : Set (Space d), IsAnalyticCell E ∧ IsOpen E ∧ E.Nonempty ∧ E ⊆ S ∧
      ∀ j, AnalyticOn ℝ (f j) E := by
  classical
  obtain ⟨D, hD, hDf⟩ := hP 1 N (fun _ => S) f (fun _ => hS) hf
  let I := {c : Fin D.count // D.cell c ⊆ S}
  have hScover : S ⊆ ⋃ c : I, D.cell c.1 := by
    intro x hx
    obtain ⟨c, hc⟩ := (D.cover x).mp (mem_univ x)
    rcases hD c 0 with hsubc | hdis
    · exact mem_iUnion.mpr ⟨⟨c, hsubc⟩, hc⟩
    · exact absurd hx (disjoint_left.mp hdis hc)
  have hcl : W ⊆ ⋃ c : I, closure (D.cell c.1) := by
    refine hsub.trans ?_
    rw [← closure_iUnion_of_finite]
    exact closure_mono hScover
  obtain ⟨c, hc⟩ := exists_interior_closure_nonempty (fun c : I => D.cell c.1) hW hne hcl
  exact ⟨D.cell c.1, D.analyticCell c.1,
    IsAnalyticCell.isOpen_of_interior_closure (D.analyticCell c.1) hc, (D.analyticCell c.1).nonempty, c.2,
    fun j => hDf c.1 j⟩

/-- The base points over which the fiber has exactly `k` points. -/
def countEq {d : ℕ} (Y : Set (Space (d + 1))) (k : ℕ) : Set (Space d) :=
  {x | (fiber Y x).ncard = k}

theorem globallySubanalytic_countEq {d : ℕ} {Y : Set (Space (d + 1))}
    (hY : GloballySubanalytic Y) (hfin : ∀ x, (fiber Y x).Finite) (k : ℕ) :
    GloballySubanalytic (countEq Y k) := by
  have h : Def (fun x : Space d => (k = 0 ∨ x ∈ countAbove Y (k - 1)) ∧ x ∉ countAbove Y k) := by
    refine Def.and (Def.or ?_ (Def.of_set (globallySubanalytic_countAbove hY _)))
      (Def.of_set (globallySubanalytic_countAbove hY _)).not
    by_cases hk : k = 0
    · exact Def.true'.congr (fun _ => by simp only [hk])
    · exact Def.false'.congr (fun _ => by simp only [hk])
  refine Def.congr h ?_
  intro x
  rw [mem_countAbove_iff hfin, mem_countAbove_iff hfin]
  omega

/-- A definable set containing a nonempty open set contains a good point. -/
theorem exists_goodPt_of_interior {d : ℕ} (hP : RefinementAt d) {Y : Set (Space (d + 1))}
    (hY : GloballySubanalytic Y) (hfin : ∀ x, (fiber Y x).Finite) {T : Set (Space d)}
    (hT : GloballySubanalytic T) {V : Set (Space d)} (hV : IsOpen V) (hne : V.Nonempty)
    (hVT : V ⊆ T) : ∃ x ∈ T, GoodPt Y x := by
  classical
  let f : ℕ → Set (Space d) := fun k => closure (countEq Y k ∩ V) ∪ Vᶜ
  have hfc (k) : IsClosed (f k) := isClosed_closure.union hV.isClosed_compl
  have hfU : ⋃ k, f k = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ V
    · exact mem_iUnion.mpr ⟨(fiber Y x).ncard, Or.inl (subset_closure ⟨rfl, hx⟩)⟩
    · exact mem_iUnion.mpr ⟨0, Or.inr hx⟩
  have hdense := dense_iUnion_interior_of_closed hfc hfU
  obtain ⟨p, hpV, hp⟩ := hdense.inter_open_nonempty V hV hne
  obtain ⟨k, hpk⟩ := mem_iUnion.mp hp
  let W := V ∩ interior (f k)
  have hW : IsOpen W := hV.inter isOpen_interior
  have hWsub : W ⊆ closure (countEq Y k ∩ T) := by
    intro q hq
    rcases interior_subset hq.2 with h | h
    · exact closure_mono (inter_subset_inter_right _ hVT) h
    · exact absurd hq.1 h
  obtain ⟨E, hE, hEopen, hEne, hEsub, _⟩ := exists_open_cell (N := 0) hP
    ((globallySubanalytic_countEq hY hfin k).inter hT) hW ⟨p, hpV, hpk⟩ hWsub
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  let ξ : Fin k → Space d → ℝ := fun j => fiberPoint Y j.val
  obtain ⟨E', _, hE'open, ⟨x, hx⟩, hE'sub, hξa⟩ := exists_open_cell hP
    hE.globallySubanalytic hEopen hEne subset_closure ξ
    (fun j => globallySubanalyticOn_fiberPoint hY hfin j.val)
  refine ⟨x, (hEsub (hE'sub hx)).2, ?_⟩
  have hcount (x' : Space d) (hx' : x' ∈ E') : (fiber Y x').ncard = k :=
    (hEsub (hE'sub hx')).1
  refine goodPt_of_branches hE'open hx ξ
    (fun j => (hξa j).continuousOn.continuousAt (hE'open.mem_nhds hx)) ?_ ?_
  · intro i j hij
    by_contra hne'
    rcases lt_or_gt_of_ne (fun h => hne' (Fin.ext h)) with hlt | hlt
    · have := fiberPoint_strictMono hfin x hlt (by rw [hcount x hx]; exact j.isLt)
      exact absurd hij (ne_of_lt this)
    · have := fiberPoint_strictMono hfin x hlt (by rw [hcount x hx]; exact i.isLt)
      exact absurd hij (ne_of_gt this)
  · intro x' hx' t
    rw [mem_fiber_iff_fiberPoint hfin, hcount x' hx']
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, j.isLt, rfl⟩

/-- Fiber sizes are constant on a preconnected set of good points. -/
theorem ncard_eq_of_preconnected_goodPt {d : ℕ} {Y : Set (Space (d + 1))}
    (hfin : ∀ x, (fiber Y x).Finite) {E : Set (Space d)} (hE : IsPreconnected E)
    (hgood : ∀ x ∈ E, GoodPt Y x) {x y : Space d} (hx : x ∈ E) (hy : y ∈ E) :
    (fiber Y x).ncard = (fiber Y y).ncard := by
  refine hE.constant (f := fun x => (fiber Y x).ncard) ?_ hx hy
  intro z hz
  obtain ⟨η, hη, hbox⟩ := exists_box_ncard_eq_of_goodPt (hgood z hz) (hfin z)
  have hev : (fun x => (fiber Y x).ncard) =ᶠ[nhds z] fun _ => (fiber Y z).ncard := by
    filter_upwards [Metric.ball_mem_nhds z hη] with w hw
    exact hbox w ((inBox_iff hη).mpr hw)
  exact (continuousAt_const.congr hev.symm).continuousWithinAt

/-- The transport of a family over a cell to the free coordinates of the cell. -/
def transportFamily {d : ℕ} (Y : Set (Space (d + 1))) (C : Set (Space d))
    (F : Finset (Fin d)) : Set (Space (F.card + 1)) :=
  {v | ∃ x : Space d, x ∈ C ∧ (∀ i, x (F.orderIsoOfFin rfl i) = Fin.init v i) ∧
    (Fin.snoc x (v (Fin.last F.card)) : Space (d + 1)) ∈ Y}

theorem globallySubanalytic_transportFamily {d : ℕ} {Y : Set (Space (d + 1))}
    (hY : GloballySubanalytic Y) {C : Set (Space d)} (hC : GloballySubanalytic C)
    (F : Finset (Fin d)) : GloballySubanalytic (transportFamily Y C F) := by
  refine Def.existsBlock ?_
  refine Def.and ?_ (Def.and ?_ ?_)
  · exact Def.mem hC (F := fun j w => Def.rightBlock w j) (fun j => IsPoly.coord _)
  · exact Def.forall_fin (fun i => Def.eq (IsPoly.coord _) (IsPoly.coord _))
  · exact Def.mem_snoc hY (F := fun j w => Def.rightBlock w j) (fun j => IsPoly.coord _)
      (IsPoly.coord _)

theorem fiber_transportFamily {d : ℕ} {Y : Set (Space (d + 1))} {C : Set (Space d)}
    {F : Finset (Fin d)} (hF : (↑F : Set (Fin d)) = freeSet C) {x : Space d} (hx : x ∈ C) :
    fiber (transportFamily Y C F) (freeProj F x) = fiber Y x := by
  ext t
  simp only [mem_fiber, transportFamily, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
  constructor
  · rintro ⟨x', hx', hagree, ht⟩
    have : x' = x := freeProj_injOn hF hx' hx (funext hagree)
    rwa [this] at ht
  · intro ht
    exact ⟨x, hx, fun i => rfl, ht⟩

theorem fiber_transportFamily_finite {d : ℕ} {Y : Set (Space (d + 1))}
    (hfin : ∀ x, (fiber Y x).Finite) {C : Set (Space d)} {F : Finset (Fin d)}
    (hF : (↑F : Set (Fin d)) = freeSet C) (u : Space F.card) :
    (fiber (transportFamily Y C F) u).Finite := by
  by_cases hu : ∃ x, x ∈ C ∧ freeProj F x = u
  · obtain ⟨x, hx, rfl⟩ := hu
    rw [fiber_transportFamily hF hx]
    exact hfin x
  · convert finite_empty
    ext t
    simp only [mem_fiber, transportFamily, mem_ofPred_eq, Fin.init_snoc, mem_empty_iff_false,
      iff_false]
    rintro ⟨x, hx, hagree, _⟩
    exact hu ⟨x, hx, funext hagree⟩

/-- Uniform fiber bounds over cells, by induction on the number of free coordinates. -/
theorem exists_bound_on_cell {n : ℕ} (hP : ∀ d, d ≤ n → RefinementAt d) :
    ∀ m d, d ≤ n → ∀ Y : Set (Space (d + 1)), GloballySubanalytic Y →
      (∀ x, (fiber Y x).Finite) → ∀ C : Set (Space d), IsAnalyticCell C →
      GloballySubanalytic C → (freeSet C).ncard ≤ m →
        ∃ K : ℕ, ∀ x ∈ C, (fiber Y x).ncard ≤ K := by
  classical
  intro m
  induction m with
  | zero =>
      intro d _ Y _ _ C hC _ hm
      obtain ⟨x₀, hx₀⟩ := hC.nonempty
      have hfree : freeSet C = ∅ := by
        have h0 : (freeSet C).ncard = 0 := Nat.le_zero.mp hm
        exact (ncard_eq_zero (toFinite _)).mp h0
      refine ⟨(fiber Y x₀).ncard, fun x hx => ?_⟩
      have : x = x₀ := eq_of_forall_freeSet hx hx₀ (fun k hk => by
        rw [hfree] at hk
        exact absurd hk (Set.notMem_empty k))
      rw [this]
  | succ m ih =>
      intro d hd Y hY hfin C hC hCdef hm
      by_cases hlt : (freeSet C).ncard ≤ m
      · exact ih d hd Y hY hfin C hC hCdef hlt
      let F : Finset (Fin d) := Finset.univ.filter (· ∈ freeSet C)
      have hF : (↑F : Set (Fin d)) = freeSet C := by
        ext k
        simp only [F, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
      have hFcard : F.card = (freeSet C).ncard := by
        rw [← hF, ncard_coe_finset]
      have hmF : F.card = m + 1 := by omega
      have hFd : F.card ≤ n := by
        have := ncard_freeSet_le C
        omega
      let U : Set (Space F.card) := freeProj F '' C
      have hUdef : GloballySubanalytic U := globallySubanalytic_image_freeProj hCdef F
      let Y' := transportFamily Y C F
      have hY' : GloballySubanalytic Y' := globallySubanalytic_transportFamily hY hCdef F
      have hfin' : ∀ u, (fiber Y' u).Finite := fiber_transportFamily_finite hfin hF
      let Bad : Set (Space F.card) := {u | u ∈ U ∧ ¬ GoodPt Y' u}
      have hBad : GloballySubanalytic Bad :=
        Def.and (Def.of_set hUdef) (def_goodPt hY').not
      have hPF := hP F.card hFd
      have hBadint : interior Bad = ∅ := by
        by_contra hne
        obtain ⟨x, hxBad, hxgood⟩ := exists_goodPt_of_interior hPF hY' hfin' hBad
          isOpen_interior (nonempty_iff_ne_empty.mpr hne) interior_subset
        exact hxBad.2 hxgood
      let S2 : Fin 2 → Set (Space F.card) := ![U, Bad]
      obtain ⟨D, hD, _⟩ := hPF 2 0 S2 (fun j => Fin.elim0 j)
        (fun i => by fin_cases i <;> simpa [S2]) (fun j => Fin.elim0 j)
      have hcell (c : Fin D.count) :
          ∃ K : ℕ, ∀ u ∈ D.cell c, u ∈ U → (fiber Y' u).ncard ≤ K := by
        rcases hD c 0 with hU | hU
        · rcases hD c 1 with hB | hB
          · have hBad' : D.cell c ⊆ Bad := by simpa [S2] using hB
            have hnot : freeSet (D.cell c) ≠ univ := by
              intro huniv
              have hopen := IsAnalyticCell.isOpen_of_freeSet_eq_univ (D.analyticCell c) huniv
              have := interior_maximal hBad' hopen
              rw [hBadint] at this
              obtain ⟨u, hu⟩ := (D.analyticCell c).nonempty
              exact this hu
            have hlt' : (freeSet (D.cell c)).ncard ≤ m := by
              have h1 : (freeSet (D.cell c)).ncard < (univ : Set (Fin F.card)).ncard :=
                ncard_lt_ncard (ssubset_univ_iff.mpr hnot)
              rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
              omega
            obtain ⟨K, hK⟩ := ih F.card hFd Y' hY' hfin' (D.cell c) (D.analyticCell c)
              (D.definableCell c) hlt'
            exact ⟨K, fun u hu _ => hK u hu⟩
          · have hgood : ∀ u ∈ D.cell c, GoodPt Y' u := by
              intro u hu
              by_contra hng
              have hUc : D.cell c ⊆ U := by simpa [S2] using hU
              have hdis : Disjoint (D.cell c) Bad := by simpa [S2] using hB
              exact disjoint_left.mp hdis hu ⟨hUc hu, hng⟩
            obtain ⟨u₀, hu₀⟩ := (D.analyticCell c).nonempty
            refine ⟨(fiber Y' u₀).ncard, fun u hu _ => le_of_eq ?_⟩
            exact ncard_eq_of_preconnected_goodPt hfin' (D.analyticCell c).isPreconnected
              hgood hu hu₀
        · refine ⟨0, fun u hu huU => ?_⟩
          exact absurd huU (disjoint_left.mp (by simpa [S2] using hU) hu)
      choose K hK using hcell
      refine ⟨∑ c, K c, fun x hx => ?_⟩
      have hu : freeProj F x ∈ U := ⟨x, hx, rfl⟩
      obtain ⟨c, hc⟩ := (D.cover (freeProj F x)).mp (mem_univ _)
      have h1 := hK c _ hc hu
      rw [fiber_transportFamily hF hx] at h1
      exact le_trans h1 (Finset.single_le_sum (f := K) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c))

/-- The finiteness lemma: refinement up to dimension `n` bounds finite fibers
of definable sets in `Space (n + 1)` uniformly. -/
theorem finiteFiberBound_of_refinement {n : ℕ} (hP : ∀ d, d ≤ n → RefinementAt d) :
    FiniteFiberBound n := by
  intro Y hY hfin
  obtain ⟨K, hK⟩ := exists_bound_on_cell hP n n le_rfl Y hY hfin univ (IsAnalyticCell.univ n)
    GloballySubanalytic.univ (ncard_freeSet_le _)
  exact ⟨K, fun x => hK x (mem_univ x)⟩

end Hilbert16.SetCells.OMinimal
