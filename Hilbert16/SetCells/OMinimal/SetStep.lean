import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.Order.OrderClosed
import Hilbert16.Preparation.CylinderGluing
import Hilbert16.Preparation.CylinderPartitions
import Hilbert16.Preparation.DefinableRestriction
import Hilbert16.Preparation.RootCells
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.OMinimal.Definability
import Hilbert16.SetCells.OMinimal.FiberSets
import Hilbert16.SetCells.OMinimal.OrderedStacks
import Hilbert16.SetCells.OMinimal.Statements
/-!
# Compatible decomposition one dimension higher

Let finitely many definable sets in `Space (n + 1)` be given. Their fiber
frontiers have finitely many points in every fiber, by o-minimality of the
line, and a uniform bound on that number gives finitely many definable
functions enumerating them. A compatible analytic refinement of `Space n`
decides, on every base cell, how many such points there are, whether each
graph point lies in each set, and whether each open gap meets each set; it
also makes the enumerating functions analytic.

Over a base cell the enumerating functions are strictly ordered analytic
functions, so they cut its cylinder into graphs and open gaps. A gap meets
no fiber frontier, so it lies in the interior of a fiber or of its
complement. Hence every piece lies in each set or misses it, and the
pieces of all base cells glue to a cylindrical partition.
-/

namespace Hilbert16.SetCells.OMinimal

open Hilbert16.Preparation Set

/-- A preconnected set of reals missing the frontier of `F` lies in the
interior of `F` or in the interior of its complement. -/
theorem subset_interior_or_of_disjoint_frontier {I F : Set ℝ} (hI : IsPreconnected I)
    (hfr : Disjoint I (frontier F)) : I ⊆ interior F ∨ I ⊆ interior Fᶜ := by
  refine hI.subset_or_subset isOpen_interior isOpen_interior ?_ ?_ |>.imp id id
  · exact disjoint_left.mpr fun t h1 h2 => (interior_subset h2) (interior_subset h1)
  · intro t ht
    have hnot : t ∉ frontier F := disjoint_left.mp hfr ht
    by_cases hint : t ∈ interior F
    · exact Or.inl hint
    · right
      rw [interior_compl]
      intro hcl
      exact hnot ⟨hcl, hint⟩

/-- A preconnected set of reals missing the frontier of `F` and meeting `F`
lies in `F`. -/
theorem subset_of_disjoint_frontier_of_mem {I F : Set ℝ} (hI : IsPreconnected I)
    (hfr : Disjoint I (frontier F)) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hF : t₀ ∈ F) : I ⊆ F := by
  rcases subset_interior_or_of_disjoint_frontier hI hfr with h | h
  · exact h.trans interior_subset
  · exact False.elim ((interior_subset (h ht₀)) hF)

/-- An open gap of an ordered tuple is preconnected. -/
theorem isPreconnected_orderedGap {c : ℕ} (v : Fin c → ℝ) (j : Fin (c + 1)) :
    IsPreconnected {t | InOrderedGap v j t} := by
  apply Set.OrdConnected.isPreconnected
  refine ⟨fun a ha b hb t ht => ?_⟩
  refine ⟨fun i hi => lt_of_lt_of_le (ha.1 i hi) ht.1, fun i hi => lt_of_le_of_lt ht.2 (hb.2 i hi)⟩

/-- A constant hypothesis keeps a predicate definable. -/
theorem Def.const_imp {n : ℕ} (p : Prop) {Q : Space n → Prop} (hQ : Def Q) :
    Def (fun x => p → Q x) := by
  by_cases hp : p
  · exact hQ.congr (fun x => by simp only [hp, true_imp_iff])
  · exact Def.true'.congr (fun x => by simp only [hp, false_imp_iff])

/-- The gap condition in terms of the enumerating functions. -/
def InGapAt {n : ℕ} (Y : Set (Space (n + 1))) (K j : ℕ) (x : Space n) (t : ℝ) : Prop :=
  (∀ l : Fin K, l.val < j → fiberPoint Y l.val x < t) ∧
    (∀ l : Fin K, j ≤ l.val → x ∈ countAbove Y l.val → t < fiberPoint Y l.val x)

theorem inGapAt_iff {n : ℕ} {Y : Set (Space (n + 1))} (hfin : ∀ x, (fiber Y x).Finite)
    {K k : ℕ} (hkK : k ≤ K) {x : Space n} (hx : (fiber Y x).ncard = k)
    (j : Fin (k + 1)) (t : ℝ) :
    InGapAt Y K j.val x t ↔ InOrderedGap (fun i : Fin k => fiberPoint Y i.val x) j t := by
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨fun i hi => hlo ⟨i.val, by omega⟩ hi, fun i hi => hhi ⟨i.val, by omega⟩ hi ?_⟩
    rw [mem_countAbove_iff hfin, hx]
    exact i.isLt
  · rintro ⟨hlo, hhi⟩
    refine ⟨fun l hl => hlo ⟨l.val, by have := j.isLt; omega⟩ hl, fun l hl hmem => ?_⟩
    rw [mem_countAbove_iff hfin, hx] at hmem
    exact hhi ⟨l.val, hmem⟩ hl

/-- Compatible analytic cylindrical decomposition one dimension higher. -/
theorem exists_compatible_partition_succ {n : ℕ} (hO : OMinimalLine) (hP : RefinementAt n)
    (hK : FiniteFiberBound n) {M : ℕ} (A : Fin M → Set (Space (n + 1)))
    (hA : ∀ i, GloballySubanalytic (A i)) :
    ∃ D : AnalyticCellPartition (univ : Set (Space (n + 1))),
      ∀ c i, D.cell c ⊆ A i ∨ Disjoint (D.cell c) (A i) := by
  classical
  let Y := frontierSet A
  have hY : GloballySubanalytic Y := globallySubanalytic_frontierSet hA
  have hfin : ∀ x, (fiber Y x).Finite := finite_fiber_frontierSet hO hA
  obtain ⟨K, hKbound⟩ := hK Y hY hfin
  let ξ : Fin K → Space n → ℝ := fun j => fiberPoint Y j.val
  have hξ (j : Fin K) : GloballySubanalyticOn univ (ξ j) :=
    globallySubanalyticOn_fiberPoint hY hfin j.val
  let Bs : Fin K → Set (Space n) := fun j => countAbove Y j.val
  let Ds : Fin K × Fin M → Set (Space n) := fun p =>
    {x | (Fin.snoc x (fiberPoint Y p.1.val x) : Space (n + 1)) ∈ A p.2}
  let Gs : Fin (K + 1) × Fin M → Set (Space n) := fun p =>
    {x | ∃ t, InGapAt Y K p.1.val x t ∧ (Fin.snoc x t : Space (n + 1)) ∈ A p.2}
  let Sι : Fin K ⊕ (Fin K × Fin M) ⊕ (Fin (K + 1) × Fin M) → Set (Space n) :=
    Sum.elim Bs (Sum.elim Ds Gs)
  let eι := Fintype.equivFin (Fin K ⊕ (Fin K × Fin M) ⊕ (Fin (K + 1) × Fin M))
  let S : Fin (Fintype.card (Fin K ⊕ (Fin K × Fin M) ⊕ (Fin (K + 1) × Fin M))) →
      Set (Space n) := fun k => Sι (eι.symm k)
  have hBs (j : Fin K) : GloballySubanalytic (Bs j) := globallySubanalytic_countAbove hY j.val
  have hDs (p : Fin K × Fin M) : GloballySubanalytic (Ds p) := by
    have h : Def (fun x : Space n => ∃ a, (fun z : Space (n + 1) =>
        z (Fin.last n) = fiberPoint Y p.1.val (Fin.init z) ∧ z ∈ A p.2)
          (Fin.snoc x a)) := by
      refine Def.exists' ?_
      simp only [Fin.snoc_init_self]
      exact Def.and (Def.last_eq_fun (hξ p.1)) (Def.of_set (hA p.2))
    refine Def.congr h ?_
    intro x
    simp only [Fin.snoc_last, Fin.init_snoc]
    constructor
    · rintro ⟨a, rfl, ha⟩
      exact ha
    · intro hx
      exact ⟨_, rfl, hx⟩
  have hGs (p : Fin (K + 1) × Fin M) : GloballySubanalytic (Gs p) := by
    refine Def.exists' ?_
    simp only [Fin.snoc_init_self, InGapAt]
    refine Def.and (Def.and ?_ ?_) (Def.of_set (hA p.2))
    · refine Def.forall_fin (fun l => Def.const_imp _ ?_)
      exact Def.fun_lt_last (hξ l)
    · refine Def.forall_fin (fun l => Def.const_imp _ (Def.imp ?_ ?_))
      · exact Def.mem_init (hBs l)
      · exact Def.last_lt_fun (hξ l)
  have hS (k) : GloballySubanalytic (S k) := by
    change GloballySubanalytic (Sι (eι.symm k))
    rcases eι.symm k with j | p | p
    · exact hBs j
    · exact hDs p
    · exact hGs p
  obtain ⟨P, hPsets, hPfun⟩ := hP _ K S ξ hS hξ
  have hdec (c : Fin P.count) (a) : P.cell c ⊆ Sι a ∨ Disjoint (P.cell c) (Sι a) := by
    have h := hPsets c (eι a)
    simpa only [S, Equiv.symm_apply_apply] using h
  have hstack (c : Fin P.count) : ∃ F : AnalyticCellPartition
      {z : Space (n + 1) | Fin.init z ∈ P.cell c},
      (∀ k, (fun z : Space (n + 1) => (Fin.init z : Space n)) '' F.cell k = P.cell c) ∧
      ∀ k i, F.cell k ⊆ A i ∨ Disjoint (F.cell k) (A i) := by
    obtain ⟨x₀, hx₀⟩ := (P.analyticCell c).nonempty
    let kc := (fiber Y x₀).ncard
    have hkK : kc ≤ K := hKbound x₀
    have hconst : ∀ x ∈ P.cell c, (fiber Y x).ncard = kc := by
      intro x hx
      by_contra hne
      have hmin : min (fiber Y x).ncard kc < K := by
        have := hKbound x
        omega
      let j : Fin K := ⟨min (fiber Y x).ncard kc, hmin⟩
      have hx_iff := mem_countAbove_iff hfin j.val x
      have hx₀_iff := mem_countAbove_iff hfin j.val x₀
      rcases hdec c (Sum.inl j) with hsub | hdis
      · have h1 : j.val < (fiber Y x).ncard := hx_iff.mp (hsub hx)
        have h2 : j.val < kc := hx₀_iff.mp (hsub hx₀)
        simp only [j] at h1 h2
        omega
      · have h1 : ¬ j.val < (fiber Y x).ncard := fun h =>
          disjoint_left.mp hdis hx (hx_iff.mpr h)
        have h2 : ¬ j.val < kc := fun h => disjoint_left.mp hdis hx₀ (hx₀_iff.mpr h)
        simp only [j] at h1 h2
        omega
    let g : Fin kc → Space n → ℝ := fun i => fiberPoint Y i.val
    have hgdef (i : Fin kc) : GloballySubanalyticOn (P.cell c) (g i) :=
      GloballySubanalyticOn.mono (hξ ⟨i.val, by have := i.isLt; omega⟩) (P.definableCell c)
        (subset_univ _)
    have hga (i : Fin kc) : AnalyticOn ℝ (g i) (P.cell c) :=
      hPfun c ⟨i.val, by have := i.isLt; omega⟩
    have hmono : ∀ x ∈ P.cell c, StrictMono (fun i => g i x) := by
      intro x hx i i' hii'
      exact fiberPoint_strictMono hfin x hii' (by rw [hconst x hx]; exact i'.isLt)
    obtain ⟨F, _, hproj, _, hshape⟩ :=
      exists_ordered_stack (P.analyticCell c) g hgdef hga hmono
    refine ⟨F, hproj, ?_⟩
    intro k i
    rcases hshape k with ⟨l, hl⟩ | ⟨j, hj⟩
    · rw [hl]
      let jl : Fin K := ⟨l.val, by have := l.isLt; omega⟩
      rcases hdec c (Sum.inr (Sum.inl (jl, i))) with hsub | hdis
      · left
        rintro z ⟨hzc, hzl⟩
        have hmem : (Fin.snoc (Fin.init z) (fiberPoint Y l.val (Fin.init z)) :
            Space (n + 1)) ∈ A i := hsub hzc
        have hz : z (Fin.last n) = fiberPoint Y l.val (Fin.init z) := hzl
        rw [← hz, Fin.snoc_init_self] at hmem
        exact hmem
      · right
        refine disjoint_left.mpr ?_
        rintro z ⟨hzc, hzl⟩ hzA
        have hz : z (Fin.last n) = fiberPoint Y l.val (Fin.init z) := hzl
        refine disjoint_left.mp hdis hzc ?_
        show (Fin.snoc (Fin.init z) (fiberPoint Y l.val (Fin.init z)) : Space (n + 1)) ∈ A i
        rw [← hz, Fin.snoc_init_self]
        exact hzA
    · rw [hj]
      let jg : Fin (K + 1) := ⟨j.val, by have := j.isLt; omega⟩
      rcases hdec c (Sum.inr (Sum.inr (jg, i))) with hsub | hdis
      · left
        rintro z ⟨hzc, hzgap⟩
        obtain ⟨t₀, hgap₀, ht₀⟩ := hsub hzc
        have hcount := hconst _ hzc
        have hgap₀' := (inGapAt_iff hfin hkK hcount j t₀).mp hgap₀
        have hdisjfr : Disjoint {t | InOrderedGap (fun i : Fin kc => g i (Fin.init z)) j t}
            (frontier (fiber (A i) (Fin.init z))) := by
          refine disjoint_left.mpr ?_
          intro t ht hfr
          have htY : t ∈ fiber Y (Fin.init z) := by
            change t ∈ fiber (frontierSet A) (Fin.init z)
            rw [fiber_frontierSet]
            exact mem_iUnion.mpr ⟨i, hfr⟩
          obtain ⟨l, hl, rfl⟩ := (mem_fiber_iff_fiberPoint hfin _ t).mp htY
          rw [hcount] at hl
          exact ht.ne_entry ⟨l, hl⟩ rfl
        have hsubF := subset_of_disjoint_frontier_of_mem
          (isPreconnected_orderedGap _ j) hdisjfr hgap₀' ht₀
        have hzF : z (Fin.last n) ∈ fiber (A i) (Fin.init z) := hsubF hzgap
        rw [mem_fiber, Fin.snoc_init_self] at hzF
        exact hzF
      · right
        refine disjoint_left.mpr ?_
        rintro z ⟨hzc, hzgap⟩ hzA
        have hcount := hconst _ hzc
        refine disjoint_left.mp hdis hzc ⟨z (Fin.last n), ?_, ?_⟩
        · exact (inGapAt_iff hfin hkK hcount j _).mpr hzgap
        · rw [Fin.snoc_init_self]
          exact hzA
  choose F hFproj hFcompat using hstack
  obtain ⟨G, e, _, hG⟩ := exists_cylinder_partition_gluing P F hFproj
  let D : AnalyticCellPartition (univ : Set (Space (n + 1))) :=
    { count := G.count
      cell := G.cell
      analyticCell := G.analyticCell
      definableCell := G.definableCell
      cover := fun z => by
        have h := G.cover z
        simp only [mem_ofPred_eq, mem_univ, true_iff] at h ⊢
        exact h
      disjoint := G.disjoint
      cylindrical := G.cylindrical }
  refine ⟨D, ?_⟩
  intro c i
  change G.cell c ⊆ A i ∨ Disjoint (G.cell c) (A i)
  rw [hG c]
  exact hFcompat _ _ _

end Hilbert16.SetCells.OMinimal
