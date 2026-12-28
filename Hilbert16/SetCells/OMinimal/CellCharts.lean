import Mathlib.Data.Finset.Sort
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Order.Fin.Basic
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.OMinimal.Definability
/-!
# Free coordinates of analytic cells

A coordinate of a set is free when two points of the set agree in all
earlier coordinates and differ in it. A point of a set is determined by its
free coordinates, and a subset has no more free coordinates than the set.

An analytic cylindrical cell projects openly onto its free coordinates:
near a point of the cell, every prescription of nearby free coordinates is
realized by a nearby point of the cell. The free coordinates of a cell
over a base are those of the base, together with the last coordinate
exactly when the cell is not a graph. Consequently the projection of a
cell to its free coordinates, listed in increasing order, is an open
subset of the corresponding coordinate space.
-/

namespace Hilbert16.SetCells.OMinimal

open Hilbert16.Preparation Set

/-- The free coordinates of a set. -/
def freeSet {N : ℕ} (C : Set (Space N)) : Set (Fin N) :=
  {k | ∃ z ∈ C, ∃ w ∈ C, (∀ j, j < k → z j = w j) ∧ z k ≠ w k}

theorem freeSet_mono {N : ℕ} {E C : Set (Space N)} (h : E ⊆ C) : freeSet E ⊆ freeSet C := by
  rintro k ⟨z, hz, w, hw, hlt, hk⟩
  exact ⟨z, h hz, w, h hw, hlt, hk⟩

/-- A point of a set is determined by its free coordinates. -/
theorem eq_of_forall_freeSet {N : ℕ} {C : Set (Space N)} {z w : Space N} (hz : z ∈ C)
    (hw : w ∈ C) (h : ∀ k ∈ freeSet C, z k = w k) : z = w := by
  classical
  by_contra hne
  have hex : (Finset.univ.filter (fun k => z k ≠ w k)).Nonempty := by
    by_contra hemp
    apply hne
    funext k
    by_contra hk
    exact hemp ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k := (Finset.univ.filter (fun k => z k ≠ w k)).min' hex
  have hk : z k ≠ w k := (Finset.mem_filter.mp ((Finset.univ.filter _).min'_mem hex)).2
  apply hk
  apply h
  refine ⟨z, hz, w, hw, fun j hj => ?_, hk⟩
  by_contra hjne
  have hmem : j ∈ Finset.univ.filter (fun k => z k ≠ w k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
  exact absurd ((Finset.univ.filter _).min'_le j hmem) (not_le.mpr hj)

/-- Earlier free coordinates of a set over a base are those of the base. -/
theorem castSucc_mem_freeSet_iff {n : ℕ} {C : Set (Space (n + 1))} {B : Set (Space n)}
    (hB : (fun z : Space (n + 1) => (Fin.init z : Space n)) '' C = B) (k : Fin n) :
    Fin.castSucc k ∈ freeSet C ↔ k ∈ freeSet B := by
  constructor
  · rintro ⟨z, hz, w, hw, hlt, hk⟩
    refine ⟨Fin.init z, hB ▸ mem_image_of_mem _ hz, Fin.init w, hB ▸ mem_image_of_mem _ hw,
      fun j hj => hlt (Fin.castSucc j) (Fin.castSucc_lt_castSucc_iff.mpr hj), hk⟩
  · rintro ⟨b, hb, b', hb', hlt, hk⟩
    rw [← hB] at hb hb'
    obtain ⟨z, hz, rfl⟩ := hb
    obtain ⟨w, hw, rfl⟩ := hb'
    refine ⟨z, hz, w, hw, fun j hj => ?_, hk⟩
    have hjn : (j : ℕ) < n := lt_trans hj (Fin.castSucc_lt_last k)
    have := hlt (j.castLT hjn) (by
      rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castLT]
      exact hj)
    simpa only [Fin.init, Fin.castSucc_castLT] using this

/-- The last coordinate is free exactly when some fiber has two points. -/
theorem last_mem_freeSet_iff {n : ℕ} {C : Set (Space (n + 1))} :
    Fin.last n ∈ freeSet C ↔
      ∃ z ∈ C, ∃ w ∈ C, Fin.init z = Fin.init w ∧ z (Fin.last n) ≠ w (Fin.last n) := by
  constructor
  · rintro ⟨z, hz, w, hw, hlt, hk⟩
    refine ⟨z, hz, w, hw, ?_, hk⟩
    funext j
    exact hlt (Fin.castSucc j) (Fin.castSucc_lt_last j)
  · rintro ⟨z, hz, w, hw, hinit, hk⟩
    refine ⟨z, hz, w, hw, fun j hj => ?_, hk⟩
    have hjn : (j : ℕ) < n := hj
    have := congrFun hinit (j.castLT hjn)
    simpa only [Fin.init, Fin.castSucc_castLT] using this

/-- Near every point, nearby values of the coordinates in `F` are realized
by nearby points of `E`. -/
def OpenProj {N : ℕ} (E : Set (Space N)) (F : Set (Fin N)) : Prop :=
  ∀ z ∈ E, ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ u : Space N, (∀ k ∈ F, |u k - z k| < ε) →
    ∃ w ∈ E, (∀ k ∈ F, w k = u k) ∧ ∀ k, |w k - z k| < δ

theorem dist_lt_of_forall {n : ℕ} {x y : Space n} {r : ℝ} (hr : 0 < r)
    (h : ∀ k, |x k - y k| < r) : dist x y < r := by
  rw [dist_pi_lt_iff hr]
  intro k
  rw [Real.dist_eq]
  exact h k

/-- The step over a base for a cell whose fibers are open and have two points. -/
theorem openProj_of_openFibers {n : ℕ} {B : Set (Space n)} (hB : OpenProj B (freeSet B))
    {P : Space n → ℝ → Prop}
    (hP : ∀ b ∈ B, ∀ t, P b t → ∃ γ : ℝ, 0 < γ ∧ ∃ η : ℝ, 0 < η ∧ ∀ b' ∈ B,
      (∀ k, |b' k - b k| < η) → ∀ t', |t' - t| < γ → P b' t')
    (hfib : ∀ b ∈ B, ∃ t t', t ≠ t' ∧ P b t ∧ P b t') :
    OpenProj {z : Space (n + 1) | Fin.init z ∈ B ∧ P (Fin.init z) (z (Fin.last n))}
      (freeSet {z : Space (n + 1) | Fin.init z ∈ B ∧ P (Fin.init z) (z (Fin.last n))}) := by
  set C := {z : Space (n + 1) | Fin.init z ∈ B ∧ P (Fin.init z) (z (Fin.last n))} with hCdef
  have hproj : (fun z : Space (n + 1) => (Fin.init z : Space n)) '' C = B := by
    ext b
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.1
    · intro hb
      obtain ⟨t, _, _, ht, _⟩ := hfib b hb
      refine ⟨Fin.snoc b t, ?_, Fin.init_snoc _ _⟩
      simp only [hCdef, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
      exact ⟨hb, ht⟩
  intro z hz δ hδ
  have hlast : Fin.last n ∈ freeSet C := by
    rw [last_mem_freeSet_iff]
    obtain ⟨t, t', hne, ht, ht'⟩ := hfib _ hz.1
    refine ⟨Fin.snoc (Fin.init z) t, ?_, Fin.snoc (Fin.init z) t', ?_,
      by simp only [Fin.init_snoc], ?_⟩
    · simp only [hCdef, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
      exact ⟨hz.1, ht⟩
    · simp only [hCdef, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
      exact ⟨hz.1, ht'⟩
    · simpa only [Fin.snoc_last] using hne
  obtain ⟨γ, hγ, η, hη, hPopen⟩ := hP _ hz.1 _ hz.2
  obtain ⟨ε', hε', hBε⟩ := hB _ hz.1 (min δ η) (lt_min hδ hη)
  refine ⟨min ε' (min γ δ), lt_min hε' (lt_min hγ hδ), ?_⟩
  intro u hu
  have hulast : |u (Fin.last n) - z (Fin.last n)| < min ε' (min γ δ) := hu _ hlast
  obtain ⟨w', hw', hagree, hclose⟩ := hBε (Fin.init u) (fun k hk => by
    have := hu (Fin.castSucc k) ((castSucc_mem_freeSet_iff hproj k).mpr hk)
    exact lt_of_lt_of_le this (min_le_left _ _))
  refine ⟨Fin.snoc w' (u (Fin.last n)), ?_, ?_, ?_⟩
  · simp only [hCdef, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    refine ⟨hw', hPopen w' hw' (fun k => lt_of_lt_of_le (hclose k) (min_le_right _ _)) _ ?_⟩
    exact lt_of_lt_of_le hulast (le_trans (min_le_right _ _) (min_le_left _ _))
  · intro k
    refine Fin.lastCases (fun _ => ?_) (fun j hj => ?_) k
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
      exact hagree j ((castSucc_mem_freeSet_iff hproj j).mp hj)
  · intro k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [Fin.snoc_last]
      exact lt_of_lt_of_le hulast (le_trans (min_le_right _ _) (min_le_right _ _))
    · simp only [Fin.snoc_castSucc]
      exact lt_of_lt_of_le (hclose j) (min_le_left _ _)

/-- The step over a base for a graph cell of a continuous function. -/
theorem openProj_graph {n : ℕ} {B : Set (Space n)} (hB : OpenProj B (freeSet B))
    {f : Space n → ℝ} (hf : ContinuousOn f B) :
    OpenProj {z : Space (n + 1) | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)}
      (freeSet {z : Space (n + 1) | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)}) := by
  set C := {z : Space (n + 1) | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)} with hCdef
  have hproj : (fun z : Space (n + 1) => (Fin.init z : Space n)) '' C = B := by
    ext b
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.1
    · intro hb
      refine ⟨Fin.snoc b (f b), ?_, Fin.init_snoc _ _⟩
      simp only [hCdef, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
      exact ⟨hb, by trivial⟩
  have hlast : Fin.last n ∉ freeSet C := by
    rw [last_mem_freeSet_iff]
    rintro ⟨z, hz, w, hw, hinit, hne⟩
    apply hne
    rw [hz.2, hw.2, hinit]
  intro z hz δ hδ
  obtain ⟨η, hη, hcont⟩ := Metric.continuousWithinAt_iff.mp (hf _ hz.1) δ hδ
  obtain ⟨ε, hε, hBε⟩ := hB _ hz.1 (min δ η) (lt_min hδ hη)
  refine ⟨ε, hε, fun u hu => ?_⟩
  obtain ⟨w', hw', hagree, hclose⟩ := hBε (Fin.init u) (fun k hk =>
    hu (Fin.castSucc k) ((castSucc_mem_freeSet_iff hproj k).mpr hk))
  refine ⟨Fin.snoc w' (f w'), ?_, ?_, ?_⟩
  · simp only [hCdef, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    exact ⟨hw', by trivial⟩
  · intro k
    refine Fin.lastCases (fun hk => absurd hk hlast) (fun j hj => ?_) k
    simp only [Fin.snoc_castSucc]
    exact hagree j ((castSucc_mem_freeSet_iff hproj j).mp hj)
  · intro k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [Fin.snoc_last]
      have hd : dist w' (Fin.init z) < η :=
        dist_lt_of_forall hη (fun k => lt_of_lt_of_le (hclose k) (min_le_right _ _))
      have := hcont hw' hd
      rw [Real.dist_eq, ← hz.2] at this
      exact this
    · simp only [Fin.snoc_castSucc]
      exact lt_of_lt_of_le (hclose j) (min_le_left _ _)

/-- Continuity within the base, in coordinatewise form. -/
theorem exists_coord_nhds_of_continuousOn {n : ℕ} {B : Set (Space n)} {f : Space n → ℝ}
    (hf : ContinuousOn f B) {b : Space n} (hb : b ∈ B) {γ : ℝ} (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∀ b' ∈ B, (∀ k, |b' k - b k| < η) → |f b' - f b| < γ := by
  obtain ⟨η, hη, hcont⟩ := Metric.continuousWithinAt_iff.mp (hf _ hb) γ hγ
  refine ⟨η, hη, fun b' hb' hclose => ?_⟩
  have := hcont hb' (dist_lt_of_forall hη hclose)
  rwa [Real.dist_eq] at this

/-- Every analytic cylindrical cell projects openly onto its free coordinates. -/
theorem IsAnalyticCell.openProj {N : ℕ} {C : Set (Space N)} (hC : IsAnalyticCell C) :
    OpenProj C (freeSet C) := by
  induction hC with
  | point =>
      intro z _ δ hδ
      exact ⟨1, one_pos, fun u _ => ⟨z, mem_univ _, fun k => k.elim0, fun k => k.elim0⟩⟩
  | graph hB f _ ha ih => exact openProj_graph ih ha.continuousOn
  | band hB f g _ _ haf hag hlt ih =>
      refine openProj_of_openFibers (P := fun b t => f b < t ∧ t < g b) ih ?_ ?_
      · rintro b hb t ⟨h1, h2⟩
        set γ := min (t - f b) (g b - t) / 2 with hγdef
        have hγ : 0 < γ := by
          have : 0 < min (t - f b) (g b - t) := lt_min (by linarith) (by linarith)
          rw [hγdef]
          linarith
        have hγ1 : 2 * γ ≤ t - f b := by
          rw [hγdef]
          linarith [min_le_left (t - f b) (g b - t)]
        have hγ2 : 2 * γ ≤ g b - t := by
          rw [hγdef]
          linarith [min_le_right (t - f b) (g b - t)]
        obtain ⟨η1, hη1, hf1⟩ := exists_coord_nhds_of_continuousOn haf.continuousOn hb hγ
        obtain ⟨η2, hη2, hg1⟩ := exists_coord_nhds_of_continuousOn hag.continuousOn hb hγ
        refine ⟨γ, hγ, min η1 η2, lt_min hη1 hη2, fun b' hb' hclose t' ht' => ?_⟩
        have hfb := abs_lt.mp (hf1 b' hb' (fun k => lt_of_lt_of_le (hclose k) (min_le_left _ _)))
        have hgb := abs_lt.mp (hg1 b' hb' (fun k => lt_of_lt_of_le (hclose k) (min_le_right _ _)))
        have htt := abs_lt.mp ht'
        constructor <;> linarith
      · intro b hb
        have h := hlt b hb
        refine ⟨(2 * f b + g b) / 3, (f b + 2 * g b) / 3, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · intro h'
          linarith
        all_goals linarith
  | upperRegion hB f _ ha ih =>
      refine openProj_of_openFibers (P := fun b t => f b < t) ih ?_ ?_
      · intro b hb t h1
        have hγ : 0 < (t - f b) / 2 := by linarith
        obtain ⟨η1, hη1, hf1⟩ := exists_coord_nhds_of_continuousOn ha.continuousOn hb hγ
        refine ⟨_, hγ, η1, hη1, fun b' hb' hclose t' ht' => ?_⟩
        have hfb := abs_lt.mp (hf1 b' hb' hclose)
        have htt := abs_lt.mp ht'
        linarith
      · intro b _
        refine ⟨f b + 1, f b + 2, ?_, ?_, ?_⟩
        · intro h'
          linarith
        all_goals linarith
  | lowerRegion hB f _ ha ih =>
      refine openProj_of_openFibers (P := fun b t => t < f b) ih ?_ ?_
      · intro b hb t h1
        have hγ : 0 < (f b - t) / 2 := by linarith
        obtain ⟨η1, hη1, hf1⟩ := exists_coord_nhds_of_continuousOn ha.continuousOn hb hγ
        refine ⟨_, hγ, η1, hη1, fun b' hb' hclose t' ht' => ?_⟩
        have hfb := abs_lt.mp (hf1 b' hb' hclose)
        have htt := abs_lt.mp ht'
        linarith
      · intro b _
        refine ⟨f b - 1, f b - 2, ?_, ?_, ?_⟩
        · intro h'
          linarith
        all_goals linarith
  | @cylinder n B hB ih =>
      have h := openProj_of_openFibers (P := fun _ _ => True) ih
        (fun _ _ _ _ => ⟨1, one_pos, 1, one_pos, fun _ _ _ _ _ => trivial⟩)
        (fun _ _ => ⟨0, 1, zero_ne_one, trivial, trivial⟩)
      have hset : {z : Space (n + 1) | Fin.init z ∈ B ∧ True} = {z : Space (n + 1) | Fin.init z ∈ B} := by
        ext z
        simp only [mem_ofPred_eq, and_true]
      rw [hset] at h
      exact h

/-- The coordinates in a finite set of indices, listed in increasing order. -/
def freeProj {N : ℕ} (F : Finset (Fin N)) (z : Space N) : Space F.card :=
  fun i => z (F.orderIsoOfFin rfl i)

/-- A set projecting openly onto the coordinates in `F` has open image. -/
theorem isOpen_image_freeProj {N : ℕ} {E : Set (Space N)} {F : Finset (Fin N)}
    (hE : OpenProj E ↑F) : IsOpen (freeProj F '' E) := by
  classical
  rw [Metric.isOpen_iff]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨ε, hε, hEε⟩ := hE z hz 1 one_pos
  refine ⟨ε, hε, fun u hu => ?_⟩
  have hu' : ∀ i, |u i - freeProj F z i| < ε := by
    intro i
    have := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hu) i
    rwa [Real.dist_eq] at this
  let x : Space N := fun k => if h : k ∈ F then u ((F.orderIsoOfFin rfl).symm ⟨k, h⟩) else z k
  have hxF (k : Fin N) (h : k ∈ F) : x k = u ((F.orderIsoOfFin rfl).symm ⟨k, h⟩) := by
    simp only [x, dite_eq_left_iff, h, not_true_eq_false, IsEmpty.forall_iff, dite_true]
  obtain ⟨w, hw, hagree, _⟩ := hEε x (fun k hk => by
    have hk' : k ∈ F := hk
    rw [hxF k hk']
    have := hu' ((F.orderIsoOfFin rfl).symm ⟨k, hk'⟩)
    simp only [freeProj, OrderIso.apply_symm_apply] at this
    exact this)
  refine ⟨w, hw, ?_⟩
  funext i
  have hmem : ((F.orderIsoOfFin rfl i : {x // x ∈ F}) : Fin N) ∈ F := (F.orderIsoOfFin rfl i).2
  simp only [freeProj]
  rw [hagree _ hmem, hxF _ hmem]
  simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]

/-- The free projection is injective on a set whose free coordinates it lists. -/
theorem freeProj_injOn {N : ℕ} {C : Set (Space N)} {F : Finset (Fin N)}
    (hF : (↑F : Set (Fin N)) = freeSet C) : InjOn (freeProj F) C := by
  intro z hz w hw hzw
  apply eq_of_forall_freeSet hz hw
  intro k hk
  rw [← hF] at hk
  have := congrFun hzw ((F.orderIsoOfFin rfl).symm ⟨k, hk⟩)
  simpa only [freeProj, OrderIso.apply_symm_apply] using this

/-- The free projection of a definable set is definable. -/
theorem globallySubanalytic_image_freeProj {N : ℕ} {E : Set (Space N)}
    (hE : GloballySubanalytic E) (F : Finset (Fin N)) :
    GloballySubanalytic (freeProj F '' E) := by
  have h : Def (fun u : Space F.card => ∃ z : Space N, z ∈ E ∧ ∀ i, z (F.orderIsoOfFin rfl i) = u i) := by
    refine Def.existsBlock ?_
    refine Def.and ?_ (Def.forall_fin (fun i => Def.eq (IsPoly.coord _) (IsPoly.coord _)))
    exact Def.mem hE (F := fun j v => Def.rightBlock v j) (fun j => IsPoly.coord _)
  refine Def.congr h ?_
  intro u
  constructor
  · rintro ⟨z, hz, hzu⟩
    exact ⟨z, hz, funext hzu⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, fun i => rfl⟩

end Hilbert16.SetCells.OMinimal
