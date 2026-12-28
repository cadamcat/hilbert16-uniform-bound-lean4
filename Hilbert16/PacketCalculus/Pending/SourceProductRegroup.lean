import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Regrouping complete finite product children before estimating norms -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {b : Space n}

private theorem reachableRawPrefix_snoc_iff_local
    (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (c : ℝ) (hd : j.val + 1 ≤ m) :
    reachableRawPrefix T sign hd (Fin.snoc α c) ↔
      reachableRawPrefix T sign (Nat.le_of_lt j.isLt) α ∧ c ∈ T.children sign j α := by
  constructor
  · intro h
    have hinit := reachableRawPrefix_init T sign h
    have hlast := reachableRawPrefix_last T sign h
    rw [Fin.init_snoc, Fin.snoc_last] at hlast
    rw [Fin.init_snoc] at hinit
    exact ⟨hinit, hlast⟩
  · rintro ⟨hα, hc⟩ i
    refine Fin.lastCases ?_ ?_ i
    · change (Fin.snoc α c : Space (j.val + 1)) (Fin.last j.val) ∈
        T.children sign j (Fin.init (Fin.snoc α c : Space (j.val + 1)))
      simpa only [Fin.snoc_last, Fin.init_snoc] using hc
    · intro i₀
      change (Fin.snoc α c : Space (j.val + 1)) i₀.castSucc ∈
        T.children sign ⟨i₀.val, lt_of_lt_of_le i₀.castSucc.isLt hd⟩
          (fun l : Fin i₀.val => Fin.init (Fin.snoc α c : Space (j.val + 1))
            ⟨l.val, lt_trans l.isLt i₀.isLt⟩)
      simpa only [Fin.snoc_castSucc, Fin.init_snoc] using hα i₀

private theorem rawPrefixProductFiber_snoc_iff_local
    (T U : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (c : ℝ) (hd : j.val + 1 ≤ m)
    (p_f p_g : Space j.val) (c_f c_g : ℝ) :
    (Fin.snoc p_f c_f, Fin.snoc p_g c_g) ∈
        rawPrefixProductFiber T U sign hd (Fin.snoc α c) ↔
      (p_f, p_g) ∈ rawPrefixProductFiber T U sign (Nat.le_of_lt j.isLt) α ∧
        c_f ∈ T.children sign j p_f ∧ c_g ∈ U.children sign j p_g ∧ c_f + c_g = c := by
  constructor
  · rintro ⟨hf, hg, hsum⟩
    obtain ⟨hf', hcf⟩ := (reachableRawPrefix_snoc_iff_local T sign j p_f c_f hd).mp hf
    obtain ⟨hg', hcg⟩ := (reachableRawPrefix_snoc_iff_local U sign j p_g c_g hd).mp hg
    have hsum_α : p_f + p_g = α := by
      funext i
      have hi := congrFun hsum i.castSucc
      simpa only [Pi.add_apply, Fin.snoc_castSucc] using hi
    have hsum_c : c_f + c_g = c := by
      have hl := congrFun hsum (Fin.last j.val)
      simpa only [Pi.add_apply, Fin.snoc_last] using hl
    exact ⟨⟨hf', hg', hsum_α⟩, hcf, hcg, hsum_c⟩
  · rintro ⟨⟨hf, hg, hsum_α⟩, hcf, hcg, hsum_c⟩
    refine ⟨(reachableRawPrefix_snoc_iff_local T sign j p_f c_f hd).mpr ⟨hf, hcf⟩,
      (reachableRawPrefix_snoc_iff_local U sign j p_g c_g hd).mpr ⟨hg, hcg⟩, ?_⟩
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Pi.add_apply, Fin.snoc_last, hsum_c]
    · intro i₀
      have hi := congrFun hsum_α i₀
      simpa only [Pi.add_apply, Fin.snoc_castSucc] using hi

private theorem rawProduct_source_children_coverage_local
    (A B : RawCoefficientFamily Tag m n k b) (sign : Bool)
    (j : Fin m) (α : Space j.val) (M c : ℝ)
    (hc : c ∈ (sourcePrefixTruncation (rawProductTree A.tree B.tree)
      sign j α M).terms)
    (u : RawProductIndex A B sign j.succ (Fin.snoc α c)) :
    (Fin.init u.val.1, Fin.init u.val.2) ∈ rawProductFiberFinset A B sign j.castSucc α ∧
      u.val.1 (Fin.last j.val) ∈
        (sourcePrefixTruncation A.tree sign j (Fin.init u.val.1)
          (max 0 M - min 0 (childLowerBound B.tree sign j (Fin.init u.val.2)) + 1)).terms ∧
      u.val.2 (Fin.last j.val) ∈
        (sourcePrefixTruncation B.tree sign j (Fin.init u.val.2)
          (max 0 M - min 0 (childLowerBound A.tree sign j (Fin.init u.val.1)) + 1)).terms ∧
      u.val.1 (Fin.last j.val) + u.val.2 (Fin.last j.val) = c := by
  classical
  let hd : j.val + 1 ≤ m := by omega
  have hu : u.val ∈ rawPrefixProductFiber A.tree B.tree sign hd (Fin.snoc α c) := by
    have huFin : u.val ∈
        (finite_rawPrefixProductFiber A.tree B.tree sign hd (Fin.snoc α c)).toFinset := by
      simpa [rawProductFiberFinset] using u.property
    exact (finite_rawPrefixProductFiber A.tree B.tree sign hd (Fin.snoc α c)).mem_toFinset.mp huFin
  have hrepr :
      (Fin.snoc (Fin.init u.val.1) (u.val.1 (Fin.last j.val)),
        Fin.snoc (Fin.init u.val.2) (u.val.2 (Fin.last j.val))) = u.val := by
    exact Prod.ext (Fin.snoc_init_self _) (Fin.snoc_init_self _)
  rw [← hrepr] at hu
  have hsplit := (rawPrefixProductFiber_snoc_iff_local A.tree B.tree sign j α c hd
    (Fin.init u.val.1) (Fin.init u.val.2)
    (u.val.1 (Fin.last j.val)) (u.val.2 (Fin.last j.val))).mp hu
  rcases hsplit with ⟨hparent, haChildren, hbChildren, hsum⟩
  have hparent' :
      (Fin.init u.val.1, Fin.init u.val.2) ∈ rawProductFiberFinset A B sign j.castSucc α := by
    simpa [rawProductFiberFinset] using
      (finite_rawPrefixProductFiber A.tree B.tree sign (Nat.le_of_lt j.isLt) α).mem_toFinset.mpr hparent
  have hc' := ((sourcePrefixTruncation (rawProductTree A.tree B.tree) sign j α M).exact_terms c).mp hc
  have hcout : c < max 0 M + 1 := by
    change c < (sourcePrefixTruncation (rawProductTree A.tree B.tree) sign j α M).cutoff
    simpa [sourcePrefixTruncation] using hc'.2
  have haLower :
      childLowerBound B.tree sign j (Fin.init u.val.2) ≤ u.val.2 (Fin.last j.val) :=
    childLowerBound_le B.tree sign j (Fin.init u.val.2) hbChildren
  have hbLower :
      childLowerBound A.tree sign j (Fin.init u.val.1) ≤ u.val.1 (Fin.last j.val) :=
    childLowerBound_le A.tree sign j (Fin.init u.val.1) haChildren
  have hmax : 0 ≤ max 0 M := le_max_left 0 M
  have haCut :
      u.val.1 (Fin.last j.val) <
        max 0 (max 0 M - min 0 (childLowerBound B.tree sign j (Fin.init u.val.2)) + 1) + 1 := by
    have hmin0 : min 0 (childLowerBound B.tree sign j (Fin.init u.val.2)) ≤ 0 := min_le_left _ _
    have hminB : min 0 (childLowerBound B.tree sign j (Fin.init u.val.2)) ≤
        childLowerBound B.tree sign j (Fin.init u.val.2) := min_le_right _ _
    have hpos : 0 < max 0 M - min 0 (childLowerBound B.tree sign j (Fin.init u.val.2)) + 1 := by
      linarith
    rw [max_eq_right (le_of_lt hpos)]
    linarith
  have hbCut :
      u.val.2 (Fin.last j.val) <
        max 0 (max 0 M - min 0 (childLowerBound A.tree sign j (Fin.init u.val.1)) + 1) + 1 := by
    have hmin0 : min 0 (childLowerBound A.tree sign j (Fin.init u.val.1)) ≤ 0 := min_le_left _ _
    have hminA : min 0 (childLowerBound A.tree sign j (Fin.init u.val.1)) ≤
        childLowerBound A.tree sign j (Fin.init u.val.1) := min_le_right _ _
    have hpos : 0 < max 0 M - min 0 (childLowerBound A.tree sign j (Fin.init u.val.1)) + 1 := by
      linarith
    rw [max_eq_right (le_of_lt hpos)]
    linarith
  refine ⟨hparent', ?_, ?_, hsum⟩
  · exact ((sourcePrefixTruncation A.tree sign j (Fin.init u.val.1)
      (max 0 M - min 0 (childLowerBound B.tree sign j (Fin.init u.val.2)) + 1)).exact_terms _).mpr
        ⟨haChildren, haCut⟩
  · exact ((sourcePrefixTruncation B.tree sign j (Fin.init u.val.2)
      (max 0 M - min 0 (childLowerBound A.tree sign j (Fin.init u.val.1)) + 1)).exact_terms _).mpr
        ⟨hbChildren, hbCut⟩

/- Source: 04-calculus.tex:245–268,280–313.
Reindex the finite child/extended-fiber sum by its initial factor-prefix
pair and last coordinates. rawProduct_source_factor_coverage gives the
actual two factor truncations. The inverse extends a reachable parent pair
by the selected original child coordinates; the filter keeps exactly the
output source terms. Fin.snoc_init_self supplies inverse identities.
Apply a finite sum reindexing to the arbitrary complex-valued summand, before
any triangle inequality. Keep complete reachable fibers even when their
total coefficient vanishes. This statement uses no geometric evaluation.
-/
/-- The retained product coefficient sum is exactly the filtered product of
the two finite factor truncations, retaining all fiber cancellations.
Source: 04-calculus.tex:245–268,280–313. -/
theorem rawProduct_source_children_regroup
    (A B : RawCoefficientFamily Tag m n k b) (sign : Bool)
    (j : Fin m) (α : Space j.val) (M : ℝ)
    (value : Space (j.val + 1) × Space (j.val + 1) → ℂ) :
    (∑ c ∈ (sourcePrefixTruncation (rawProductTree A.tree B.tree) sign j α M).terms,
      ∑ u : RawProductIndex A B sign j.succ (Fin.snoc α c),
        value u.val) =
      ∑ u : RawProductIndex A B sign j.castSucc α,
        ∑ a ∈ (sourcePrefixTruncation A.tree sign j u.val.1
            (max 0 M - min 0 (childLowerBound B.tree sign j u.val.2) + 1)).terms,
          ∑ c ∈ (sourcePrefixTruncation B.tree sign j u.val.2
              (max 0 M - min 0 (childLowerBound A.tree sign j u.val.1) + 1)).terms,
            if a + c ∈
                (sourcePrefixTruncation (rawProductTree A.tree B.tree) sign j α M).terms
            then value (Fin.snoc u.val.1 a, Fin.snoc u.val.2 c) else 0 := by
  classical
  let output := (sourcePrefixTruncation (rawProductTree A.tree B.tree) sign j α M).terms
  let Parent := RawProductIndex A B sign j.castSucc α
  let Achild : Parent → Type := fun p =>
    {a : ℝ // a ∈ (sourcePrefixTruncation A.tree sign j p.val.1
      (max 0 M - min 0 (childLowerBound B.tree sign j p.val.2) + 1)).terms}
  let Base : Type := Σ p : Parent, Achild p
  let Bchild : Base → Type := fun x =>
    {c : ℝ // c ∈ ((sourcePrefixTruncation B.tree sign j x.1.val.2
      (max 0 M - min 0 (childLowerBound A.tree sign j x.1.val.1) + 1)).terms).filter
        (fun c => x.2.val + c ∈ output)}
  let Left : Type := Σ c : {c : ℝ // c ∈ output},
    RawProductIndex A B sign j.succ (Fin.snoc α c.val)
  let Right : Type := Σ x : Base, Bchild x
  letI : Fintype Parent := inferInstance
  letI : ∀ p : Parent, Fintype (Achild p) := fun p =>
    Finset.fintypeCoeSort (sourcePrefixTruncation A.tree sign j p.val.1
      (max 0 M - min 0 (childLowerBound B.tree sign j p.val.2) + 1)).terms
  letI : Fintype Base := inferInstance
  letI : ∀ x : Base, Fintype (Bchild x) := fun x =>
    Finset.fintypeCoeSort (((sourcePrefixTruncation B.tree sign j x.1.val.2
      (max 0 M - min 0 (childLowerBound A.tree sign j x.1.val.1) + 1)).terms).filter
        (fun c => x.2.val + c ∈ output))
  letI : Fintype Left := inferInstance
  letI : Fintype Right := inferInstance
  let leftWeight : Left → ℂ := fun x => value x.2.val
  let rightWeight : Right → ℂ := fun y =>
    value (Fin.snoc y.1.1.val.1 y.1.2.val, Fin.snoc y.1.1.val.2 y.2.val)
  let forward (x : Left) : Right := by
    let c := x.1.val
    let u := x.2
    let hc := rawProduct_source_children_coverage_local A B sign j α M c x.1.property u
    let p : Parent := ⟨(Fin.init u.val.1, Fin.init u.val.2), hc.1⟩
    let a : Achild p := ⟨u.val.1 (Fin.last j.val), hc.2.1⟩
    let base : Base := ⟨p, a⟩
    let d : Bchild base := ⟨u.val.2 (Fin.last j.val), by
      apply Finset.mem_filter.mpr
      refine ⟨hc.2.2.1, ?_⟩
      change u.val.1 (Fin.last j.val) + u.val.2 (Fin.last j.val) ∈ output
      rw [hc.2.2.2]
      exact x.1.property⟩
    exact ⟨base, d⟩
  let backward (y : Right) : Left := by
    let p := y.1.1
    let a := y.1.2
    let d := y.2
    have hd := Finset.mem_filter.mp d.property
    let c := a.val + d.val
    have hp : p.val ∈ rawPrefixProductFiber A.tree B.tree sign
        (Nat.le_of_lt j.isLt) α := by
      simpa [rawProductFiberFinset] using p.property
    have haChildren := ((sourcePrefixTruncation A.tree sign j p.val.1
      (max 0 M - min 0 (childLowerBound B.tree sign j p.val.2) + 1)).exact_terms a.val).mp a.property
    have hbChildren := ((sourcePrefixTruncation B.tree sign j p.val.2
      (max 0 M - min 0 (childLowerBound A.tree sign j p.val.1) + 1)).exact_terms d.val).mp hd.1
    have hu : (Fin.snoc p.val.1 a.val, Fin.snoc p.val.2 d.val) ∈
        rawPrefixProductFiber A.tree B.tree sign (by omega : j.val + 1 ≤ m)
          (Fin.snoc α c) := by
      apply (rawPrefixProductFiber_snoc_iff_local A.tree B.tree sign j α c
        (by omega : j.val + 1 ≤ m) p.val.1 p.val.2 a.val d.val).mpr
      exact ⟨hp, haChildren.1, hbChildren.1, rfl⟩
    have hufin : (Fin.snoc p.val.1 a.val, Fin.snoc p.val.2 d.val) ∈
        rawProductFiberFinset A B sign j.succ (Fin.snoc α c) := by
      simpa [rawProductFiberFinset] using
        (finite_rawPrefixProductFiber A.tree B.tree sign
          (by omega : j.val + 1 ≤ m) (Fin.snoc α c)).mem_toFinset.mpr hu
    let u : RawProductIndex A B sign j.succ (Fin.snoc α c) :=
      ⟨(Fin.snoc p.val.1 a.val, Fin.snoc p.val.2 d.val), hufin⟩
    let c' : {c : ℝ // c ∈ output} := ⟨c, hd.2⟩
    exact ⟨c', u⟩
  have hleft : ∀ x : Left, backward (forward x) = x := by
    intro x
    rcases x with ⟨c, u⟩
    have hcov := rawProduct_source_children_coverage_local A B sign j α M c.val c.property u
    ext <;> simp [forward, backward, Left, Right, Base, Parent, Achild, Bchild,
      hcov.2.2.2, Fin.snoc_init_self]
  have hright : ∀ y : Right, forward (backward y) = y := by
    intro y
    rcases y with ⟨x, d⟩
    rcases x with ⟨p, a⟩
    ext <;> simp [forward, backward, Left, Right, Base, Parent, Achild, Bchild,
      Fin.snoc_init_self, Fin.init_snoc]
  have hbij : Function.Bijective forward := by
    constructor
    · intro x₁ x₂ heq
      calc
        x₁ = backward (forward x₁) := (hleft x₁).symm
        _ = backward (forward x₂) := congrArg backward heq
        _ = x₂ := hleft x₂
    · intro y
      exact ⟨backward y, hright y⟩
  have hweights : ∀ x : Left, leftWeight x = rightWeight (forward x) := by
    intro x
    rcases x with ⟨c, u⟩
    simp [forward, leftWeight, rightWeight, Left, Right, Base, Parent, Achild, Bchild,
      Fin.snoc_init_self]
  have hleftSum :
      (∑ c ∈ (sourcePrefixTruncation (rawProductTree A.tree B.tree) sign j α M).terms,
        ∑ u : RawProductIndex A B sign j.succ (Fin.snoc α c), value u.val) =
        ∑ x : Left, leftWeight x := by
    rw [← Finset.sum_attach output]
    rw [Finset.sum_sigma']
    simp [Left, output, leftWeight, ← Finset.univ_eq_attach]
  have hrightSum :
      (∑ u : RawProductIndex A B sign j.castSucc α,
        ∑ a ∈ (sourcePrefixTruncation A.tree sign j u.val.1
            (max 0 M - min 0 (childLowerBound B.tree sign j u.val.2) + 1)).terms,
          ∑ c ∈ (sourcePrefixTruncation B.tree sign j u.val.2
              (max 0 M - min 0 (childLowerBound A.tree sign j u.val.1) + 1)).terms,
            if a + c ∈
                (sourcePrefixTruncation (rawProductTree A.tree B.tree) sign j α M).terms
            then value (Fin.snoc u.val.1 a, Fin.snoc u.val.2 c) else 0) =
        ∑ y : Right, rightWeight y := by
    simp_rw [← Finset.sum_filter]
    calc
      _ = ∑ u : Parent,
          ∑ a : Achild u,
            ∑ c : Bchild ⟨u, a⟩,
              value (Fin.snoc u.val.1 a.val, Fin.snoc u.val.2 c.val) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [← Finset.sum_attach]
        simp only [Achild, Finset.attach_eq_univ]
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_attach]
        rfl
      _ = ∑ y : Right, rightWeight y := by
        rw [Finset.sum_sigma']
        rw [Finset.sum_sigma']
        simp [Right, Base, rightWeight, Finset.univ_sigma_univ]
  calc
    (∑ c ∈ (sourcePrefixTruncation (rawProductTree A.tree B.tree) sign j α M).terms,
        ∑ u : RawProductIndex A B sign j.succ (Fin.snoc α c), value u.val) =
        ∑ x : Left, leftWeight x := hleftSum
    _ = ∑ y : Right, rightWeight y := Fintype.sum_bijective forward hbij leftWeight rightWeight hweights
    _ = (∑ u : RawProductIndex A B sign j.castSucc α,
        ∑ a ∈ (sourcePrefixTruncation A.tree sign j u.val.1
            (max 0 M - min 0 (childLowerBound B.tree sign j u.val.2) + 1)).terms,
          ∑ c ∈ (sourcePrefixTruncation B.tree sign j u.val.2
              (max 0 M - min 0 (childLowerBound A.tree sign j u.val.1) + 1)).terms,
            if a + c ∈
                (sourcePrefixTruncation (rawProductTree A.tree B.tree) sign j α M).terms
            then value (Fin.snoc u.val.1 a, Fin.snoc u.val.2 c) else 0) := hrightSum.symm

end Hilbert16.PacketCalculus.SourceAlgebra
