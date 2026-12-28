import Mathlib.MeasureTheory.Function.Jacobian
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Preparation.CubeReducedWritings
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.DefinableReducedWritings
import Hilbert16.Preparation.DistinctCenterRecenterCovers
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.PreparedCellPartitions
import Hilbert16.Preparation.PreparedFamilyAppend
import Hilbert16.Preparation.PreparedFamilyRestriction
import Hilbert16.Preparation.SetCellRefinement
import Hilbert16.Preparation.SignSplitRecenterCovers
import Hilbert16.Preparation.Statements
import Hilbert16.Preparation.VanishingFamilyCovers
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
import Hilbert16.SetCells.OMinimal.Decomposition
import Hilbert16.SetCells.Reduced.Claims
import Hilbert16.SetCells.Reduced.Corollaries
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Generic
import Hilbert16.SetCells.Reduced.Level
import Hilbert16.SetCells.Reduced.Main
import Hilbert16.SetCells.Reduced.Writing
/-!
# Simultaneous globally subanalytic preparation package

Simultaneous preparation of a finite globally subanalytic family on the
punctured scalar domain reduces to the two external `SetCells` inputs from
Lion–Rolin Chapter I (`Hilbert16/SetCells/`):
1. Compatible analytic cylindrical cell decomposition (`CompatibleAnalyticCellDecomposition`).
2. Reduced writing cover for a single globally subanalytic function
   (`exists_definable_reduced_writing_cover_of_setcells`, Lion–Rolin Chap. I, Théorème 1).

From these two inputs:
- `DefinableReducedWriting.exists_prepared_cover` (`CubeReducedWritings.lean`) upgrades
  every `DefinableReducedWriting` on `C` to a finite globally subanalytic cover of
  `{z ∈ C | z (Fin.last n) ≠ 0}` by `PreparedFamily`s (via `exists_close_cover`,
  `exists_cube_cover`, and `CubeReducedWriting.exists_prepared_cover`), proving
  `exists_single_definable_prepared_cover`.
- Induction on the family size `N` uses `exists_vanishing_family_cylinder_prepared_cover`
  at `N = 0`, and at `N + 1` combines the induction hypothesis with single-function
  preparation via `exists_sign_split_recenter_cover`, `PreparedFamily.append` on the
  three structural pieces, and `exists_distinct_center_recenter_prepared_cover` on the
  distinct-center remainder.
- Finally `exists_prepared_cell_partition_of_cover` refines the finite prepared cover
  into a compatible analytic cell partition.
-/

noncomputable section

namespace Hilbert16.Preparation

open Set

/-- Compatible analytic cylindrical decomposition for finite definable set families,
deduced from `Hilbert16.SetCells.OMinimal.compatibleAnalyticCellDecomposition_of_oMinimal`
(`Hilbert16/SetCells/OMinimal/Decomposition.lean:20`).
Source: 09-subdivision.tex:50–57; refs/lion-rolin-1997-aif-1583.txt:370–373, 431–435 (§1.1(1),(6)). -/
theorem compatible_analytic_cell_decomposition_of_setcells :
    CompatibleAnalyticCellDecomposition :=
  Hilbert16.SetCells.OMinimal.compatibleAnalyticCellDecomposition_of_oMinimal
    Hilbert16.SetCells.Reduced.oMinimalLine_of_reduced
    Hilbert16.SetCells.Reduced.genericAnalyticity_of_reduced

/-- Transfer a `DefinableReducedWriting` across pointwise equality on the domain. -/
def DefinableReducedWriting.congr {n : ℕ} {C : Set (Space (n + 1))}
    {f g : Space (n + 1) → ℝ} (W : DefinableReducedWriting C f)
    (h : ∀ z ∈ C, f z = g z) : DefinableReducedWriting C g :=
  { W with heq := fun z hz => (h z hz).symm.trans (W.heq z hz) }

/-- Reduced functions are definable: by induction on the dimension, using
`DefinableReducedWriting.globallySubanalyticOn` (`DefinableReducedWritings.lean:304`).
Matches `Hilbert16.SetCells.Reduced.R_definable` (`SetCells/Reduced/Generic.lean:152`).
Source: refs/lion-rolin-1997-aif-1583.txt:178–200. -/
theorem R_definable_from_preparation :
    ∀ (n : ℕ) {f : Space n → ℝ},
      Hilbert16.SetCells.Reduced.R n f → GloballySubanalyticOn univ f :=
  Hilbert16.SetCells.Reduced.R_definable

/-- Sets defined by signs of reduced functions are definable.
Matches `Hilbert16.SetCells.Reduced.rset_globallySubanalytic` (`SetCells/Reduced/Generic.lean:162`).
Source: refs/lion-rolin-1997-aif-1583.txt:178–200. -/
theorem rset_globallySubanalytic_from_preparation {n : ℕ} {S : Set (Space n)}
    (hS : Hilbert16.SetCells.Reduced.RSet (Hilbert16.SetCells.Reduced.R n) S) :
    GloballySubanalytic S :=
  Hilbert16.SetCells.Reduced.rset_globallySubanalytic hS

/-- Proposition that every globally subanalytic function on a globally subanalytic set
admits a finite globally subanalytic cover by `DefinableReducedWriting`s
(Lion–Rolin Chap. I, Théorème 1, supplied by `Hilbert16/SetCells/Reduced/`). -/
def DefinableReducedWritingCover : Prop :=
  ∀ {n : ℕ} (X : Set (Space (n + 1))) (g : Space (n + 1) → ℝ),
    GloballySubanalytic X → GloballySubanalyticOn X g →
    ∃ (I : ℕ) (C : Fin I → Set (Space (n + 1))),
      (∀ i, GloballySubanalytic (C i)) ∧
      (∀ z ∈ X, ∃ i, z ∈ C i) ∧
      ∀ i, Nonempty (DefinableReducedWriting (C i) g)

/-- Reduced writing cover for a single globally subanalytic function on a
globally subanalytic set, deduced from `Hilbert16.SetCells.Reduced.rset_of_globallySubanalytic`
(`SetCells/Reduced/Corollaries.lean:143`) and `exists_rcyl_union` (`SetCells/Reduced/Level.lean:165`).
Source: refs/lion-rolin-1997-aif-1583.txt:187–202 (Chap. I, Théorème 1). -/
theorem exists_definable_reduced_writing_cover_of_setcells :
    DefinableReducedWritingCover := by
  intro n X g _hX hg
  classical
  have hΓ : Hilbert16.SetCells.Reduced.RSet (Hilbert16.SetCells.Reduced.R (n + 2))
      {w : Space (n + 2) | Fin.init w ∈ X ∧ w (Fin.last (n + 1)) = g (Fin.init w)} :=
    Hilbert16.SetCells.Reduced.rset_of_globallySubanalytic hg
  obtain ⟨m, D, hD, hΓeq⟩ :=
    Hilbert16.SetCells.Reduced.exists_rcyl_union
      (Hilbert16.SetCells.Reduced.reduced_all (n + 1)).2 hΓ
  have hDsub (j : Fin m) :
      D j ⊆ {w : Space (n + 2) | Fin.init w ∈ X ∧ w (Fin.last (n + 1)) = g (Fin.init w)} := by
    rw [hΓeq]
    exact subset_iUnion D j
  choose B φ hB hφ hBcov hφeq using fun j =>
    Hilbert16.SetCells.Reduced.rcyl_sub_graph_extract (hD j) (hDsub j)
  choose k C hC hCcov hW using fun j => hφ j
  let I := Σ j : Fin m, Fin (k j)
  let pieceI : I → Set (Space (n + 1)) := fun p => B p.1 ∩ C p.1 p.2
  have hpieceI_def (p : I) : GloballySubanalytic (pieceI p) := by
    have hB_def : GloballySubanalytic (B p.1) :=
      rset_globallySubanalytic_from_preparation (hB p.1)
    have hC_def : GloballySubanalytic (C p.1 p.2) :=
      Hilbert16.SetCells.Reduced.rcyl_globallySubanalytic_of
        (fun h => R_definable_from_preparation n h) (hC p.1 p.2)
    exact hB_def.inter hC_def
  have hpieceI_red (p : I) : Nonempty (DefinableReducedWriting (pieceI p) g) := by
    have W₀ : DefinableReducedWriting (C p.1 p.2) (φ p.1) :=
      Hilbert16.SetCells.Reduced.definableReducedWriting_of_writing
        (fun h => R_definable_from_preparation n h) (hW p.1 p.2).some
    exact ⟨(W₀.restrict inter_subset_right).congr (fun z hz => (hφeq p.1 z hz.1).symm)⟩
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fintype.card I, fun l => pieceI (e.symm l),
    fun l => hpieceI_def (e.symm l), ?_, fun l => hpieceI_red (e.symm l)⟩
  intro z hzX
  have hmem : Fin.snoc z (g z) ∈ ⋃ j, D j := by
    rw [← hΓeq]
    simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    exact ⟨hzX, trivial⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
  have hzB : z ∈ B j := hBcov j z hj
  obtain ⟨i, hzi⟩ := hCcov j z
  refine ⟨e ⟨j, i⟩, ?_⟩
  change z ∈ pieceI (e.symm (e ⟨j, i⟩))
  rw [Equiv.symm_apply_apply]
  exact ⟨hzB, hzi⟩

/-- Single-function globally subanalytic preparation on a finite definable cover
of the punctured scalar domain, parameterized by `CompatibleAnalyticCellDecomposition`
and `DefinableReducedWritingCover`. -/
theorem exists_single_definable_prepared_cover_of_setcells
    (hsets : CompatibleAnalyticCellDecomposition)
    (hred : DefinableReducedWritingCover)
    {n : ℕ} (X : Set (Space (n + 1))) (g : Space (n + 1) → ℝ)
    (hX : GloballySubanalytic X) (hg : GloballySubanalyticOn X g) :
    ∃ (J : ℕ) (A : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (A k)) ∧
      (∀ z ∈ {z ∈ X | z (Fin.last n) ≠ 0}, ∃ k, z ∈ A k) ∧
      ∀ k, Nonempty (PreparedFamily (A k) (fun (_ : Fin 1) => g)) := by
  classical
  obtain ⟨N₁, C₁, hC₁_def, hC₁_cov, hC₁_red⟩ := hred X g hX hg
  have hC₁_prep : ∀ i : Fin N₁,
      ∃ (N₂ : ℕ) (A : Fin N₂ → Set (Space (n + 1))),
        (∀ k, GloballySubanalytic (A k)) ∧
        (∀ z ∈ {z ∈ C₁ i | z (Fin.last n) ≠ 0}, ∃ k, z ∈ A k) ∧
        ∀ k, Nonempty (PreparedFamily (A k) (fun (_ : Fin 1) => g)) := by
    intro i
    obtain ⟨W⟩ := hC₁_red i
    exact W.exists_prepared_cover (hC₁_def i) hsets
  choose N₂ A₂ hA₂_def hA₂_cov hA₂_prep using hC₁_prep
  let I := Σ i : Fin N₁, Fin (N₂ i)
  let pieceI : I → Set (Space (n + 1)) := fun s => A₂ s.1 s.2
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fintype.card I, fun l => pieceI (e.symm l),
    fun l => hA₂_def (e.symm l).1 (e.symm l).2, ?_,
    fun l => hA₂_prep (e.symm l).1 (e.symm l).2⟩
  intro z ⟨hzX, hzne⟩
  obtain ⟨i, hzi⟩ := hC₁_cov z hzX
  obtain ⟨k, hzk⟩ := hA₂_cov i z ⟨hzi, hzne⟩
  refine ⟨e ⟨i, k⟩, ?_⟩
  simpa only [pieceI, Equiv.symm_apply_apply] using hzk

/-- Single-function globally subanalytic preparation on a finite definable cover
of the punctured scalar domain.
Source: 09-subdivision.tex:23–47; refs/lion-rolin-1997-aif-1583.txt:187–202 (Théorème 1);
refs/opris-2023-jla-450.txt:714–726 (Definition 2.14). -/
theorem exists_single_definable_prepared_cover
    {n : ℕ} (X : Set (Space (n + 1))) (g : Space (n + 1) → ℝ)
    (hX : GloballySubanalytic X) (hg : GloballySubanalyticOn X g) :
    ∃ (J : ℕ) (A : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (A k)) ∧
      (∀ z ∈ {z ∈ X | z (Fin.last n) ≠ 0}, ∃ k, z ∈ A k) ∧
      ∀ k, Nonempty (PreparedFamily (A k) (fun (_ : Fin 1) => g)) :=
  exists_single_definable_prepared_cover_of_setcells
    compatible_analytic_cell_decomposition_of_setcells
    exists_definable_reduced_writing_cover_of_setcells X g hX hg

/-- Merging two prepared families on a common globally subanalytic domain by
combining `exists_sign_split_recenter_cover` and `PreparedFamily.append` on the
three structural pieces with `exists_distinct_center_recenter_prepared_cover` on
the distinct-center remainder.
Source: refs/lion-rolin-1997-aif-1583.txt:375–389, 425–430 (§1.1(2),(5)). -/
theorem exists_append_prepared_cover
    {n N M : ℕ} {C : Set (Space (n + 1))}
    {f : Fin N → Space (n + 1) → ℝ}
    {g : Fin M → Space (n + 1) → ℝ}
    (P : PreparedFamily C f) (Q : PreparedFamily C g)
    (hC : GloballySubanalytic C) :
    ∃ (J : ℕ) (A : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (A k)) ∧
      (∀ z ∈ C, ∃ k, z ∈ A k) ∧
      ∀ k, Nonempty (PreparedFamily (A k) (Fin.append f g)) := by
  classical
  obtain ⟨E, hEdef, hEsub, _hEdisj, hEcov, ⟨R0, hR0⟩, ⟨R1, hR1, _⟩, ⟨R2, hR2, _⟩, hd1, hdelta⟩ :=
    exists_sign_split_recenter_cover P Q hC
  have hP0 : Nonempty (PreparedFamily (E 0) (Fin.append f g)) :=
    ⟨(P.restrict (hEdef 0) (hEsub 0)).append R0 (fun x _ => congrFun hR0.symm x)⟩
  have hP1 : Nonempty (PreparedFamily (E 1) (Fin.append f g)) :=
    ⟨(P.restrict (hEdef 1) (hEsub 1)).append R1 (fun x _ => congrFun hR1.symm x)⟩
  have hP2 : Nonempty (PreparedFamily (E 2) (Fin.append f g)) :=
    ⟨(P.restrict (hEdef 2) (hEsub 2)).append R2 (fun x _ => congrFun hR2.symm x)⟩
  obtain ⟨J₃, B, hBdef, hBcov, hBprep⟩ :=
    exists_distinct_center_recenter_prepared_cover
      (P.restrict (hEdef 3) (hEsub 3)) (Q.restrict (hEdef 3) (hEsub 3))
      (hEdef 3) hd1 hdelta
  let I := Fin 3 ⊕ Fin J₃
  let pieceI : I → Set (Space (n + 1)) :=
    Sum.elim (fun j : Fin 3 => E j.castSucc) B
  have hpieceI_def : ∀ s : I, GloballySubanalytic (pieceI s) := by
    rintro (j | k)
    · exact hEdef j.castSucc
    · exact hBdef k
  have hpieceI_prep : ∀ s : I, Nonempty (PreparedFamily (pieceI s) (Fin.append f g)) := by
    rintro (j | k)
    · fin_cases j
      · exact hP0
      · exact hP1
      · exact hP2
    · exact hBprep k
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fintype.card I, fun k => pieceI (e.symm k),
    fun k => hpieceI_def (e.symm k), ?_, fun k => hpieceI_prep (e.symm k)⟩
  intro z hz
  obtain ⟨i, hzi⟩ := hEcov z hz
  fin_cases i
  · refine ⟨e (Sum.inl 0), ?_⟩
    change z ∈ pieceI (e.symm (e (Sum.inl 0)))
    rw [Equiv.symm_apply_apply]
    exact hzi
  · refine ⟨e (Sum.inl 1), ?_⟩
    change z ∈ pieceI (e.symm (e (Sum.inl 1)))
    rw [Equiv.symm_apply_apply]
    exact hzi
  · refine ⟨e (Sum.inl 2), ?_⟩
    change z ∈ pieceI (e.symm (e (Sum.inl 2)))
    rw [Equiv.symm_apply_apply]
    exact hzi
  · obtain ⟨k, hzk⟩ := hBcov z hzi
    refine ⟨e (Sum.inr k), ?_⟩
    change z ∈ pieceI (e.symm (e (Sum.inr k)))
    rw [Equiv.symm_apply_apply]
    exact hzk

/-- Finite simultaneous definable prepared cover of the punctured domain for any
finite globally subanalytic family, parameterized by `CompatibleAnalyticCellDecomposition`
and `DefinableReducedWritingCover`. -/
theorem exists_simultaneous_prepared_cover_of_setcells
    (hsets : CompatibleAnalyticCellDecomposition)
    (hred : DefinableReducedWritingCover)
    {n N : ℕ} (X : Set (Space (n + 1))) (f : Fin N → Space (n + 1) → ℝ)
    (hX : GloballySubanalytic X) (hf : ∀ i, GloballySubanalyticOn X (f i)) :
    ∃ (J : ℕ) (A : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (A k)) ∧
      (∀ z ∈ {z ∈ X | z (Fin.last n) ≠ 0}, ∃ k, z ∈ A k) ∧
      ∀ k, Nonempty (PreparedFamily (A k) f) := by
  classical
  induction N with
  | zero =>
      have hKdef : GloballySubanalytic {z : Space 1 | z 0 ∈ {t : ℝ | t ≠ 0}} := by
        have hZ := GloballySubanalytic.polynomial_eq
          (MvPolynomial.X (0 : Fin 1)) (MvPolynomial.C (0 : ℝ))
        convert hZ.compl using 1
        ext z
        simp only [mem_ofPred_eq, mem_compl_iff, MvPolynomial.eval_X, MvPolynomial.eval_C]
      obtain ⟨J, piece, hpieceDef, _hpieceSub, _hpieceDisj, hpieceCov, hpiecePrep⟩ :=
        exists_vanishing_family_cylinder_prepared_cover
          (fun (i : Fin 0) (_ : Space n × ℝ) => (0 : ℝ))
          univ {t : ℝ | t ≠ 0} GloballySubanalytic.univ hKdef
          (fun _ ht => ht) (fun i => Fin.elim0 i)
      have hf_eq : (fun (i : Fin 0) (z : Space (n + 1)) => (0 : ℝ)) = f := by
        funext i
        exact Fin.elim0 i
      refine ⟨J, piece, hpieceDef, ?_, ?_⟩
      · intro z hz
        exact (hpieceCov z).mp ⟨mem_univ _, hz.2⟩
      · intro k
        rw [← hf_eq]
        exact hpiecePrep k
  | succ N ih =>
      let f_init : Fin N → Space (n + 1) → ℝ := fun i => f (Fin.castAdd 1 i)
      let f_last : Space (n + 1) → ℝ := f (Fin.natAdd N (0 : Fin 1))
      obtain ⟨J₁, A₁, hA₁def, hA₁cov, hA₁prep⟩ :=
        ih f_init (fun i => hf (Fin.castAdd 1 i))
      obtain ⟨J₂, A₂, hA₂def, hA₂cov, hA₂prep⟩ :=
        exists_single_definable_prepared_cover_of_setcells hsets hred X f_last hX
          (hf (Fin.natAdd N (0 : Fin 1)))
      have hpair : ∀ (p : Fin J₁ × Fin J₂),
          ∃ (K : ℕ) (B : Fin K → Set (Space (n + 1))),
            (∀ l, GloballySubanalytic (B l)) ∧
            (∀ z ∈ A₁ p.1 ∩ A₂ p.2, ∃ l, z ∈ B l) ∧
            ∀ l, Nonempty (PreparedFamily (B l) f) := by
        intro p
        have hC : GloballySubanalytic (A₁ p.1 ∩ A₂ p.2) :=
          (hA₁def p.1).inter (hA₂def p.2)
        let P := (hA₁prep p.1).some.restrict hC inter_subset_left
        let Q := (hA₂prep p.2).some.restrict hC inter_subset_right
        obtain ⟨K, B, hBdef, hBcov, hBprep⟩ := exists_append_prepared_cover P Q hC
        have hG : Fin.append f_init (fun (_ : Fin 1) => f_last) = f := by
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp only [Fin.append_left, f_init]
          · simp only [Fin.append_right]
            have hj : j = 0 := Subsingleton.elim _ _
            subst hj
            rfl
        refine ⟨K, B, hBdef, hBcov, fun l => ?_⟩
        rw [← hG]
        exact hBprep l
      choose K B hBdef hBcov hBprep using hpair
      let I := Σ p : Fin J₁ × Fin J₂, Fin (K p)
      let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
      refine ⟨Fintype.card I, fun q => B (e.symm q).1 (e.symm q).2,
        fun q => hBdef (e.symm q).1 (e.symm q).2, ?_,
        fun q => hBprep (e.symm q).1 (e.symm q).2⟩
      intro z hz
      obtain ⟨k₁, hzk₁⟩ := hA₁cov z hz
      obtain ⟨k₂, hzk₂⟩ := hA₂cov z hz
      obtain ⟨l, hzl⟩ := hBcov (k₁, k₂) z ⟨hzk₁, hzk₂⟩
      refine ⟨e ⟨(k₁, k₂), l⟩, ?_⟩
      change z ∈ B (e.symm (e ⟨(k₁, k₂), l⟩)).1 (e.symm (e ⟨(k₁, k₂), l⟩)).2
      rw [Equiv.symm_apply_apply]
      exact hzl

/-- Finite simultaneous definable prepared cover of the punctured domain for any
finite globally subanalytic family, by induction on the family size `N`.
Source: 09-subdivision.tex:23–47; refs/opris-2023-jla-450.txt:730–733 (Fact 2.15). -/
theorem exists_simultaneous_prepared_cover
    {n N : ℕ} (X : Set (Space (n + 1))) (f : Fin N → Space (n + 1) → ℝ)
    (hX : GloballySubanalytic X) (hf : ∀ i, GloballySubanalyticOn X (f i)) :
    ∃ (J : ℕ) (A : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (A k)) ∧
      (∀ z ∈ {z ∈ X | z (Fin.last n) ≠ 0}, ∃ k, z ∈ A k) ∧
      ∀ k, Nonempty (PreparedFamily (A k) f) :=
  exists_simultaneous_prepared_cover_of_setcells
    compatible_analytic_cell_decomposition_of_setcells
    exists_definable_reduced_writing_cover_of_setcells X f hX hf

/-- Simultaneous preparation deduced unconditionally from
`CompatibleAnalyticCellDecomposition` and `DefinableReducedWritingCover`. -/
theorem simultaneous_preparation_of_setcells
    (hsets : CompatibleAnalyticCellDecomposition)
    (hred : DefinableReducedWritingCover) :
    SimultaneousPreparation := by
  intro n N X f hX hf
  let S : Set (Space (n + 1)) := {z ∈ X | z (Fin.last n) ≠ 0}
  have hH : GloballySubanalytic {z : Space (n + 1) | z (Fin.last n) ≠ 0} := by
    have hZ := GloballySubanalytic.polynomial_eq
      (MvPolynomial.X (Fin.last n)) (MvPolynomial.C (0 : ℝ))
    convert hZ.compl using 1
    ext z
    simp only [mem_ofPred_eq, mem_compl_iff, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hS : GloballySubanalytic S := hX.inter hH
  obtain ⟨J, A, hAdef, hAcov, hAprep⟩ :=
    exists_simultaneous_prepared_cover_of_setcells hsets hred X f hX hf
  have h := exists_prepared_cell_partition_of_cover S f A hS hAdef hAcov hAprep hsets
  have hS_idem : {z ∈ S | z (Fin.last n) ≠ 0} = S := by
    ext z
    exact ⟨fun hz => hz.1, fun hz => ⟨hz, hz.2⟩⟩
  rw [hS_idem] at h
  exact h

end Hilbert16.Preparation

namespace Hilbert16.Blueprint.Packages

open Hilbert16.Preparation Set

/-- Simultaneous preparation with common centers, rational powers, bounded
monomial arguments and positive analytic units on larger neighborhoods.
Source: 09-subdivision.tex:23–67. -/
theorem simultaneous_preparation_proof : Preparation.SimultaneousPreparation :=
  simultaneous_preparation_of_setcells
    compatible_analytic_cell_decomposition_of_setcells
    exists_definable_reduced_writing_cover_of_setcells

#print axioms Hilbert16.SetCells.Reduced.R_definable
#print axioms Hilbert16.SetCells.Reduced.rset_globallySubanalytic
#print axioms Hilbert16.SetCells.Reduced.R_analytic_off
#print axioms Hilbert16.SetCells.Reduced.rset_boundary_small
#print axioms Hilbert16.SetCells.Reduced.genericAnalyticity_of_reduced
#print axioms Hilbert16.Preparation.R_definable_from_preparation
#print axioms Hilbert16.Preparation.rset_globallySubanalytic_from_preparation
#print axioms Hilbert16.Preparation.simultaneous_preparation_of_setcells
#print axioms Hilbert16.Blueprint.Packages.simultaneous_preparation_proof
#print axioms Hilbert16.Preparation.compatible_analytic_cell_decomposition_of_setcells
#print axioms Hilbert16.Preparation.exists_definable_reduced_writing_cover_of_setcells

end Hilbert16.Blueprint.Packages
