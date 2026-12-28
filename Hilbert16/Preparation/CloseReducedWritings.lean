import Mathlib.Algebra.Order.Floor.Ring
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.DefinableReciprocal
import Hilbert16.Preparation.DefinableReducedWritings
import Hilbert16.Preparation.DefinableRestriction
import Hilbert16.Preparation.DerivativeDefinability
import Hilbert16.Preparation.DistinctCenterRecenterCovers
import Hilbert16.Preparation.Statements
/-!
# Step 1: Upgrading `DefinableReducedWriting` to `CloseReducedWriting`

Given a `DefinableReducedWriting C f` on a globally subanalytic set `C` where
`z (Fin.last n) ≠ 0`, we construct a finite globally subanalytic cover of `C`
on each piece of which `f` has a `CloseReducedWriting` (i.e. a strict side
`s ∈ {1, -1}` and `centerClose`: either `θ = 0` on the base or
`|z_n - θ(Fin.init z)| < ε * |z_n|` with `0 < ε < 1`).
-/

noncomputable section

namespace Hilbert16.Preparation

open Set

/-- Combine a finite indexed family of `CloseReducedWriting` covers into a
single finite cover. -/
theorem CloseReducedWriting.cover_iUnion {n : ℕ} {ι : Type*} [Fintype ι]
    {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (B : ι → Set (Space (n + 1)))
    (hcov : ∀ z ∈ C, ∃ i, z ∈ B i)
    (hB : ∀ i, ∃ (J : ℕ) (D : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (D k)) ∧
      (∀ z ∈ B i, ∃ k, z ∈ D k) ∧
      ∀ k, Nonempty (CloseReducedWriting (D k) f)) :
    ∃ (J : ℕ) (D : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (D k)) ∧
      (∀ z ∈ C, ∃ k, z ∈ D k) ∧
      ∀ k, Nonempty (CloseReducedWriting (D k) f) := by
  classical
  choose J D hDdef hDcov hDprep using hB
  let I := Σ i : ι, Fin (J i)
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fintype.card I, fun q => D (e.symm q).1 (e.symm q).2,
    fun q => hDdef (e.symm q).1 (e.symm q).2, ?_,
    fun q => hDprep (e.symm q).1 (e.symm q).2⟩
  intro z hz
  obtain ⟨i, hzi⟩ := hcov z hz
  obtain ⟨k, hzk⟩ := hDcov i z hzi
  refine ⟨e ⟨i, k⟩, ?_⟩
  change z ∈ D (e.symm (e ⟨i, k⟩)).1 (e.symm (e ⟨i, k⟩)).2
  rw [Equiv.symm_apply_apply]
  exact hzk

/-- Combine two `CloseReducedWriting` covers into a single finite cover. -/
theorem CloseReducedWriting.cover_union {n : ℕ}
    {C B₁ B₂ : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (hcov : ∀ z ∈ C, z ∈ B₁ ∨ z ∈ B₂)
    (hB₁ : ∃ (J : ℕ) (D : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (D k)) ∧
      (∀ z ∈ B₁, ∃ k, z ∈ D k) ∧
      ∀ k, Nonempty (CloseReducedWriting (D k) f))
    (hB₂ : ∃ (J : ℕ) (D : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (D k)) ∧
      (∀ z ∈ B₂, ∃ k, z ∈ D k) ∧
      ∀ k, Nonempty (CloseReducedWriting (D k) f)) :
    ∃ (J : ℕ) (D : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (D k)) ∧
      (∀ z ∈ C, ∃ k, z ∈ D k) ∧
      ∀ k, Nonempty (CloseReducedWriting (D k) f) := by
  refine CloseReducedWriting.cover_iUnion (ι := Fin 2)
    (fun i => if i = 0 then B₁ else B₂) ?_ ?_
  · intro z hz
    rcases hcov z hz with h1 | h2
    · exact ⟨0, h1⟩
    · exact ⟨1, h2⟩
  · intro i
    fin_cases i
    · simpa using hB₁
    · simpa using hB₂

/-- A `DefinableReducedWriting` with center `0` on a subset of `{z | z_n ≠ 0}`
splits into two `CloseReducedWriting` pieces (`z_n > 0` and `z_n < 0`). -/
theorem DefinableReducedWriting.exists_close_cover_of_zero_center {n : ℕ}
    {D : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : DefinableReducedWriting D f) (hD : GloballySubanalytic D)
    (hz_ne : ∀ z ∈ D, z (Fin.last n) ≠ 0)
    (hθ0 : W.θ = fun _ => 0) :
    ∃ (J : ℕ) (E : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (E k)) ∧
      (∀ z ∈ D, ∃ k, z ∈ E k) ∧
      ∀ k, Nonempty (CloseReducedWriting (E k) f) := by
  have hlast : GloballySubanalyticOn D (fun z => z (Fin.last n)) :=
    GloballySubanalyticOn.coordinate hD (Fin.last n)
  let E_pos : Set (Space (n + 1)) := {z | z ∈ D ∧ 0 < z (Fin.last n)}
  let E_neg : Set (Space (n + 1)) := {z | z ∈ D ∧ 0 < -z (Fin.last n)}
  have hE_pos : GloballySubanalytic E_pos := hlast.positive
  have hE_neg : GloballySubanalytic E_neg := (hlast.neg_on hD).positive
  refine ⟨2, fun k => if k = 0 then E_pos else E_neg, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact hE_pos
    · exact hE_neg
  · intro z hz
    rcases lt_trichotomy 0 (z (Fin.last n)) with hpos | h0 | hneg
    · exact ⟨0, hz, hpos⟩
    · exact absurd h0.symm (hz_ne z hz)
    · exact ⟨1, hz, neg_pos.mpr hneg⟩
  · intro k
    fin_cases k
    · dsimp only
      refine ⟨{
        toDefinableReducedWriting := W.restrict (fun _ hz => hz.1)
        s := 1
        hs := Or.inl rfl
        hsign := fun z hz => by
          change 0 < 1 * (z (Fin.last n) - W.θ (Fin.init z))
          rw [hθ0]
          simpa using hz.2
        hclose := Or.inl (fun p _ => by
          change W.θ p = 0
          rw [hθ0]) }⟩
    · dsimp only
      refine ⟨{
        toDefinableReducedWriting := W.restrict (fun _ hz => hz.1)
        s := -1
        hs := Or.inr rfl
        hsign := fun z hz => by
          change 0 < (-1) * (z (Fin.last n) - W.θ (Fin.init z))
          rw [hθ0]
          simpa using hz.2
        hclose := Or.inl (fun p _ => by
          change W.θ p = 0
          rw [hθ0]) }⟩

/-- Small-|z_n| piece (`0 < s_θ * θ(p)`, `0 < s_z * z_n`, `|z_n| ≤ (1/2) * |θ(p)|`):
recenter to `0` and apply `exists_close_cover_of_zero_center`. -/
theorem DefinableReducedWriting.exists_close_cover_small_z {n : ℕ}
    {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : DefinableReducedWriting C f) (hC : GloballySubanalytic C)
    (hz_ne : ∀ z ∈ C, z (Fin.last n) ≠ 0)
    (s_θ s_z : ℝ) (hs_θ : s_θ = 1 ∨ s_θ = -1) (hs_z : s_z = 1 ∨ s_z = -1) :
    let D := {z ∈ C | 0 < s_θ * W.θ (Fin.init z) ∧ 0 < s_z * z (Fin.last n) ∧
      |z (Fin.last n)| ≤ (1 / 2) * |W.θ (Fin.init z)|}
    GloballySubanalytic D ∧
    ∃ (J : ℕ) (E : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (E k)) ∧
      (∀ z ∈ D, ∃ k, z ∈ E k) ∧
      ∀ k, Nonempty (CloseReducedWriting (E k) f) := by
  intro D
  have hlast : GloballySubanalyticOn C (fun z => z (Fin.last n)) :=
    GloballySubanalyticOn.coordinate hC (Fin.last n)
  have hθC : GloballySubanalyticOn C (fun z => W.θ (Fin.init z)) :=
    W.hθ.comp_init hC
  have hsθC : GloballySubanalyticOn C (fun z => s_θ * W.θ (Fin.init z)) :=
    (GloballySubanalyticOn.const hC s_θ).mul hθC hC
  have hszC : GloballySubanalyticOn C (fun z => s_z * z (Fin.last n)) :=
    (GloballySubanalyticOn.const hC s_z).mul hlast hC
  have habs_z : GloballySubanalyticOn C (fun z => |z (Fin.last n)|) :=
    hlast.abs_on hC
  have habs_θ : GloballySubanalyticOn C (fun z => (1 / 2) * |W.θ (Fin.init z)|) :=
    (GloballySubanalyticOn.const hC (1 / 2)).mul (hθC.abs_on hC) hC
  have hD : GloballySubanalytic D := by
    convert (hsθC.positive.inter hszC.positive).inter
      (GloballySubanalyticOn.le_locus hC habs_z habs_θ) using 1
    ext z
    simp only [D, mem_ofPred_eq, mem_inter_iff]
    tauto
  refine ⟨hD, ?_⟩
  let lam : Space n → ℝ := posModify (fun p => |W.θ p|)
  have hlam : GloballySubanalyticOn univ lam :=
    (W.hθ.abs_on GloballySubanalytic.univ).posModify_univ
  have hlampos : ∀ p, 0 < lam p := posModify_pos _
  have hlam_inv : GloballySubanalyticOn univ (fun p => (lam p)⁻¹) :=
    hlam.inv_of_ne_zero GloballySubanalytic.univ (fun p _ => (hlampos p).ne')
  let c₀ : Space n → ℝ := fun p => (-s_θ * s_z) * (lam p)⁻¹
  have hc₀ : GloballySubanalyticOn univ c₀ :=
    (GloballySubanalyticOn.const GloballySubanalytic.univ (-s_θ * s_z)).mul
      hlam_inv GloballySubanalytic.univ
  have hθ0_def : GloballySubanalyticOn univ (fun _ : Space n => (0 : ℝ)) :=
    GloballySubanalyticOn.const GloballySubanalytic.univ 0
  have hlam_eq : ∀ z ∈ D, lam (Fin.init z) = |W.θ (Fin.init z)| := by
    intro z ⟨_, hzθ, _, _⟩
    have hpos : 0 < |W.θ (Fin.init z)| := by
      apply abs_pos.mpr
      intro h0
      rw [h0, mul_zero] at hzθ
      exact lt_irrefl 0 hzθ
    exact posModify_eq_of_pos (f := fun p => |W.θ p|) hpos
  have hbound : ∀ z ∈ D,
      |c₀ (Fin.init z) * writingDist (fun _ => 0) z ^ ((1 : ℚ) : ℝ)| ≤ 1 / 2 := by
    intro z ⟨hzC, hzθ, hzz, hle⟩
    have hθ_pos : 0 < |W.θ (Fin.init z)| :=
      abs_pos.mpr (fun h0 => by rw [h0, mul_zero] at hzθ; exact lt_irrefl 0 hzθ)
    have hdist0 : writingDist (fun _ => 0) z ^ ((1 : ℚ) : ℝ) = |z (Fin.last n)| := by
      simp [writingDist]
    have hlam_z := hlam_eq z ⟨hzC, hzθ, hzz, hle⟩
    rw [hdist0]
    change |(-s_θ * s_z) * (lam (Fin.init z))⁻¹ * (|z (Fin.last n)|)| ≤ 1 / 2
    rw [hlam_z]
    rcases hs_θ with rfl | rfl <;> rcases hs_z with rfl | rfl <;>
      simp only [one_mul, mul_one, neg_one_mul, mul_neg, neg_neg,
        abs_mul, abs_neg, abs_inv, abs_abs] <;>
      rw [inv_mul_le_iff₀ hθ_pos] <;> linarith
  have hlow : ∀ z ∈ D,
      (1 / 2 : ℝ) ≤ 1 + 1 * (c₀ (Fin.init z) * writingDist (fun _ => 0) z ^ ((1 : ℚ) : ℝ)) := by
    intro z hz
    have hb := (abs_le.mp (hbound z hz)).1
    linarith
  have heq : ∀ z ∈ D, writingDist W.θ z =
      lam (Fin.init z) * writingDist (fun _ => 0) z ^ ((0 : ℚ) : ℝ) *
        (1 + 1 * (c₀ (Fin.init z) * writingDist (fun _ => 0) z ^ ((1 : ℚ) : ℝ))) := by
    intro z ⟨hzC, hzθ, hzz, hle⟩
    have hlam_z := hlam_eq z ⟨hzC, hzθ, hzz, hle⟩
    have hdist1 : writingDist (fun _ => 0) z ^ ((1 : ℚ) : ℝ) = |z (Fin.last n)| := by
      simp [writingDist]
    rw [hlam_z, Rat.cast_zero, Real.rpow_zero, mul_one, hdist1]
    change |z (Fin.last n) - W.θ (Fin.init z)| =
      |W.θ (Fin.init z)| * (1 + 1 * ((-s_θ * s_z) * (lam (Fin.init z))⁻¹ * |z (Fin.last n)|))
    rw [hlam_z]
    rcases hs_θ with rfl | rfl <;> rcases hs_z with rfl | rfl
    · simp only [one_mul, mul_one] at hzθ hzz ⊢
      have hθa : |W.θ (Fin.init z)| = W.θ (Fin.init z) := abs_of_pos hzθ
      have hza : |z (Fin.last n)| = z (Fin.last n) := abs_of_pos hzz
      rw [hθa, hza] at hle ⊢
      rw [abs_of_neg (by linarith)]
      have hne : W.θ (Fin.init z) ≠ 0 := hzθ.ne'
      field_simp [hne]; ring
    · simp only [one_mul, neg_one_mul] at hzθ hzz ⊢
      have hz_neg : z (Fin.last n) < 0 := neg_pos.mp hzz
      have hθa : |W.θ (Fin.init z)| = W.θ (Fin.init z) := abs_of_pos hzθ
      have hza : |z (Fin.last n)| = -z (Fin.last n) := abs_of_neg hz_neg
      rw [hθa, hza] at hle ⊢
      rw [abs_of_neg (by linarith)]
      have hne : W.θ (Fin.init z) ≠ 0 := hzθ.ne'
      field_simp [hne]; ring
    · simp only [neg_one_mul, one_mul] at hzθ hzz ⊢
      have hθ_neg : W.θ (Fin.init z) < 0 := neg_pos.mp hzθ
      have hθa : |W.θ (Fin.init z)| = -W.θ (Fin.init z) := abs_of_neg hθ_neg
      have hza : |z (Fin.last n)| = z (Fin.last n) := abs_of_pos hzz
      rw [hθa, hza] at hle ⊢
      rw [abs_of_pos (by linarith)]
      have hne : W.θ (Fin.init z) ≠ 0 := hθ_neg.ne
      field_simp [hne]; ring
    · simp only [neg_one_mul] at hzθ hzz ⊢
      have hθ_neg : W.θ (Fin.init z) < 0 := neg_pos.mp hzθ
      have hz_neg : z (Fin.last n) < 0 := neg_pos.mp hzz
      have hθa : |W.θ (Fin.init z)| = -W.θ (Fin.init z) := abs_of_neg hθ_neg
      have hza : |z (Fin.last n)| = -z (Fin.last n) := abs_of_neg hz_neg
      rw [hθa, hza] at hle ⊢
      rw [abs_of_pos (by linarith)]
      have hne : W.θ (Fin.init z) ≠ 0 := hθ_neg.ne
      field_simp [hne]; ring
  let F := DefinableDistFactor.affine lam hlam hlampos 0 c₀ hc₀ 1 1 1 (1 / 2) (1 / 2)
    (by norm_num) hbound hlow heq
  let W' := (W.restrict (fun _ (hz : _ ∈ D) => hz.1)).recenter hθ0_def F
    (fun z hz => by simp [hz_ne z hz.1])
  exact W'.exists_close_cover_of_zero_center hD (fun z hz => hz_ne z hz.1) rfl

/-- Large-|z_n| piece (`0 < s_z * z_n`, `|θ(p)| ≤ (1/2) * |z_n|`):
recenter to `0` and apply `exists_close_cover_of_zero_center`. -/
theorem DefinableReducedWriting.exists_close_cover_large_z {n : ℕ}
    {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : DefinableReducedWriting C f) (hC : GloballySubanalytic C)
    (hz_ne : ∀ z ∈ C, z (Fin.last n) ≠ 0)
    (s_z : ℝ) (hs_z : s_z = 1 ∨ s_z = -1) :
    let D := {z ∈ C | 0 < s_z * z (Fin.last n) ∧
      |W.θ (Fin.init z)| ≤ (1 / 2) * |z (Fin.last n)|}
    GloballySubanalytic D ∧
    ∃ (J : ℕ) (E : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (E k)) ∧
      (∀ z ∈ D, ∃ k, z ∈ E k) ∧
      ∀ k, Nonempty (CloseReducedWriting (E k) f) := by
  intro D
  have hlast : GloballySubanalyticOn C (fun z => z (Fin.last n)) :=
    GloballySubanalyticOn.coordinate hC (Fin.last n)
  have hθC : GloballySubanalyticOn C (fun z => W.θ (Fin.init z)) :=
    W.hθ.comp_init hC
  have hszC : GloballySubanalyticOn C (fun z => s_z * z (Fin.last n)) :=
    (GloballySubanalyticOn.const hC s_z).mul hlast hC
  have habs_θ : GloballySubanalyticOn C (fun z => |W.θ (Fin.init z)|) :=
    hθC.abs_on hC
  have habs_z : GloballySubanalyticOn C (fun z => (1 / 2) * |z (Fin.last n)|) :=
    (GloballySubanalyticOn.const hC (1 / 2)).mul (hlast.abs_on hC) hC
  have hD : GloballySubanalytic D := by
    convert hszC.positive.inter (GloballySubanalyticOn.le_locus hC habs_θ habs_z) using 1
    ext z
    simp only [D, mem_ofPred_eq, mem_inter_iff]
    tauto
  refine ⟨hD, ?_⟩
  let c₀ : Space n → ℝ := fun p => -s_z * W.θ p
  have hc₀ : GloballySubanalyticOn univ c₀ :=
    (GloballySubanalyticOn.const GloballySubanalytic.univ (-s_z)).mul
      W.hθ GloballySubanalytic.univ
  have hθ0_def : GloballySubanalyticOn univ (fun _ : Space n => (0 : ℝ)) :=
    GloballySubanalyticOn.const GloballySubanalytic.univ 0
  have hbound : ∀ z ∈ D,
      |c₀ (Fin.init z) * writingDist (fun _ => 0) z ^ ((-1 : ℚ) : ℝ)| ≤ 1 / 2 := by
    intro z ⟨_, hzz, hle⟩
    have hz_pos : 0 < |z (Fin.last n)| :=
      abs_pos.mpr (fun h0 => by rw [h0, mul_zero] at hzz; exact lt_irrefl 0 hzz)
    have hdist0 : writingDist (fun _ => 0) z ^ ((-1 : ℚ) : ℝ) = |z (Fin.last n)|⁻¹ := by
      simp only [writingDist, sub_zero, Rat.cast_neg, Rat.cast_one, Real.rpow_neg_one]
    rw [hdist0]
    change |-s_z * W.θ (Fin.init z) * |z (Fin.last n)|⁻¹| ≤ 1 / 2
    rcases hs_z with rfl | rfl <;>
      simp only [one_mul, neg_one_mul, neg_neg, abs_mul, abs_neg, abs_inv, abs_abs] <;>
      rw [mul_inv_le_iff₀ hz_pos] <;> linarith
  have hlow : ∀ z ∈ D,
      (1 / 2 : ℝ) ≤ 1 + 1 * (c₀ (Fin.init z) * writingDist (fun _ => 0) z ^ ((-1 : ℚ) : ℝ)) := by
    intro z hz
    have hb := (abs_le.mp (hbound z hz)).1
    linarith
  have heq : ∀ z ∈ D, writingDist W.θ z =
      (fun _ : Space n => (1 : ℝ)) (Fin.init z) *
        writingDist (fun _ => 0) z ^ ((1 : ℚ) : ℝ) *
        (1 + 1 * (c₀ (Fin.init z) * writingDist (fun _ => 0) z ^ ((-1 : ℚ) : ℝ))) := by
    intro z ⟨_, hzz, hle⟩
    have hdist1 : writingDist (fun _ => 0) z ^ ((1 : ℚ) : ℝ) = |z (Fin.last n)| := by
      simp [writingDist]
    have hdist_inv : writingDist (fun _ => 0) z ^ ((-1 : ℚ) : ℝ) = |z (Fin.last n)|⁻¹ := by
      simp only [writingDist, sub_zero, Rat.cast_neg, Rat.cast_one, Real.rpow_neg_one]
    rw [hdist1, hdist_inv]
    change |z (Fin.last n) - W.θ (Fin.init z)| =
      1 * |z (Fin.last n)| * (1 + 1 * (-s_z * W.θ (Fin.init z) * |z (Fin.last n)|⁻¹))
    rcases hs_z with rfl | rfl
    · simp only [one_mul] at hzz ⊢
      have hza : |z (Fin.last n)| = z (Fin.last n) := abs_of_pos hzz
      rw [hza] at hle ⊢
      have hθ1 : -z (Fin.last n) < W.θ (Fin.init z) ∧ W.θ (Fin.init z) < z (Fin.last n) := by
        have := abs_le.mp hle
        constructor <;> linarith
      rw [abs_of_pos (by linarith)]
      have hne : z (Fin.last n) ≠ 0 := hzz.ne'
      field_simp [hne]; ring
    · simp only [neg_one_mul] at hzz ⊢
      have hz_neg : z (Fin.last n) < 0 := neg_pos.mp hzz
      have hza : |z (Fin.last n)| = -z (Fin.last n) := abs_of_neg hz_neg
      rw [hza] at hle ⊢
      have hθ1 : z (Fin.last n) < W.θ (Fin.init z) ∧ W.θ (Fin.init z) < -z (Fin.last n) := by
        have := abs_le.mp hle
        constructor <;> linarith
      rw [abs_of_neg (by linarith)]
      have hne : z (Fin.last n) ≠ 0 := hz_neg.ne
      field_simp [hne]; ring
  let F := DefinableDistFactor.affine (fun _ => 1)
    (GloballySubanalyticOn.const GloballySubanalytic.univ 1) (fun _ => zero_lt_one)
    1 c₀ hc₀ (-1) 1 1 (1 / 2) (1 / 2) (by norm_num) hbound hlow heq
  let W' := (W.restrict (fun _ (hz : _ ∈ D) => hz.1)).recenter hθ0_def F
    (fun z hz => by simp [hz_ne z hz.1])
  exact W'.exists_close_cover_of_zero_center hD (fun z hz => hz_ne z hz.1) rfl

/-- Single strip in the middle annulus:
`0 < s * (z_n - θ(p))`, `0 < |θ(p)|`, `(1/2) * |θ(p)| ≤ |z_n|`, and
`|z_n - θ_k(p)| ≤ (1/10) * |θ(p)|` where `θ_k(p) = θ(p) + s * t * |θ(p)|`
with `1/4 ≤ t`. -/
theorem DefinableReducedWriting.exists_close_cover_middle_strip {n : ℕ}
    {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : DefinableReducedWriting C f) (hC : GloballySubanalytic C)
    (hz_ne : ∀ z ∈ C, z (Fin.last n) ≠ 0)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (t : ℝ) (ht : 1 / 4 ≤ t) :
    let θ_t : Space n → ℝ := fun p => W.θ p + s * t * |W.θ p|
    let D := {z ∈ C | 0 < s * (z (Fin.last n) - W.θ (Fin.init z)) ∧
      0 < |W.θ (Fin.init z)| ∧
      (1 / 2) * |W.θ (Fin.init z)| ≤ |z (Fin.last n)| ∧
      |z (Fin.last n) - θ_t (Fin.init z)| ≤ (1 / 10) * |W.θ (Fin.init z)|}
    GloballySubanalytic D ∧
    ∃ (J : ℕ) (E : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (E k)) ∧
      (∀ z ∈ D, ∃ k, z ∈ E k) ∧
      ∀ k, Nonempty (CloseReducedWriting (E k) f) := by
  intro θ_t D
  have hθ_abs_univ : GloballySubanalyticOn univ (fun p => |W.θ p|) :=
    W.hθ.abs_on GloballySubanalytic.univ
  have hθ_t_univ : GloballySubanalyticOn univ θ_t :=
    W.hθ.add ((GloballySubanalyticOn.const GloballySubanalytic.univ (s * t)).mul
      hθ_abs_univ GloballySubanalytic.univ) GloballySubanalytic.univ
  have hlast : GloballySubanalyticOn C (fun z => z (Fin.last n)) :=
    GloballySubanalyticOn.coordinate hC (Fin.last n)
  have hθC : GloballySubanalyticOn C (fun z => W.θ (Fin.init z)) :=
    W.hθ.comp_init hC
  have hθtC : GloballySubanalyticOn C (fun z => θ_t (Fin.init z)) :=
    hθ_t_univ.comp_init hC
  have hsignC : GloballySubanalyticOn C
      (fun z => s * (z (Fin.last n) - W.θ (Fin.init z))) :=
    (GloballySubanalyticOn.const hC s).mul (hlast.sub hθC hC) hC
  have habsθC : GloballySubanalyticOn C (fun z => |W.θ (Fin.init z)|) :=
    hθC.abs_on hC
  have hhalfθC : GloballySubanalyticOn C (fun z => (1 / 2) * |W.θ (Fin.init z)|) :=
    (GloballySubanalyticOn.const hC (1 / 2)).mul habsθC hC
  have htenthθC : GloballySubanalyticOn C (fun z => (1 / 10) * |W.θ (Fin.init z)|) :=
    (GloballySubanalyticOn.const hC (1 / 10)).mul habsθC hC
  have habszC : GloballySubanalyticOn C (fun z => |z (Fin.last n)|) :=
    hlast.abs_on hC
  have hdist_tC : GloballySubanalyticOn C
      (fun z => |z (Fin.last n) - θ_t (Fin.init z)|) :=
    (hlast.sub hθtC hC).abs_on hC
  have hD : GloballySubanalytic D := by
    convert ((hsignC.positive.inter habsθC.positive).inter
      (GloballySubanalyticOn.le_locus hC hhalfθC habszC)).inter
      (GloballySubanalyticOn.le_locus hC hdist_tC htenthθC) using 1
    ext z
    simp only [D, mem_ofPred_eq, mem_inter_iff]
    tauto
  refine ⟨hD, ?_⟩
  let D_eq : Set (Space (n + 1)) :=
    {z ∈ D | z (Fin.last n) - θ_t (Fin.init z) = 0}
  let D_pos : Set (Space (n + 1)) :=
    {z ∈ D | 0 < z (Fin.last n) - θ_t (Fin.init z)}
  let D_neg : Set (Space (n + 1)) :=
    {z ∈ D | 0 < -(z (Fin.last n) - θ_t (Fin.init z))}
  have hdiffD : GloballySubanalyticOn D
      (fun z => z (Fin.last n) - θ_t (Fin.init z)) :=
    (hlast.sub hθtC hC).mono hD (fun _ hz => hz.1)
  have hD_eq : GloballySubanalytic D_eq := hdiffD.eq_const 0
  have hD_pos : GloballySubanalytic D_pos := hdiffD.positive
  have hD_neg : GloballySubanalytic D_neg := (hdiffD.neg_on hD).positive
  have hside (s' : ℝ) (hs' : s' = 1 ∨ s' = -1) :
      let D_s' := {z ∈ D | 0 < s' * (z (Fin.last n) - θ_t (Fin.init z))}
      GloballySubanalytic D_s' →
      Nonempty (CloseReducedWriting D_s' f) := by
    intro D_s' _hDs'
    have ht_pos : 0 < t := by linarith
    let lam : Space n → ℝ := fun p => t * posModify (fun p => |W.θ p|) p
    have hlam : GloballySubanalyticOn univ lam :=
      (GloballySubanalyticOn.const GloballySubanalytic.univ t).mul
        hθ_abs_univ.posModify_univ GloballySubanalytic.univ
    have hlampos : ∀ p, 0 < lam p :=
      fun p => mul_pos ht_pos (posModify_pos _ p)
    have hlam_inv : GloballySubanalyticOn univ (fun p => (lam p)⁻¹) :=
      hlam.inv_of_ne_zero GloballySubanalytic.univ (fun p _ => (hlampos p).ne')
    let c₀ : Space n → ℝ := fun p => (s * s') * (lam p)⁻¹
    have hc₀ : GloballySubanalyticOn univ c₀ :=
      (GloballySubanalyticOn.const GloballySubanalytic.univ (s * s')).mul
        hlam_inv GloballySubanalytic.univ
    have hlam_eq : ∀ z ∈ D_s', lam (Fin.init z) = t * |W.θ (Fin.init z)| := by
      intro z ⟨⟨_, _, hθpos, _, _⟩, _⟩
      change t * posModify (fun p => |W.θ p|) (Fin.init z) = t * |W.θ (Fin.init z)|
      rw [posModify_eq_of_pos (f := fun p => |W.θ p|) hθpos]
    have hbound : ∀ z ∈ D_s',
        |c₀ (Fin.init z) * writingDist θ_t z ^ ((1 : ℚ) : ℝ)| ≤ 2 / 5 := by
      intro z ⟨⟨hzC, hsign, hθpos, hhalf, htenth⟩, hzs'⟩
      have hlam_pos_z : 0 < t * |W.θ (Fin.init z)| := mul_pos ht_pos hθpos
      have hd1 : writingDist θ_t z ^ ((1 : ℚ) : ℝ) = |z (Fin.last n) - θ_t (Fin.init z)| := by
        simp [writingDist]
      have hlam_z := hlam_eq z ⟨⟨hzC, hsign, hθpos, hhalf, htenth⟩, hzs'⟩
      rw [hd1]
      change |(s * s') * (lam (Fin.init z))⁻¹ * (|z (Fin.last n) - θ_t (Fin.init z)|)| ≤ 2 / 5
      rw [hlam_z]
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
        simp only [one_mul, mul_one, neg_one_mul, mul_neg, neg_neg,
          abs_mul, abs_neg, abs_inv, abs_of_pos hlam_pos_z, abs_abs] <;>
        rw [inv_mul_le_iff₀ hlam_pos_z] <;>
        nlinarith [hθpos, ht, htenth]
    have hlow : ∀ z ∈ D_s',
        (1 / 2 : ℝ) ≤ 1 + 1 * (c₀ (Fin.init z) * writingDist θ_t z ^ ((1 : ℚ) : ℝ)) := by
      intro z hz
      have hb := (abs_le.mp (hbound z hz)).1
      linarith
    have heq : ∀ z ∈ D_s', writingDist W.θ z =
        lam (Fin.init z) * writingDist θ_t z ^ ((0 : ℚ) : ℝ) *
          (1 + 1 * (c₀ (Fin.init z) * writingDist θ_t z ^ ((1 : ℚ) : ℝ))) := by
      intro z ⟨⟨hzC, hsign, hθpos, hhalf, htenth⟩, hzs'⟩
      have hlam_z := hlam_eq z ⟨⟨hzC, hsign, hθpos, hhalf, htenth⟩, hzs'⟩
      have hd1 : writingDist θ_t z ^ ((1 : ℚ) : ℝ) = |z (Fin.last n) - θ_t (Fin.init z)| := by
        simp [writingDist]
      rw [hlam_z, Rat.cast_zero, Real.rpow_zero, mul_one, hd1]
      change |z (Fin.last n) - W.θ (Fin.init z)| =
        t * |W.θ (Fin.init z)| * (1 + 1 * ((s * s') * (lam (Fin.init z))⁻¹ *
          |z (Fin.last n) - θ_t (Fin.init z)|))
      rw [hlam_z]
      have hne : t * |W.θ (Fin.init z)| ≠ 0 := (mul_pos ht_pos hθpos).ne'
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
      · simp only [one_mul] at hsign hzs' ⊢
        rw [abs_of_pos hsign, abs_of_pos hzs']
        dsimp [θ_t]; field_simp [hne]; ring
      · simp only [one_mul, neg_one_mul] at hsign hzs' ⊢
        rw [abs_of_pos hsign, abs_of_neg (neg_pos.mp hzs')]
        dsimp [θ_t]; field_simp [hne]; ring
      · simp only [neg_one_mul, one_mul] at hsign hzs' ⊢
        rw [abs_of_neg (neg_pos.mp hsign), abs_of_pos hzs']
        dsimp [θ_t]; field_simp [hne]; ring
      · simp only [neg_one_mul] at hsign hzs' ⊢
        rw [abs_of_neg (neg_pos.mp hsign), abs_of_neg (neg_pos.mp hzs')]
        dsimp [θ_t]; field_simp [hne]; ring
    let F := DefinableDistFactor.affine lam hlam hlampos 0 c₀ hc₀ 1 1 1 (1 / 2) (2 / 5)
      (by norm_num) hbound hlow heq
    have hne_t : ∀ z ∈ D_s', z (Fin.last n) ≠ θ_t (Fin.init z) := by
      intro z ⟨_, hzs'⟩ h0
      rw [h0, sub_self, mul_zero] at hzs'
      exact lt_irrefl 0 hzs'
    let W' := (W.restrict (fun _ (hz : _ ∈ D_s') => hz.1.1)).recenter hθ_t_univ F hne_t
    refine ⟨{
      toDefinableReducedWriting := W'
      s := s'
      hs := hs'
      hsign := fun z hz => hz.2
      hclose := Or.inr ⟨2 / 3, by norm_num, by norm_num, fun z hz => ?_⟩ }⟩
    change |z (Fin.last n) - θ_t (Fin.init z)| < (2 / 3) * |z (Fin.last n)|
    rcases hz with ⟨⟨_, _, hθpos, hhalf, htenth⟩, _⟩
    linarith
  let hW_eq : DefinableReducedWriting D_eq f :=
    (W.restrict (fun _ (hz : _ ∈ D_eq) => hz.1.1)).collapse hθ_t_univ
      (fun z hz => sub_eq_zero.mp hz.2)
      (GloballySubanalyticOn.const GloballySubanalytic.univ 0)
  obtain ⟨J₀, E₀, hE₀def, hE₀cov, hE₀prep⟩ :=
    hW_eq.exists_close_cover_of_zero_center hD_eq (fun z hz => hz_ne z hz.1.1) rfl
  have hpos_cover : ∃ (J : ℕ) (E : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (E k)) ∧
      (∀ z ∈ D_pos, ∃ k, z ∈ E k) ∧
      ∀ k, Nonempty (CloseReducedWriting (E k) f) := by
    have hD_pos' : GloballySubanalytic
        {z ∈ D | 0 < 1 * (z (Fin.last n) - θ_t (Fin.init z))} := by
      simpa only [one_mul] using hD_pos
    refine ⟨1, fun _ => {z ∈ D | 0 < 1 * (z (Fin.last n) - θ_t (Fin.init z))},
      fun _ => hD_pos', fun z hz => ⟨0, hz.1, by simpa only [one_mul] using hz.2⟩,
      fun _ => hside 1 (Or.inl rfl) hD_pos'⟩
  have hneg_cover : ∃ (J : ℕ) (E : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (E k)) ∧
      (∀ z ∈ D_neg, ∃ k, z ∈ E k) ∧
      ∀ k, Nonempty (CloseReducedWriting (E k) f) := by
    have hD_neg' : GloballySubanalytic
        {z ∈ D | 0 < (-1) * (z (Fin.last n) - θ_t (Fin.init z))} := by
      simpa only [neg_one_mul] using hD_neg
    refine ⟨1, fun _ => {z ∈ D | 0 < (-1) * (z (Fin.last n) - θ_t (Fin.init z))},
      fun _ => hD_neg', fun z hz => ⟨0, hz.1, by simpa only [neg_one_mul] using hz.2⟩,
      fun _ => hside (-1) (Or.inr rfl) hD_neg'⟩
  refine CloseReducedWriting.cover_union (B₁ := D_eq) (B₂ := D_pos ∪ D_neg) ?_
    ⟨J₀, E₀, hE₀def, hE₀cov, hE₀prep⟩
    (CloseReducedWriting.cover_union (fun _ hz => hz) hpos_cover hneg_cover)
  intro z hz
  rcases lt_trichotomy 0 (z (Fin.last n) - θ_t (Fin.init z)) with hpos | h0 | hneg
  · exact Or.inr (Or.inl ⟨hz, hpos⟩)
  · exact Or.inl ⟨hz, h0.symm⟩
  · exact Or.inr (Or.inr ⟨hz, neg_pos.mpr hneg⟩)

/-- Step 1 main theorem: Every `DefinableReducedWriting` on a globally subanalytic
subset `C` of `{z | z_n ≠ 0}` admits a finite globally subanalytic cover by
`CloseReducedWriting`s. -/
theorem DefinableReducedWriting.exists_close_cover {n : ℕ}
    {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : DefinableReducedWriting C f) (hC : GloballySubanalytic C)
    (hz_ne : ∀ z ∈ C, z (Fin.last n) ≠ 0) :
    ∃ (J : ℕ) (D : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (D k)) ∧
      (∀ z ∈ C, ∃ k, z ∈ D k) ∧
      ∀ k, Nonempty (CloseReducedWriting (D k) f) := by
  classical
  have hlast : GloballySubanalyticOn C (fun z => z (Fin.last n)) :=
    GloballySubanalyticOn.coordinate hC (Fin.last n)
  have hθC : GloballySubanalyticOn C (fun z => W.θ (Fin.init z)) :=
    W.hθ.comp_init hC
  have hdiffC : GloballySubanalyticOn C (fun z => z (Fin.last n) - W.θ (Fin.init z)) :=
    hlast.sub hθC hC
  have hdC : GloballySubanalyticOn C (writingDist W.θ) :=
    GloballySubanalyticOn.writingDist hC W.hθ
  have habszC : GloballySubanalyticOn C (fun z => |z (Fin.last n)|) :=
    hlast.abs_on hC
  have hhalf_zC : GloballySubanalyticOn C (fun z => (1 / 2) * |z (Fin.last n)|) :=
    (GloballySubanalyticOn.const hC (1 / 2)).mul habszC hC
  -- 1. C_eq: z_n = θ(p)
  let C_eq : Set (Space (n + 1)) := {z ∈ C | z (Fin.last n) - W.θ (Fin.init z) = 0}
  have hC_eq : GloballySubanalytic C_eq := hdiffC.eq_const 0
  have hcov_eq : ∃ (J : ℕ) (D : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (D k)) ∧
      (∀ z ∈ C_eq, ∃ k, z ∈ D k) ∧
      ∀ k, Nonempty (CloseReducedWriting (D k) f) := by
    let W_eq := (W.restrict (fun _ (hz : _ ∈ C_eq) => hz.1)).collapse W.hθ
      (fun z hz => sub_eq_zero.mp hz.2)
      (GloballySubanalyticOn.const GloballySubanalytic.univ 0)
    exact W_eq.exists_close_cover_of_zero_center hC_eq (fun z hz => hz_ne z hz.1) rfl
  -- 2. C_θ0: θ(p) = 0
  let C_θ0 : Set (Space (n + 1)) := {z ∈ C | W.θ (Fin.init z) = 0}
  have hC_θ0 : GloballySubanalytic C_θ0 := hθC.eq_const 0
  have hcov_θ0 : ∃ (J : ℕ) (D : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (D k)) ∧
      (∀ z ∈ C_θ0, ∃ k, z ∈ D k) ∧
      ∀ k, Nonempty (CloseReducedWriting (D k) f) := by
    let W_θ0 := (W.restrict (fun _ (hz : _ ∈ C_θ0) => hz.1)).replaceCenter (fun _ => 0)
      (GloballySubanalyticOn.const GloballySubanalytic.univ 0) (fun z hz => hz.2)
    exact W_θ0.exists_close_cover_of_zero_center hC_θ0 (fun z hz => hz_ne z hz.1) rfl
  -- 3. C_close: |z_n - θ(p)| ≤ (1/2) * |z_n| and 0 < s * (z_n - θ(p))
  let C_close_pos : Set (Space (n + 1)) :=
    {z ∈ C | 0 < z (Fin.last n) - W.θ (Fin.init z) ∧
      writingDist W.θ z ≤ (1 / 2) * |z (Fin.last n)|}
  let C_close_neg : Set (Space (n + 1)) :=
    {z ∈ C | 0 < -(z (Fin.last n) - W.θ (Fin.init z)) ∧
      writingDist W.θ z ≤ (1 / 2) * |z (Fin.last n)|}
  have hC_close_pos : GloballySubanalytic C_close_pos := by
    convert hdiffC.positive.inter (GloballySubanalyticOn.le_locus hC hdC hhalf_zC) using 1
    ext z; simp only [C_close_pos, mem_ofPred_eq, mem_inter_iff]; tauto
  have hC_close_neg : GloballySubanalytic C_close_neg := by
    convert (hdiffC.neg_on hC).positive.inter
      (GloballySubanalyticOn.le_locus hC hdC hhalf_zC) using 1
    ext z; simp only [C_close_neg, mem_ofPred_eq, mem_inter_iff]; tauto
  have hcov_close : ∃ (J : ℕ) (D : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (D k)) ∧
      (∀ z ∈ C_close_pos ∪ C_close_neg, ∃ k, z ∈ D k) ∧
      ∀ k, Nonempty (CloseReducedWriting (D k) f) := by
    refine ⟨2, fun k => if k = 0 then C_close_pos else C_close_neg, ?_, ?_, ?_⟩
    · intro k; fin_cases k
      · exact hC_close_pos
      · exact hC_close_neg
    · rintro z (hz | hz)
      · exact ⟨0, hz⟩
      · exact ⟨1, hz⟩
    · intro k; fin_cases k
      · dsimp only
        refine ⟨{
          toDefinableReducedWriting := W.restrict (fun _ (hz : _ ∈ C_close_pos) => hz.1)
          s := 1
          hs := Or.inl rfl
          hsign := fun z hz => by
            change 0 < 1 * (z (Fin.last n) - W.θ (Fin.init z))
            simpa using hz.2.1
          hclose := Or.inr ⟨2 / 3, by norm_num, by norm_num, fun z hz => by
            change |z (Fin.last n) - W.θ (Fin.init z)| < (2 / 3) * |z (Fin.last n)|
            have h1 : 0 < |z (Fin.last n)| := abs_pos.mpr (hz_ne z hz.1)
            have h2 : |z (Fin.last n) - W.θ (Fin.init z)| ≤ (1 / 2) * |z (Fin.last n)| := hz.2.2
            linarith⟩ }⟩
      · dsimp only
        refine ⟨{
          toDefinableReducedWriting := W.restrict (fun _ (hz : _ ∈ C_close_neg) => hz.1)
          s := -1
          hs := Or.inr rfl
          hsign := fun z hz => by
            change 0 < (-1) * (z (Fin.last n) - W.θ (Fin.init z))
            simpa using hz.2.1
          hclose := Or.inr ⟨2 / 3, by norm_num, by norm_num, fun z hz => by
            change |z (Fin.last n) - W.θ (Fin.init z)| < (2 / 3) * |z (Fin.last n)|
            have h1 : 0 < |z (Fin.last n)| := abs_pos.mpr (hz_ne z hz.1)
            have h2 : |z (Fin.last n) - W.θ (Fin.init z)| ≤ (1 / 2) * |z (Fin.last n)| := hz.2.2
            linarith⟩ }⟩
  -- 4. Small |z_n| pieces (4 sign combinations)
  let signVal : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
  have hsignVal (i : Fin 2) : signVal i = 1 ∨ signVal i = -1 := by
    fin_cases i <;> simp [signVal]
  let C_small (p : Fin 2 × Fin 2) : Set (Space (n + 1)) :=
    {z ∈ C | 0 < signVal p.1 * W.θ (Fin.init z) ∧
      0 < signVal p.2 * z (Fin.last n) ∧
      |z (Fin.last n)| ≤ (1 / 2) * |W.θ (Fin.init z)|}
  have hcov_small : ∃ (J : ℕ) (D : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (D k)) ∧
      (∀ z ∈ ⋃ p : Fin 2 × Fin 2, C_small p, ∃ k, z ∈ D k) ∧
      ∀ k, Nonempty (CloseReducedWriting (D k) f) :=
    CloseReducedWriting.cover_iUnion C_small
      (fun z hz => mem_iUnion.mp hz)
      (fun p => (W.exists_close_cover_small_z hC hz_ne
        (signVal p.1) (signVal p.2) (hsignVal p.1) (hsignVal p.2)).2)
  -- 5. Large |z_n| pieces (2 sign combinations)
  let C_large (i : Fin 2) : Set (Space (n + 1)) :=
    {z ∈ C | 0 < signVal i * z (Fin.last n) ∧
      |W.θ (Fin.init z)| ≤ (1 / 2) * |z (Fin.last n)|}
  have hcov_large : ∃ (J : ℕ) (D : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (D k)) ∧
      (∀ z ∈ ⋃ i : Fin 2, C_large i, ∃ k, z ∈ D k) ∧
      ∀ k, Nonempty (CloseReducedWriting (D k) f) :=
    CloseReducedWriting.cover_iUnion C_large
      (fun z hz => mem_iUnion.mp hz)
      (fun i => (W.exists_close_cover_large_z hC hz_ne (signVal i) (hsignVal i)).2)
  -- 6. Middle strip pieces: (i : Fin 2, k : Fin 30)
  let t_grid (k : Fin 30) : ℝ := 1 / 4 + (k.val : ℝ) * (1 / 10)
  have ht_grid (k : Fin 30) : 1 / 4 ≤ t_grid k := by
    have hk : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
    dsimp [t_grid]
    linarith
  let C_mid (p : Fin 2 × Fin 30) : Set (Space (n + 1)) :=
    let s := signVal p.1
    let t := t_grid p.2
    let θ_t : Space n → ℝ := fun x => W.θ x + s * t * |W.θ x|
    {z ∈ C | 0 < s * (z (Fin.last n) - W.θ (Fin.init z)) ∧
      0 < |W.θ (Fin.init z)| ∧
      (1 / 2) * |W.θ (Fin.init z)| ≤ |z (Fin.last n)| ∧
      |z (Fin.last n) - θ_t (Fin.init z)| ≤ (1 / 10) * |W.θ (Fin.init z)|}
  have hcov_mid : ∃ (J : ℕ) (D : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (D k)) ∧
      (∀ z ∈ ⋃ p : Fin 2 × Fin 30, C_mid p, ∃ k, z ∈ D k) ∧
      ∀ k, Nonempty (CloseReducedWriting (D k) f) :=
    CloseReducedWriting.cover_iUnion C_mid
      (fun z hz => mem_iUnion.mp hz)
      (fun p => (W.exists_close_cover_middle_strip hC hz_ne
        (signVal p.1) (hsignVal p.1) (t_grid p.2) (ht_grid p.2)).2)
  -- Combine all 6 families
  refine CloseReducedWriting.cover_union (B₁ := C_eq ∪ C_θ0)
    (B₂ := (C_close_pos ∪ C_close_neg) ∪
      ((⋃ p, C_small p) ∪ ((⋃ i, C_large i) ∪ (⋃ p, C_mid p))))
    ?_
    (CloseReducedWriting.cover_union (fun _ hz => hz) hcov_eq hcov_θ0)
    (CloseReducedWriting.cover_union (fun _ hz => hz) hcov_close
      (CloseReducedWriting.cover_union (fun _ hz => hz) hcov_small
        (CloseReducedWriting.cover_union (fun _ hz => hz) hcov_large hcov_mid)))
  -- Prove that every z ∈ C belongs to one of the 6 families
  intro z hz
  by_cases heq_z : z (Fin.last n) - W.θ (Fin.init z) = 0
  · exact Or.inl (Or.inl ⟨hz, heq_z⟩)
  by_cases hθ0_z : W.θ (Fin.init z) = 0
  · exact Or.inl (Or.inr ⟨hz, hθ0_z⟩)
  by_cases hclose_z : writingDist W.θ z ≤ (1 / 2) * |z (Fin.last n)|
  · rcases lt_or_gt_of_ne heq_z with hneg | hpos
    · exact Or.inr (Or.inl (Or.inr ⟨hz, neg_pos.mpr hneg, hclose_z⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨hz, hpos, hclose_z⟩))
  have hiz : ∃ i : Fin 2, 0 < signVal i * z (Fin.last n) := by
    rcases lt_or_gt_of_ne (hz_ne z hz) with hneg | hpos
    · exact ⟨1, by simp [signVal, hneg]⟩
    · exact ⟨0, by simp [signVal, hpos]⟩
  obtain ⟨iz, hiz_pos⟩ := hiz
  have hiθ : ∃ i : Fin 2, 0 < signVal i * W.θ (Fin.init z) := by
    rcases lt_or_gt_of_ne hθ0_z with hneg | hpos
    · exact ⟨1, by simp [signVal, hneg]⟩
    · exact ⟨0, by simp [signVal, hpos]⟩
  obtain ⟨iθ, hiθ_pos⟩ := hiθ
  by_cases hsmall : |z (Fin.last n)| ≤ (1 / 2) * |W.θ (Fin.init z)|
  · exact Or.inr (Or.inr (Or.inl (mem_iUnion.mpr ⟨(iθ, iz), hz, hiθ_pos, hiz_pos, hsmall⟩)))
  by_cases hlarge : |W.θ (Fin.init z)| ≤ (1 / 2) * |z (Fin.last n)|
  · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_iUnion.mpr ⟨iz, hz, hiz_pos, hlarge⟩))))
  -- Otherwise z is in the middle annulus: (1/4) * |θ(p)| ≤ writingDist W.θ z ≤ 3 * |θ(p)|
  push Not at hclose_z hsmall hlarge
  have hθ_pos : 0 < |W.θ (Fin.init z)| := abs_pos.mpr hθ0_z
  have hd_lo : (1 / 4) * |W.θ (Fin.init z)| ≤ writingDist W.θ z := by linarith
  have hd_hi : writingDist W.θ z ≤ 3 * |W.θ (Fin.init z)| := by
    have htri : writingDist W.θ z ≤ |z (Fin.last n)| + |W.θ (Fin.init z)| := by
      unfold writingDist
      exact abs_sub _ _
    linarith
  have hidiff : ∃ i : Fin 2, 0 < signVal i * (z (Fin.last n) - W.θ (Fin.init z)) := by
    rcases lt_or_gt_of_ne heq_z with hneg | hpos
    · refine ⟨1, ?_⟩
      change 0 < (-1) * (z (Fin.last n) - W.θ (Fin.init z))
      linarith
    · refine ⟨0, ?_⟩
      change 0 < 1 * (z (Fin.last n) - W.θ (Fin.init z))
      linarith
  obtain ⟨idiff, hidiff_pos⟩ := hidiff
  let ratio : ℝ := writingDist W.θ z / |W.θ (Fin.init z)|
  have hr_lo : 1 / 4 ≤ ratio := (le_div_iff₀ hθ_pos).mpr hd_lo
  have hr_hi : ratio ≤ 3 := (div_le_iff₀ hθ_pos).mpr hd_hi
  let idx : ℕ := ⌊(ratio - 1 / 4) * 10⌋₊
  have hidx_nonneg : 0 ≤ (ratio - 1 / 4) * 10 := by linarith
  have hidx_lt : idx < 30 := by
    have h1 : (idx : ℝ) ≤ (ratio - 1 / 4) * 10 := Nat.floor_le hidx_nonneg
    have h2 : (ratio - 1 / 4) * 10 < (30 : ℕ) := by push_cast; linarith
    exact_mod_cast lt_of_le_of_lt h1 h2
  let k : Fin 30 := ⟨idx, hidx_lt⟩
  refine Or.inr (Or.inr (Or.inr (Or.inr (mem_iUnion.mpr ⟨(idiff, k), hz,
    hidiff_pos, hθ_pos, hsmall.le, ?_⟩))))
  have hfloor_le : (idx : ℝ) ≤ (ratio - 1 / 4) * 10 := Nat.floor_le hidx_nonneg
  have hlt_floor : (ratio - 1 / 4) * 10 < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht_le : t_grid k ≤ ratio := by
    dsimp [t_grid, k]
    linarith
  have hlt_t : ratio ≤ t_grid k + 1 / 10 := by
    dsimp [t_grid, k]
    linarith
  have hdist_eq : |z (Fin.last n) - (W.θ (Fin.init z) +
      signVal idiff * t_grid k * |W.θ (Fin.init z)|)| =
      |writingDist W.θ z - t_grid k * (|W.θ (Fin.init z)|)| := by
    unfold writingDist
    rcases hsignVal idiff with hs1 | hs1
    · rw [hs1, one_mul] at hidiff_pos ⊢
      rw [abs_of_pos hidiff_pos]
      congr 1
      ring
    · rw [hs1, neg_one_mul] at hidiff_pos ⊢
      rw [abs_of_neg (neg_pos.mp hidiff_pos)]
      rw [← abs_neg]
      congr 1
      ring
  change |z (Fin.last n) - (W.θ (Fin.init z) +
    signVal idiff * t_grid k * |W.θ (Fin.init z)|)| ≤ (1 / 10) * |W.θ (Fin.init z)|
  rw [hdist_eq, abs_le]
  have hmul_lo : t_grid k * |W.θ (Fin.init z)| ≤ writingDist W.θ z :=
    (le_div_iff₀ hθ_pos).mp ht_le
  have hmul_hi : writingDist W.θ z ≤ (t_grid k + 1 / 10) * |W.θ (Fin.init z)| :=
    (div_le_iff₀ hθ_pos).mp hlt_t
  constructor <;> linarith

end Hilbert16.Preparation
