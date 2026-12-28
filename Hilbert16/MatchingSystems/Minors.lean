import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Hilbert16.Blueprint.Matching.WordData.CyclicNext
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
/-!
# Maximal minors and cyclic transfer matrices

A linear map between coordinate spaces is surjective exactly when one of its maximal minors
is nonzero. A cyclic first-order transfer system `s (j + 1) - h j * s j` is invertible when
the product of its multipliers differs from one.
-/

noncomputable section

namespace Hilbert16.MatchingSystems

open Hilbert16.Blueprint

/-- The square minor of a linear map on the selected source coordinates. -/
def minorMatrix {n m : ℕ} (L : Space n →L[ℝ] Space m) (c : Fin m ↪ Fin n) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r s => L (Pi.single (c s) 1) r

/-- A surjective linear map between coordinate spaces has a nonzero maximal minor. -/
theorem exists_minor_det_ne_zero {n m : ℕ} (L : Space n →L[ℝ] Space m)
    (hL : Function.Surjective L) : ∃ c : Fin m ↪ Fin n, (minorMatrix L c).det ≠ 0 := by
  classical
  let S : Set (Space m) := Set.range fun j : Fin n => L (Pi.single j (1 : ℝ))
  have hspan : Submodule.span ℝ S = ⊤ := by
    calc
      Submodule.span ℝ S = LinearMap.range (L : Space n →ₗ[ℝ] Space m) := by
        rw [LinearMap.range_eq_map, ← (Pi.basisFun ℝ (Fin n)).span_eq,
          LinearMap.map_span]
        congr 1
        ext z
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨Pi.basisFun ℝ (Fin n) j, ⟨j, rfl⟩, by simp [Pi.basisFun_apply]⟩
        · rintro ⟨a, ⟨j, rfl⟩, rfl⟩
          exact ⟨j, by simp [Pi.basisFun_apply]⟩
      _ = ⊤ := LinearMap.range_eq_top.mpr hL
  have hdim : Module.finrank ℝ (Submodule.span ℝ S) = m := by
    rw [hspan, finrank_top, Module.finrank_pi]
    simp
  obtain ⟨f, hfS, -, hfi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  let g : Fin m → Space m := fun i => f (Fin.cast hdim.symm i)
  have hgS : ∀ i, g i ∈ S := fun i => hfS _
  have hgi : LinearIndependent ℝ g := hfi.comp _ (Fin.cast_injective hdim.symm)
  let pick : Fin m → Fin n := fun i => Classical.choose (Set.mem_range.mp (hgS i))
  have hpick (i : Fin m) : L (Pi.single (pick i) (1 : ℝ)) = g i :=
    Classical.choose_spec (Set.mem_range.mp (hgS i))
  let c : Fin m ↪ Fin n :=
    ⟨pick, fun i j hij => hgi.injective <| by
      calc
        g i = L (Pi.single (pick i) (1 : ℝ)) := (hpick i).symm
        _ = L (Pi.single (pick j) (1 : ℝ)) := by rw [hij]
        _ = g j := hpick j⟩
  refine ⟨c, ?_⟩
  have hcol_eq : (minorMatrix L c).col = g := by
    funext i r
    change L (Pi.single (pick i) (1 : ℝ)) r = g i r
    exact congrFun (hpick i) r
  have hcols : LinearIndependent ℝ (minorMatrix L c).col := by
    rw [hcol_eq]
    exact hgi
  have hA : IsUnit (minorMatrix L c) :=
    (Matrix.linearIndependent_cols_iff_isUnit).mp hcols
  exact ((minorMatrix L c).isUnit_iff_isUnit_det.mp hA).ne_zero

/-- A nonzero maximal minor makes a linear map surjective. -/
theorem surjective_of_minor_det_ne_zero {n m : ℕ} (L : Space n →L[ℝ] Space m)
    (c : Fin m ↪ Fin n) (h : (minorMatrix L c).det ≠ 0) : Function.Surjective L := by
  classical
  intro z
  let A := minorMatrix L c
  letI : Invertible A.det := invertibleOfNonzero h
  letI : Invertible A := Matrix.invertibleOfDetInvertible A
  obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_of_invertible A z
  refine ⟨∑ i : Fin m, w i • Pi.single (c i) (1 : ℝ), ?_⟩
  have hmul : L (∑ i : Fin m, w i • Pi.single (c i) (1 : ℝ)) = A.mulVec w := by
    ext r
    simp [A, minorMatrix, Matrix.mulVec, dotProduct, mul_comm]
  rw [hmul]
  exact hw

/-- Cyclic homogeneous transfer with multiplier product different from one has only the
trivial solution. -/
private def transferPrefix {k : ℕ} (mult : Fin k → ℝ) (i : ℕ) (hk : 0 < k) : ℝ :=
  ∏ t ∈ Finset.range i, mult ⟨t % k, Nat.mod_lt _ hk⟩

private theorem cyclic_transfer_prefix {k : ℕ} (mult : Fin k → ℝ) (s : Fin k → ℝ)
    (hs : ∀ j, s (cyclicNext j) = mult j * s j) (hk : 0 < k) :
    ∀ i (hi : i < k), s ⟨i, hi⟩ = transferPrefix mult i hk * s ⟨0, hk⟩ := by
  intro i
  induction i with
  | zero =>
      intro hi
      simp [transferPrefix]
  | succ i ih =>
      intro hi
      have hi' : i < k := by omega
      have hstep := hs ⟨i, hi'⟩
      have hstep' : s ⟨i + 1, hi⟩ = mult ⟨i, hi'⟩ * s ⟨i, hi'⟩ := by
        simpa [cyclicNext, Nat.mod_eq_of_lt (show i + 1 < k by omega)] using hstep
      rw [hstep', ih hi']
      simp only [transferPrefix, Finset.prod_range_succ]
      simp [Nat.mod_eq_of_lt hi']
      ring

theorem cyclic_transfer_eq_zero {k : ℕ} (mult : Fin k → ℝ) (hmult : ∏ j, mult j ≠ 1)
    (s : Fin k → ℝ) (hs : ∀ j, s (cyclicNext j) = mult j * s j) : s = 0 := by
  classical
  cases k with
  | zero =>
      simp at hmult
  | succ n =>
      have hk : 0 < n + 1 := Nat.zero_lt_succ n
      have hlast : s ⟨0, hk⟩ = mult (Fin.last n) * s (Fin.last n) := by
        simpa [cyclicNext] using hs (Fin.last n)
      have hprefix := cyclic_transfer_prefix mult s hs hk n (Nat.lt_succ_self n)
      have hprod :
          transferPrefix mult n hk * mult (Fin.last n) = ∏ j : Fin (n + 1), mult j := by
        calc
          transferPrefix mult n hk * mult (Fin.last n) =
              ∏ t ∈ Finset.range (n + 1), mult ⟨t % (n + 1), Nat.mod_lt _ hk⟩ := by
                rw [transferPrefix, Finset.prod_range_succ]
                have hidx :
                    (⟨n % (n + 1), Nat.mod_lt _ hk⟩ : Fin (n + 1)) = Fin.last n := by
                  apply Fin.ext
                  simp
                rw [hidx]
          _ = ∏ j : Fin (n + 1), mult j := by
                rw [Finset.prod_range]
                congr 1
                funext j
                simp [Nat.mod_eq_of_lt j.isLt]
      have hprefixLast : s (Fin.last n) = transferPrefix mult n hk * s ⟨0, hk⟩ := by
        have hidx : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := by
          apply Fin.ext
          rfl
        rw [hidx] at hprefix
        exact hprefix
      have hcycle : s ⟨0, hk⟩ = (∏ j : Fin (n + 1), mult j) * s ⟨0, hk⟩ := by
        calc
          s ⟨0, hk⟩ = mult (Fin.last n) * s (Fin.last n) := hlast
          _ = mult (Fin.last n) * (transferPrefix mult n hk * s ⟨0, hk⟩) := by
                rw [hprefixLast]
          _ = (transferPrefix mult n hk * mult (Fin.last n)) * s ⟨0, hk⟩ := by ring
          _ = (∏ j : Fin (n + 1), mult j) * s ⟨0, hk⟩ := by rw [hprod]
      have hs0 : s ⟨0, hk⟩ = 0 := by
        by_contra hs0
        have hzero : ((∏ j : Fin (n + 1), mult j) - 1) * s ⟨0, hk⟩ = 0 := by
          rw [sub_mul, one_mul]
          nlinarith [hcycle]
        rcases mul_eq_zero.mp hzero with hp | hp
        · exact hmult (sub_eq_zero.mp hp)
        · exact hs0 hp
      funext j
      have h := cyclic_transfer_prefix mult s hs hk j.val j.isLt
      have hidx : (⟨j.val, j.isLt⟩ : Fin (n + 1)) = j := by
        apply Fin.ext
        rfl
      rw [hidx, hs0] at h
      simpa using h

/-- Cyclic inhomogeneous transfer with multiplier product different from one is solvable. -/
theorem cyclic_transfer_surjective {k : ℕ} (mult : Fin k → ℝ) (hmult : ∏ j, mult j ≠ 1)
    (b : Fin k → ℝ) : ∃ s : Fin k → ℝ, ∀ j, s (cyclicNext j) - mult j * s j = b j := by
  classical
  let T : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun s j => s (cyclicNext j) - mult j * s j
      map_add' := by
        intro s t
        funext j
        simp
        ring
      map_smul' := by
        intro a s
        funext j
        simp
        ring }
  have hTinj : Function.Injective T := by
    intro s t hst
    have hz : T (s - t) = 0 := by
      calc
        T (s - t) = T s - T t := map_sub T s t
        _ = 0 := by rw [hst, sub_self]
    have hrec : ∀ j, (s - t) (cyclicNext j) = mult j * (s - t) j := by
      intro j
      have hj := congrFun hz j
      change (s - t) (cyclicNext j) - mult j * (s - t) j = 0 at hj
      exact sub_eq_zero.mp hj
    have hzero := cyclic_transfer_eq_zero mult hmult (s - t) hrec
    exact sub_eq_zero.mp hzero
  have hTsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective (f := T)).mp hTinj
  obtain ⟨s, hs⟩ := hTsurj b
  refine ⟨s, ?_⟩
  intro j
  exact congrFun hs j

end Hilbert16.MatchingSystems
