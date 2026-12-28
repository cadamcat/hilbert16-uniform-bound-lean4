import Mathlib.Data.Nat.Choose.Sum
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwning
/-! # Re-centering a finite Taylor polynomial

The coordinate derivatives of an analytic operation are symmetric. A colored sum of products
of sums of two kinds of factors is therefore a binomial sum of products of the two kinds, and a
finite Taylor polynomial whose increment has a scalar part is, in the remaining part, a finite
sum of the Taylor polynomials of the derivatives at the scalar increment. The identities hold in
any commutative algebra over the complex numbers.
Source: `04-calculus.tex:280–306,632–647`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Finset Hilbert16.Blueprint Hilbert16.AnalyticOperations
open Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped BigOperators Topology

/-! ## Symmetry of the coordinate derivatives -/

section Symmetry

variable {s : ℕ}

theorem coordinateJet_cons (i : Fin s) (word : List (Fin s)) (f : ComplexSpace s → ℂ)
    (w : ComplexSpace s) :
    analyticCoordinateJet (i :: word) f w =
      fderiv ℂ (analyticCoordinateJet word f) w (Pi.single i 1) := rfl

theorem coordinateJet_cons_fun (i : Fin s) (word : List (Fin s)) (f : ComplexSpace s → ℂ) :
    analyticCoordinateJet (i :: word) f =
      fun w => fderiv ℂ (analyticCoordinateJet word f) w (Pi.single i 1) := rfl

theorem coordinateJet_append (w₁ w₂ : List (Fin s)) (f : ComplexSpace s → ℂ) :
    analyticCoordinateJet (w₁ ++ w₂) f =
      analyticCoordinateJet w₁ (analyticCoordinateJet w₂ f) := by
  induction w₁ with
  | nil => rfl
  | cons i w₁ ih =>
    funext x
    simp only [List.cons_append, coordinateJet_cons, ih]

theorem analyticAt_coordinateJet {f : ComplexSpace s → ℂ} {x : ComplexSpace s}
    (hf : AnalyticAt ℂ f x) (word : List (Fin s)) :
    AnalyticAt ℂ (analyticCoordinateJet word f) x := by
  induction word generalizing x with
  | nil => exact hf
  | cons i rest ih =>
    let v : ComplexSpace s := Pi.single i 1
    let L : (ComplexSpace s →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ v
    exact (L.analyticAt _).comp (ih hf).fderiv

theorem coordinateJet_swap_at {f : ComplexSpace s → ℂ} {x : ComplexSpace s}
    (hf : AnalyticAt ℂ f x) (i j : Fin s) (word : List (Fin s)) :
    analyticCoordinateJet (i :: j :: word) f x = analyticCoordinateJet (j :: i :: word) f x := by
  have hg : AnalyticAt ℂ (analyticCoordinateJet word f) x := analyticAt_coordinateJet hf word
  have heval (a b : ComplexSpace s) :
      fderiv ℂ (fun y => fderiv ℂ (analyticCoordinateJet word f) y b) x a =
        fderiv ℂ (fderiv ℂ (analyticCoordinateJet word f)) x a b := by
    rw [fderiv_clm_apply hg.fderiv.differentiableAt (differentiableAt_const b)]
    simp
  rw [coordinateJet_cons, coordinateJet_cons, coordinateJet_cons_fun j word f,
    coordinateJet_cons_fun i word f]
  rw [heval (Pi.single i 1) (Pi.single j 1), heval (Pi.single j 1) (Pi.single i 1)]
  exact hg.contDiffAt.isSymmSndFDerivAt_of_omega (Pi.single i 1) (Pi.single j 1)

/-- Coordinate derivatives of an analytic operation do not depend on the order of the
coordinates. -/
theorem coordinateJet_perm_at {w₁ w₂ : List (Fin s)} (hp : w₁.Perm w₂)
    {f : ComplexSpace s → ℂ} {x : ComplexSpace s} (hf : AnalyticAt ℂ f x) :
    analyticCoordinateJet w₁ f x = analyticCoordinateJet w₂ f x := by
  induction hp generalizing x with
  | nil => rfl
  | cons i _ ih =>
    have hev : analyticCoordinateJet _ f =ᶠ[𝓝 x] analyticCoordinateJet _ f :=
      hf.eventually_analyticAt.mono fun _ hy => ih hy
    simp only [coordinateJet_cons, hev.fderiv_eq]
  | swap i j w =>
    exact coordinateJet_swap_at hf j i w
  | trans _ _ ih₁ ih₂ =>
    exact (ih₁ hf).trans (ih₂ hf)

end Symmetry

/-! ## A binomial identity for colored sums -/

section Binomial

variable {A : Type*} [CommSemiring A] {s : ℕ}

/-- Colored sums of products of `k` factors of the first kind and `r` of the second kind. -/
def splitColorSum (J : List (Fin s) → A) (a b : Fin s → A) (k r : ℕ) : A :=
  ∑ c₁ : Fin k → Fin s, ∑ c₂ : Fin r → Fin s,
    J (List.ofFn c₁ ++ List.ofFn c₂) * ((∏ q, a (c₁ q)) * ∏ q, b (c₂ q))

/-- Summing over the first color of a word of length `n + 1`. -/
theorem sum_fun_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (g : (Fin (n + 1) → Fin s) → M) :
    ∑ c : Fin (n + 1) → Fin s, g c = ∑ c₀ : Fin s, ∑ c : Fin n → Fin s, g (Fin.cons c₀ c) := by
  rw [← (Fin.consEquiv fun _ => Fin s).sum_comp, Fintype.sum_prod_type]
  rfl

theorem ofFn_fin_cons {n : ℕ} (c₀ : Fin s) (c : Fin n → Fin s) :
    List.ofFn (Fin.cons c₀ c : Fin (n + 1) → Fin s) = c₀ :: List.ofFn c := by
  simp [List.ofFn_succ]

theorem prod_fin_cons {n : ℕ} (a : Fin s → A) (c₀ : Fin s) (c : Fin n → Fin s) :
    ∏ q, a ((Fin.cons c₀ c : Fin (n + 1) → Fin s) q) = a c₀ * ∏ q, a (c q) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem splitColorSum_succ_left (J : List (Fin s) → A) (a b : Fin s → A) (k r : ℕ) :
    splitColorSum J a b (k + 1) r =
      ∑ c₀ : Fin s, a c₀ * splitColorSum (fun l => J (c₀ :: l)) a b k r := by
  unfold splitColorSum
  rw [sum_fun_succ]
  apply Finset.sum_congr rfl
  intro c₀ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c₁ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c₂ _
  rw [ofFn_fin_cons, prod_fin_cons a c₀ c₁, List.cons_append]
  ring

theorem splitColorSum_succ_right (J : List (Fin s) → A) (hJ : ∀ l l', l.Perm l' → J l = J l')
    (a b : Fin s → A) (k r : ℕ) :
    splitColorSum J a b k (r + 1) =
      ∑ c₀ : Fin s, b c₀ * splitColorSum (fun l => J (c₀ :: l)) a b k r := by
  unfold splitColorSum
  simp only [Finset.mul_sum]
  have hinner : ∀ c₁ : Fin k → Fin s,
      ∑ c₂ : Fin (r + 1) → Fin s, J (List.ofFn c₁ ++ List.ofFn c₂) *
          ((∏ q, a (c₁ q)) * ∏ q, b (c₂ q)) =
        ∑ c₀ : Fin s, ∑ c₂ : Fin r → Fin s, b c₀ * (J (c₀ :: (List.ofFn c₁ ++ List.ofFn c₂)) *
          ((∏ q, a (c₁ q)) * ∏ q, b (c₂ q))) := by
    intro c₁
    rw [sum_fun_succ]
    apply Finset.sum_congr rfl
    intro c₀ _
    apply Finset.sum_congr rfl
    intro c₂ _
    rw [ofFn_fin_cons, prod_fin_cons b c₀ c₂,
      hJ (List.ofFn c₁ ++ c₀ :: List.ofFn c₂) _ List.perm_middle]
    ring
  rw [Finset.sum_congr rfl fun c₁ _ => hinner c₁]
  exact Finset.sum_comm

/-- **Binomial expansion of colored sums.** For a symmetric weight of colored words,
the colored sum of products of sums is the binomial sum of the split colored sums. -/
theorem sum_colorings_add (n : ℕ) :
    ∀ (J : List (Fin s) → A), (∀ l l', l.Perm l' → J l = J l') → ∀ (a b : Fin s → A),
      ∑ col : Fin n → Fin s, J (List.ofFn col) * ∏ q, (a (col q) + b (col q)) =
        ∑ ij ∈ antidiagonal n, n.choose ij.1 • splitColorSum J a b ij.1 ij.2 := by
  induction n with
  | zero =>
    intro J _ a b
    simp [splitColorSum]
  | succ n ih =>
    intro J hJ a b
    have hJ' : ∀ c₀ : Fin s, ∀ l l' : List (Fin s), l.Perm l' →
        J (c₀ :: l) = J (c₀ :: l') := fun c₀ l l' h => hJ _ _ (h.cons c₀)
    have hL : ∑ col : Fin (n + 1) → Fin s, J (List.ofFn col) * ∏ q, (a (col q) + b (col q)) =
        ∑ c₀ : Fin s, (a c₀ + b c₀) *
          ∑ col : Fin n → Fin s, J (c₀ :: List.ofFn col) * ∏ q, (a (col q) + b (col q)) := by
      rw [sum_fun_succ]
      apply Finset.sum_congr rfl
      intro c₀ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [ofFn_fin_cons, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    have hih : ∀ c₀ : Fin s,
        ∑ col : Fin n → Fin s, J (c₀ :: List.ofFn col) * ∏ q, (a (col q) + b (col q)) =
          ∑ ij ∈ antidiagonal n,
            n.choose ij.1 • splitColorSum (fun l => J (c₀ :: l)) a b ij.1 ij.2 :=
      fun c₀ => ih (fun l => J (c₀ :: l)) (hJ' c₀) a b
    have hsymm : ∀ ij ∈ antidiagonal n, n.choose ij.2 = n.choose ij.1 := fun ij hij =>
      (Nat.choose_symm_of_eq_add (by simpa using hij : ij.1 + ij.2 = n).symm).symm
    have hR : ∑ ij ∈ antidiagonal (n + 1), (n + 1).choose ij.1 • splitColorSum J a b ij.1 ij.2 =
        ∑ ij ∈ antidiagonal n, n.choose ij.1 •
            ∑ c₀ : Fin s, b c₀ * splitColorSum (fun l => J (c₀ :: l)) a b ij.1 ij.2 +
          ∑ ij ∈ antidiagonal n, n.choose ij.1 •
            ∑ c₀ : Fin s, a c₀ * splitColorSum (fun l => J (c₀ :: l)) a b ij.1 ij.2 := by
      rw [Finset.sum_antidiagonal_choose_succ_nsmul (splitColorSum J a b) n]
      congr 1
      · apply Finset.sum_congr rfl
        intro ij _
        rw [splitColorSum_succ_right J hJ]
      · apply Finset.sum_congr rfl
        intro ij hij
        rw [hsymm ij hij, splitColorSum_succ_left]
    have hLft : ∑ c₀ : Fin s, (a c₀ + b c₀) * ∑ ij ∈ antidiagonal n,
          n.choose ij.1 • splitColorSum (fun l => J (c₀ :: l)) a b ij.1 ij.2 =
        ∑ ij ∈ antidiagonal n, n.choose ij.1 •
            ∑ c₀ : Fin s, a c₀ * splitColorSum (fun l => J (c₀ :: l)) a b ij.1 ij.2 +
          ∑ ij ∈ antidiagonal n, n.choose ij.1 •
            ∑ c₀ : Fin s, b c₀ * splitColorSum (fun l => J (c₀ :: l)) a b ij.1 ij.2 := by
      simp only [add_mul, Finset.sum_add_distrib]
      simp only [Finset.smul_sum, Finset.mul_sum, mul_smul_comm]
      congr 1 <;> exact Finset.sum_comm
    rw [hL]
    simp only [hih]
    rw [hLft, hR]
    exact add_comm _ _

end Binomial

/-! ## Re-centering the Taylor polynomial -/

section Recenter

variable {s : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The finite Taylor polynomial of the operation with an increment in an algebra. -/
def polyAlg (N : ℕ) (f : ComplexSpace s → ℂ) (y : ComplexSpace s) (V : Fin s → A) : A :=
  ∑ p ∈ range N, (1 / (p.factorial : ℂ)) •
    ∑ col : Fin p → Fin s, analyticCoordinateJet (List.ofFn col) f y • ∏ q, V (col q)

/-- Double sums over the antidiagonals below `N` are double sums over the triangle. -/
theorem sum_range_antidiagonal {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M) (N : ℕ) :
    ∑ p ∈ range N, ∑ ij ∈ antidiagonal p, F ij.1 ij.2 =
      ∑ k ∈ range N, ∑ r ∈ range (N - k), F k r := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ (fun k => ∑ r ∈ range (N + 1 - k), F k r)]
    have hlast : ∑ r ∈ range (N + 1 - N), F N r = F N 0 := by
      rw [show N + 1 - N = 1 by omega, Finset.sum_range_one]
    rw [hlast, Finset.sum_range_succ (fun k => F k (N - k)), Nat.sub_self, ← add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < N := Finset.mem_range.mp hk
    rw [show N + 1 - k = (N - k) + 1 by omega, Finset.sum_range_succ]

/-- **Re-centering.** A finite Taylor polynomial whose increment is a scalar part plus a
remaining part is the finite sum, over the coordinate derivatives in the remaining part, of the
Taylor polynomials of those derivatives at the scalar part.
Source: `04-calculus.tex:280–306,632–647`. -/
theorem polyAlg_recenter (N : ℕ) {f : ComplexSpace s → ℂ} {y : ComplexSpace s}
    (hf : AnalyticAt ℂ f y) (δ : ComplexSpace s) (V : Fin s → A) :
    polyAlg N f y (fun i => algebraMap ℂ A (δ i) + V i) =
      ∑ k ∈ range N, (1 / (k.factorial : ℂ)) •
        ∑ c₁ : Fin k → Fin s,
          algebraMap ℂ A (polynomial (N - k) (analyticCoordinateJet (List.ofFn c₁) f) y δ) *
            ∏ q, V (c₁ q) := by
  classical
  let J : List (Fin s) → A := fun l => algebraMap ℂ A (analyticCoordinateJet l f y)
  have hJ : ∀ l l', l.Perm l' → J l = J l' := fun l l' h => by
    simp only [J, coordinateJet_perm_at h hf]
  have hterm : ∀ p : ℕ, ∑ col : Fin p → Fin s, analyticCoordinateJet (List.ofFn col) f y •
      ∏ q, (algebraMap ℂ A (δ (col q)) + V (col q)) =
        ∑ ij ∈ antidiagonal p, p.choose ij.1 •
          splitColorSum J V (fun i => algebraMap ℂ A (δ i)) ij.1 ij.2 := by
    intro p
    rw [← sum_colorings_add p J hJ V (fun i => algebraMap ℂ A (δ i))]
    apply Finset.sum_congr rfl
    intro col _
    rw [Algebra.smul_def]
    congr 1
    apply Finset.prod_congr rfl
    intro q _
    rw [add_comm]
  unfold polyAlg
  simp only [hterm]
  have hcoef : ∀ i j : ℕ, 1 / ((i + j).factorial : ℂ) * ((i + j).choose i : ℂ) =
      1 / (i.factorial : ℂ) * (1 / (j.factorial : ℂ)) := by
    intro i j
    have hi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hij : ((i + j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac : ((i + j).choose i : ℂ) * (i.factorial : ℂ) * (j.factorial : ℂ) =
        ((i + j).factorial : ℂ) := by
      rw [Nat.choose_symm_add]
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
    field_simp
    linear_combination hfac
  have hstep : ∀ p ∈ range N, (1 / (p.factorial : ℂ)) •
      ∑ ij ∈ antidiagonal p, p.choose ij.1 •
        splitColorSum J V (fun i => algebraMap ℂ A (δ i)) ij.1 ij.2 =
      ∑ ij ∈ antidiagonal p, algebraMap ℂ A (1 / (ij.1.factorial : ℂ) * (1 / (ij.2.factorial : ℂ))) *
        splitColorSum J V (fun i => algebraMap ℂ A (δ i)) ij.1 ij.2 := by
    intro p _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    have hp : p = ij.1 + ij.2 := (by simpa using hij : ij.1 + ij.2 = p).symm
    subst hp
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Algebra.smul_def, hcoef]
  rw [Finset.sum_congr rfl hstep]
  rw [sum_range_antidiagonal (fun i j => algebraMap ℂ A
    (1 / (i.factorial : ℂ) * (1 / (j.factorial : ℂ))) *
      splitColorSum J V (fun i => algebraMap ℂ A (δ i)) i j) N]
  apply Finset.sum_congr rfl
  intro k _
  unfold splitColorSum polynomial
  simp only [Finset.mul_sum, Finset.smul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c₁ _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro c₂ _
  have hswap : analyticCoordinateJet (List.ofFn c₁ ++ List.ofFn c₂) f y =
      analyticCoordinateJet (List.ofFn c₂) (analyticCoordinateJet (List.ofFn c₁) f) y := by
    rw [← coordinateJet_append]
    exact coordinateJet_perm_at List.perm_append_comm hf
  simp only [J, hswap, map_mul, map_prod, Algebra.smul_def]
  ring

end Recenter

#print axioms coordinateJet_perm_at
#print axioms sum_colorings_add
#print axioms polyAlg_recenter

end Hilbert16.CleanRoom.PositiveAnalytic
