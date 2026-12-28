import Mathlib.Algebra.BigOperators.Field
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.LinearReduction.Coordinates
import Hilbert16.PackageProofs.LinearReduction.Directions
/-!
# Scalar elimination against an ordered scale family

One extra real sequence contributes at most one new divergent residual.
Every original scale retains its exact selected values.
-/

noncomputable section

namespace Hilbert16.PackageProofs.InsertLogarithm

open Hilbert16.Blueprint Hilbert16.PackageProofs.LinearReduction Set Filter
open scoped Topology

/-- A real sequence has a convergent subsequence or, after division by a
fixed nonzero real number, a positive divergent subsequence. -/
theorem scalar_subsequence (f : ℕ → ℝ) :
    (∃ (φ : ℕ → ℕ) (L : ℝ), StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 L)) ∨
    (∃ (φ : ℕ → ℕ) (c : ℝ), StrictMono φ ∧ c ≠ 0 ∧
      (∀ q, 0 < f (φ q) / c) ∧ Tendsto (fun q => f (φ q) / c) atTop atTop) := by
  rcases convergent_or_direction (fun q (_ : Fin 1) => f q) with h | h
  · obtain ⟨v, φ, hφ, hv⟩ := h
    exact Or.inl ⟨φ, v 0, hφ, (tendsto_pi_nhds.mp hv) 0⟩
  · obtain ⟨v, φ, hφ, hunit, hnorm, hv⟩ := h
    have hp : v 0 ≠ 0 := by
      intro hp
      have hvzero : v = 0 := by ext i; have hi : i = 0 := Subsingleton.elim _ _; simp [hi, hp]
      simpa [hvzero] using hunit
    have hdiv := (direction_split (fun q (_ : Fin 1) => f (φ q)) v 0 hp hnorm hv).1
    simp only [directionEquiv_apply, Fin.cons_zero] at hdiv
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiv.eventually_gt_atTop 0)
    exact Or.inr ⟨fun q => φ (q + N), v 0,
      hφ.comp (fun a b h => Nat.add_lt_add_right h N), hp,
      fun q => hN (q + N) (by omega), hdiv.comp (tendsto_add_atTop_nat N)⟩

/-- A scalar expansion adds either a convergent ordinary residual or one
positive divergent scale inserted at a specified cut. -/
structure ScalarExpansion {m : ℕ} (scale : ℕ → Space m) (f : ℕ → ℝ) where
  coefficient : Space m
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  residual : ℕ → ℝ
  multiplier : ℝ
  multiplier_ne_zero : multiplier ≠ 0
  exact_value : ∀ q, f (subsequence q) =
    (∑ i, coefficient i * scale (subsequence q) i) + multiplier * residual q
  residual_kind : (∃ L : ℝ, Tendsto residual atTop (𝓝 L)) ∨
    ((∀ q, 0 < residual q) ∧ Tendsto residual atTop atTop ∧
      ∃ cut : ℕ, cut ≤ m ∧
        (∀ i : Fin m, i.val < cut → Tendsto
          (fun q => residual q / scale (subsequence q) i) atTop (𝓝 0)) ∧
        (∀ i : Fin m, cut ≤ i.val → Tendsto
          (fun q => scale (subsequence q) i / residual q) atTop (𝓝 0)))

/-- A convergent scalar sequence requires only a bounded residual. -/
def ScalarExpansion.ofConverges {m : ℕ} (scale : ℕ → Space m) (f : ℕ → ℝ)
    (φ : ℕ → ℕ) (L : ℝ) (hφ : StrictMono φ) (hL : Tendsto (f ∘ φ) atTop (𝓝 L)) :
    ScalarExpansion scale f where
  coefficient := 0
  subsequence := φ
  strictMono := hφ
  residual := f ∘ φ
  multiplier := 1
  multiplier_ne_zero := one_ne_zero
  exact_value := by intro q; simp
  residual_kind := Or.inl ⟨L, hL⟩

/-- Compose an expansion with an earlier subsequence selection. -/
def ScalarExpansion.comp {m : ℕ} (scale : ℕ → Space m) (f : ℕ → ℝ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (E : ScalarExpansion (scale ∘ φ) (f ∘ φ)) : ScalarExpansion scale f where
  coefficient := E.coefficient
  subsequence := φ ∘ E.subsequence
  strictMono := hφ.comp E.strictMono
  residual := E.residual
  multiplier := E.multiplier
  multiplier_ne_zero := E.multiplier_ne_zero
  exact_value := E.exact_value
  residual_kind := E.residual_kind

/-- A scalar already larger than all old scales is its own new residual. -/
def ScalarExpansion.ofDominates {m : ℕ} (scale : ℕ → Space m) (f : ℕ → ℝ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (c : ℝ) (hc : c ≠ 0)
    (hpositive : ∀ q, 0 < f (φ q) / c)
    (hdiv : Tendsto (fun q => f (φ q) / c) atTop atTop)
    (hsmaller : ∀ i, Tendsto (fun q => scale (φ q) i / (f (φ q) / c))
      atTop (𝓝 0)) : ScalarExpansion scale f where
  coefficient := 0
  subsequence := φ
  strictMono := hφ
  residual := fun q => f (φ q) / c
  multiplier := c
  multiplier_ne_zero := hc
  exact_value := by
    intro q
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    field_simp
  residual_kind := Or.inr ⟨hpositive, hdiv, 0, Nat.zero_le _,
    by intro i hi; omega, fun i _ => hsmaller i⟩

/-- Subtracting the limiting multiple of the first old scale leaves a
residual smaller than that scale, even after elimination against the tail. -/
def ScalarExpansion.prepend {m : ℕ} (scale : ℕ → Space (m + 1)) (f : ℕ → ℝ)
    (hpositive : ∀ q i, 0 < scale q i)
    (hhierarchy : ∀ i j, i < j → Tendsto (fun q => scale q j / scale q i) atTop (𝓝 0))
    (c : ℝ) (hc : Tendsto (fun q => f q / scale q 0) atTop (𝓝 c))
    (D : ScalarExpansion (fun q => Fin.tail (scale q))
      (fun q => f q - c * scale q 0)) : ScalarExpansion scale f := by
  have hr : Tendsto (fun q => (f q - c * scale q 0) / scale q 0) atTop (𝓝 0) := by
    have h := hc.sub_const c
    simpa only [sub_self, sub_div, mul_div_cancel_right₀ _ (ne_of_gt (hpositive _ _))] using h
  have hterm : ∀ i : Fin m, Tendsto
      (fun q => D.coefficient i * scale (D.subsequence q) i.succ / scale (D.subsequence q) 0)
      atTop (𝓝 0) := by
    intro i
    simpa only [Function.comp_def, mul_zero, mul_div_assoc] using
      ((hhierarchy 0 i.succ (Fin.succ_pos i)).comp D.strictMono.tendsto_atTop).const_mul
        (D.coefficient i)
  have hsum : Tendsto (fun q =>
      (∑ i : Fin m, D.coefficient i * scale (D.subsequence q) i.succ) /
        scale (D.subsequence q) 0) atTop (𝓝 0) := by
    simpa only [Finset.sum_div, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hterm i)
  have hresidual : Tendsto
      (fun q => D.residual q / scale (D.subsequence q) 0) atTop (𝓝 0) := by
    have h : Tendsto (fun q =>
        (((f (D.subsequence q) - c * scale (D.subsequence q) 0) /
          scale (D.subsequence q) 0) -
        (∑ i : Fin m, D.coefficient i * scale (D.subsequence q) i.succ) /
          scale (D.subsequence q) 0) / D.multiplier) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_zero, zero_div] using
        ((hr.comp D.strictMono.tendsto_atTop).sub hsum).div_const D.multiplier
    apply h.congr' (Eventually.of_forall fun q => ?_)
    have he := D.exact_value q
    dsimp only [Fin.tail] at he
    rw [he]
    field_simp [D.multiplier_ne_zero, ne_of_gt (hpositive (D.subsequence q) 0)]
    <;> ring
  refine {
    coefficient := Fin.cons c D.coefficient
    subsequence := D.subsequence
    strictMono := D.strictMono
    residual := D.residual
    multiplier := D.multiplier
    multiplier_ne_zero := D.multiplier_ne_zero
    exact_value := ?_
    residual_kind := ?_ }
  · intro q
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have h := D.exact_value q
    dsimp only [Fin.tail] at h
    linarith
  · rcases D.residual_kind with hb | ⟨hp, hd, cut, hcut, hbefore, hafter⟩
    · exact Or.inl hb
    · right
      refine ⟨hp, hd, cut + 1, Nat.succ_le_succ hcut, ?_, ?_⟩
      · intro i hi
        cases i using Fin.cases with
        | zero => exact hresidual
        | succ i => exact hbefore i (by simpa using hi)
      · intro i hi
        cases i using Fin.cases with
        | zero => simp only [Fin.val_zero] at hi; omega
        | succ i => exact hafter i (by simpa using hi)

/-- If the scalar divided by the largest scale escapes, it supplies a new
scale larger than the whole old family. -/
def ScalarExpansion.ofEscapingRatio {m : ℕ} (scale : ℕ → Space (m + 1)) (f : ℕ → ℝ)
    (hpositive : ∀ q i, 0 < scale q i)
    (hdiverges : ∀ i, Tendsto (fun q => scale q i) atTop atTop)
    (hhierarchy : ∀ i j, i < j → Tendsto (fun q => scale q j / scale q i) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (c : ℝ) (hc : c ≠ 0)
    (hp : ∀ q, 0 < (f (φ q) / scale (φ q) 0) / c)
    (hd : Tendsto (fun q => (f (φ q) / scale (φ q) 0) / c) atTop atTop) :
    ScalarExpansion scale f := by
  have hform : ∀ q, f (φ q) / c =
      ((f (φ q) / scale (φ q) 0) / c) * scale (φ q) 0 := by
    intro q
    field_simp [hc, ne_of_gt (hpositive (φ q) 0)]
  have hlarge : Tendsto (fun q => f (φ q) / c) atTop atTop := by
    have h := hd.atTop_mul_atTop₀ ((hdiverges 0).comp hφ.tendsto_atTop)
    simpa only [Function.comp_def, ← hform] using h
  have hzero : Tendsto (fun q => scale (φ q) 0 / (f (φ q) / c)) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp hd).congr' (Eventually.of_forall fun q => ?_)
    dsimp only [Function.comp_def]
    rw [hform]
    have hnz := ne_of_gt (hp q)
    field_simp [hnz, ne_of_gt (hpositive (φ q) 0)]
  apply ScalarExpansion.ofDominates scale f φ hφ c hc
    (fun q => by rw [hform]; exact mul_pos (hp q) (hpositive (φ q) 0)) hlarge
  intro i
  refine Fin.cases hzero (fun j => ?_) i
  have h := ((hhierarchy 0 j.succ (Fin.succ_pos j)).comp hφ.tendsto_atTop).mul hzero
  have heq : (fun q => (scale (φ q) j.succ / scale (φ q) 0) *
      (scale (φ q) 0 / (f (φ q) / c))) =
      (fun q => scale (φ q) j.succ / (f (φ q) / c)) := by
    funext q
    field_simp [ne_of_gt (hpositive (φ q) 0)]
  simpa only [Function.comp_def, heq, mul_zero] using h

/-- Eliminate a scalar against a finite ordered divergent scale family,
retaining every old scale and adding at most one residual. -/
theorem scalar_elimination {m : ℕ} (scale : ℕ → Space m) (f : ℕ → ℝ)
    (hpositive : ∀ q i, 0 < scale q i)
    (hdiverges : ∀ i, Tendsto (fun q => scale q i) atTop atTop)
    (hhierarchy : ∀ i j, i < j → Tendsto (fun q => scale q j / scale q i) atTop (𝓝 0)) :
    Nonempty (ScalarExpansion scale f) := by
  induction m generalizing f with
  | zero =>
    rcases scalar_subsequence f with hb | hd
    · obtain ⟨φ, L, hφ, hL⟩ := hb
      exact ⟨ScalarExpansion.ofConverges scale f φ L hφ hL⟩
    · obtain ⟨φ, c, hφ, hc, hp, hd⟩ := hd
      exact ⟨ScalarExpansion.ofDominates scale f φ hφ c hc hp hd (fun i => i.elim0)⟩
  | succ m ih =>
    rcases scalar_subsequence (fun q => f q / scale q 0) with hb | hd
    · obtain ⟨φ, c, hφ, hc⟩ := hb
      obtain ⟨D⟩ := ih
        (fun q => Fin.tail (scale (φ q))) (fun q => f (φ q) - c * scale (φ q) 0)
        (fun q i => hpositive (φ q) i.succ)
        (fun i => (hdiverges i.succ).comp hφ.tendsto_atTop)
        (fun i j hij => (hhierarchy i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)).comp
          hφ.tendsto_atTop)
      exact ⟨(ScalarExpansion.prepend (scale ∘ φ) (f ∘ φ)
        (fun q i => hpositive (φ q) i)
        (fun i j hij => (hhierarchy i j hij).comp hφ.tendsto_atTop) c hc D).comp
          scale f φ hφ⟩
    · obtain ⟨φ, c, hφ, hc, hp, hd⟩ := hd
      exact ⟨ScalarExpansion.ofEscapingRatio scale f hpositive hdiverges hhierarchy
        φ hφ c hc hp hd⟩


end Hilbert16.PackageProofs.InsertLogarithm
