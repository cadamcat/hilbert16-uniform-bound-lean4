import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Buffered
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Propagation
/-!
# Compatibility of band determinations with common backgrounds

If the backgrounds of consecutive band determinations agree to order
`t^(J+1)` on the signed vertical lines, with `J ≥ 2`, then far along the path
the determinations are compatible in the sense required for nesting.
-/

noncomputable section

namespace Hilbert16.PackageProofs.UniformContours

open Hilbert16.PackageProofs.RetainedContours
open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin : ℝ}

/-- The row bounds of the triangular system at one real part. -/
def RowBounds (F : FlagSignature m k) (P : FreePath F) (A : ℝ) (u : ℝ) : Prop :=
  ∀ i, i ∉ Set.range F.freeNode → ∀ l, F.coefficient i l ≠ 0 →
    Real.exp (P.referenceLog l u + 1) * (∑ l', |F.coefficient i l'|) ≤ A * P.referenceLog i u ∧
      4 * A * wt (P.referenceLog l u) ≤ Real.sqrt (P.referenceLog i u)

theorem pow_div_le {f : ℝ} (hf : 1 ≤ f) {n : ℕ} (hn : 1 ≤ n) : 1 / f ^ n ≤ 1 / f := by
  apply one_div_le_one_div_of_le (by linarith)
  calc f = f ^ 1 := (pow_one f).symm
    _ ≤ f ^ n := pow_le_pow_right₀ hf hn

/-- Compatibility from close backgrounds. -/
theorem compat_of_backgrounds (hw : 4 ≤ width) {S0 : ℝ} {J : ℕ} (hJ : 2 ≤ J) {β0 A : ℝ}
    (hβ0 : 0 ≤ β0) (hA : 0 ≤ A)
    (hreg : ∀ u, S0 < u → Regime H C Pw w εmin u)
    (hrow : ∀ u, S0 < u → RowBounds F P A u)
    (hnum : ∀ u, S0 < u → ∀ i : Fin m,
      8 * β0 * 4 ^ (J + 1) * Real.sqrt (P.referenceLog i u) ≤ P.referenceLog i u)
    (hbg : ∀ (σ : Bool) (j : Fin m) (h : j.val + 1 < m) (u : ℝ), S0 < u → ∀ t, 0 ≤ t →
      t ≤ 2 / P.rate j u → ∀ i, j.val + 1 ≤ i.val → i ∉ Set.range F.freeNode →
      ‖(D σ ⟨j.val + 1, h⟩).background (atHeight σ u t) i -
        (D σ j).background (atHeight σ u t) i‖ ≤ β0 * t ^ (J + 1)) :
    BandCompatible H S0 := by
  intro σ j h u hu t ht0 ht2
  set j' : Fin m := ⟨j.val + 1, h⟩ with hj'
  have hjj' : j < j' := by simp [hj', Fin.lt_def]
  have hR := hreg u hu
  have hΛj := hR.rate_pos' j
  have hta : |t| ≤ 2 / P.rate j u := by rw [abs_of_nonneg ht0]; exact ht2
  have hr := in_range hR hw hta
  have hzj : atHeight σ u t ∈ (D σ j).domain := mem_det H σ j hR.start_lt hr
  -- the point is also in the range of band `j'`
  have hΛ' : P.rate j' u < P.rate j u := hR.rate_lt hjj'
  have hΛ'0 := hR.rate_pos' j'
  have hta' : |t| ≤ 2 / P.rate j' u :=
    hta.trans (div_le_div_of_nonneg_left (by norm_num) hΛ'0 hΛ'.le)
  have hr' := in_range hR hw hta'
  have hzj' : atHeight σ u t ∈ (D σ j').domain := mem_det H σ j' hR.start_lt hr'
  set z := atHeight σ u t with hz
  have he := hR.err
  -- the bound at the node `j'`
  have hf : ∀ i, 1 ≤ P.referenceLog i u := fun i => by have := hR.f_ge i; linarith
  have ht4 : t ≤ 4 / P.referenceLog j u := by
    have h1 := hR.rate_lower j
    have hf0 : 0 < P.referenceLog j u := by linarith [hf j]
    calc t ≤ 2 / P.rate j u := ht2
      _ ≤ 2 / (P.referenceLog j u / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
      _ = 4 / P.referenceLog j u := by field_simp; norm_num
  -- the smallness of `β0 t^(J+1) wt(f_i)` for later nodes
  have hsmall_gen : ∀ i, j ≤ i → 2 * (β0 * t ^ (J + 1)) * wt (P.referenceLog i u) ≤
      1 / 4 * t := by
    intro i hji
    have hfi := hf i
    have hfj := hf j
    have hfij : P.referenceLog i u ≤ P.referenceLog j u := hR.ref_le hji
    have hn := hnum u hu j
    have hsq : Real.sqrt (P.referenceLog i u) ≤ Real.sqrt (P.referenceLog j u) :=
      Real.sqrt_le_sqrt hfij
    have hwt : wt (P.referenceLog i u) ≤ P.referenceLog j u * Real.sqrt (P.referenceLog j u) :=
      mul_le_mul hfij hsq (Real.sqrt_nonneg _) (by linarith)
    have htJ : t ^ (J + 1) ≤ t * (4 / P.referenceLog j u) ^ J := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht4 J) ht0
    set fj := P.referenceLog j u
    have hfj0 : 0 < fj := by linarith
    -- `(4/fj)^J · fj √fj ≤ 4^J √fj / fj`
    have hJ' : (4 / fj) ^ J * (fj * Real.sqrt fj) ≤ 4 ^ (J + 1) * Real.sqrt fj / fj := by
      rw [div_pow]
      have h1 : fj * fj ≤ fj ^ J := by
        calc fj * fj = fj ^ 2 := by ring
          _ ≤ fj ^ J := pow_le_pow_right₀ hfj hJ
      have hsj := Real.sqrt_nonneg fj
      have hpJ : 0 < fj ^ J := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hpJ hfj0]
      have : (4 : ℝ) ^ J * (fj * Real.sqrt fj) * fj ≤ 4 ^ J * Real.sqrt fj * fj ^ J := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (4 : ℝ) ^ J * Real.sqrt fj by positivity)
        nlinarith
      have h4 : (4 : ℝ) ^ J * Real.sqrt fj * fj ^ J ≤ 4 ^ (J + 1) * Real.sqrt fj * fj ^ J := by
        apply mul_le_mul_of_nonneg_right _ hpJ.le
        apply mul_le_mul_of_nonneg_right _ hsj
        rw [pow_succ]; nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) J]
      linarith
    have hn' : 2 * β0 * (4 ^ (J + 1) * Real.sqrt fj / fj) ≤ 1 / 4 := by
      rw [show 2 * β0 * (4 ^ (J + 1) * Real.sqrt fj / fj) =
        (8 * β0 * 4 ^ (J + 1) * Real.sqrt fj) / fj / 4 by ring]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [div_le_one hfj0]; exact hn
    calc 2 * (β0 * t ^ (J + 1)) * wt (P.referenceLog i u)
        ≤ 2 * (β0 * (t * (4 / fj) ^ J)) * (fj * Real.sqrt fj) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htJ hβ0)
            (by norm_num)) hwt (wt_nonneg (by linarith)) (by positivity)
      _ = t * (2 * β0 * ((4 / fj) ^ J * (fj * Real.sqrt fj))) := by ring
      _ ≤ t * (2 * β0 * (4 ^ (J + 1) * Real.sqrt fj / fj)) := by
          apply mul_le_mul_of_nonneg_left _ ht0
          exact mul_le_mul_of_nonneg_left hJ' (by positivity)
      _ ≤ t * (1 / 4) := mul_le_mul_of_nonneg_left hn' ht0
      _ = 1 / 4 * t := by ring
  have ht1 : t ≤ 1 := by
    have := hR.f_ge j
    have : 4 / P.referenceLog j u ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  -- propagation through the triangular system
  have hprop := triangular_propagation F.coefficient F.triangular
    (fun i => i ∈ Set.range F.freeNode)
    (fun i => (D σ j').logarithm i z) (fun i => (D σ j).logarithm i z)
    (fun i => (D σ j').background z i) (fun i => (D σ j).background z i)
    (fun i => P.referenceLog i u) j' (β0 * t ^ (J + 1)) A
    (by
      intro i _ hfr
      obtain ⟨l, rfl⟩ := hfr
      show (D σ j').logarithm (F.freeNode l) z = (D σ j).logarithm (F.freeNode l) z
      rw [(D σ j').free_identity z hzj' l, (D σ j).free_identity z hzj l])
    (by
      intro i _ hfr
      exact ⟨(D σ j').dependency_identity z hzj' i hfr, (D σ j).dependency_identity z hzj i hfr⟩)
    (by
      intro i hi hfr
      exact hbg σ j h u hu t ht0 ht2 i (by simpa [hj', Fin.le_def] using hi) hfr)
    (by
      intro i hi
      have hji : j ≤ i := le_trans hjj'.le hi
      have h1 := rl_close H σ hji hR.start_lt hr
      have h2 := (abs_le.1 h1).2
      show ((D σ j).logarithm i (atHeight σ u t)).re ≤ P.referenceLog i u + 1
      have : rl (D σ j) σ i u t = ((D σ j).logarithm i (atHeight σ u t)).re := rfl
      linarith)
    (by
      intro i _ hfr l hl
      exact hrow u hu i hfr l hl)
    hf (mul_nonneg hβ0 (pow_nonneg ht0 _)) hA
    (by
      intro i hi
      have := hsmall_gen i (le_trans hjj'.le hi)
      linarith)
  have hd := hprop j' le_rfl
  have hfin := hsmall_gen j' hjj'.le
  -- conclude for the signed phase
  have hgap : 5 ≤ P.rate j u - P.rate j' u := by
    have := hR.gap_rate_lower hjj'; have := hR.gap_ge hjj'; linarith
  have hth : th (D σ j') σ j' u t - th (D σ j) σ j' u t ≤
      ‖(D σ j').logarithm j' z - (D σ j).logarithm j' z‖ := by
    have : th (D σ j') σ j' u t - th (D σ j) σ j' u t =
        lateralSign σ * ((D σ j').logarithm j' z - (D σ j).logarithm j' z).im := by
      simp only [th, lg, Complex.sub_im]; ring
    rw [this]
    calc lateralSign σ * ((D σ j').logarithm j' z - (D σ j).logarithm j' z).im
        ≤ |lateralSign σ * ((D σ j').logarithm j' z - (D σ j).logarithm j' z).im| := le_abs_self _
      _ = |((D σ j').logarithm j' z - (D σ j).logarithm j' z).im| := by
          rw [abs_mul, abs_lateralSign, one_mul]
      _ ≤ _ := Complex.abs_im_le_norm _
  have : t * 1 ≤ t * (P.rate j u - P.rate j' u) := mul_le_mul_of_nonneg_left (by linarith) ht0
  linarith

end Hilbert16.PackageProofs.UniformContours
