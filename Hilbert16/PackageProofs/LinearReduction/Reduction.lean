import Hilbert16.PackageProofs.LinearReduction.Coordinates
import Hilbert16.PackageProofs.LinearReduction.Directions
/-!
# Finite reduction into scales and ordinary residuals

Successive limiting directions provide exact coordinates on a selected
subsequence. Each step drops the dimension of the complementary space.
-/

noncomputable section

namespace Hilbert16.PackageProofs.LinearReduction

open Set Filter
open scoped Topology

/-- Exact linear coordinates, ordered positive scales and convergent residuals.
Source: 02-flags.tex:109–118. -/
structure ReductionData {r : ℕ} (input : ℕ → Coordinates r) where
  scaleCount : ℕ
  ordinaryCount : ℕ
  coordinateChange : Coordinates r ≃L[ℝ] Coordinates (scaleCount + ordinaryCount)
  scale : ℕ → Coordinates scaleCount
  positive : ∀ q i, 0 < scale q i
  diverges : ∀ i, Tendsto (fun q => scale q i) atTop atTop
  hierarchy : ∀ i j, i < j →
    Tendsto (fun q => scale q j / scale q i) atTop (𝓝 0)
  ordinary : ℕ → Coordinates ordinaryCount
  ordinaryLimit : Coordinates ordinaryCount
  ordinary_converges : Tendsto ordinary atTop (𝓝 ordinaryLimit)
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  exact_coordinates : ∀ q, coordinateChange (input (subsequence q)) =
    Fin.append (scale q) (ordinary q)

/-- If the selected inputs converge, all inputs are ordinary coordinates. -/
theorem reduction_of_converges {r : ℕ} (input : ℕ → Coordinates r)
    (v : Coordinates r) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hv : Tendsto (input ∘ φ) atTop (𝓝 v)) : Nonempty (ReductionData input) := by
  refine ⟨{
    scaleCount := 0
    ordinaryCount := r
    coordinateChange := spaceCongr ((Nat.zero_add r).symm)
    scale := fun _ => Fin.elim0
    positive := by intro q i; exact i.elim0
    diverges := by intro i; exact i.elim0
    hierarchy := by intro i; exact i.elim0
    ordinary := input ∘ φ
    ordinaryLimit := v
    ordinary_converges := hv
    subsequence := φ
    strictMono := hφ
    exact_coordinates := ?_ }⟩
  intro q
  ext i
  simp only [spaceCongr_apply, Fin.elim0_append, Function.comp_def]

/-- A negligible residual decomposition can be placed after its divergent
leading coordinate using one fixed invertible coordinate change. -/
theorem reduction_prepend {r : ℕ} (input : ℕ → Coordinates (r + 1))
    (e : Coordinates (r + 1) ≃L[ℝ] Coordinates (r + 1))
    (D : ReductionData (fun q => Fin.tail (e (input q))))
    (hdiv : Tendsto (fun q => e (input q) 0) atTop atTop)
    (hsmall : Tendsto (fun q => (e (input q) 0)⁻¹ • Fin.tail (e (input q)))
      atTop (𝓝 (0 : Coordinates r))) : Nonempty (ReductionData input) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hdiv.comp D.strictMono.tendsto_atTop).eventually_gt_atTop 0)
  have hshift : Tendsto (fun q : ℕ => q + N) atTop atTop := tendsto_add_atTop_nat N
  let scales : ℕ → Coordinates (D.scaleCount + 1) := fun q =>
    Fin.cons (e (input (D.subsequence (q + N))) 0) (D.scale (q + N))
  have hpositive : ∀ q i, 0 < scales q i := by
    intro q i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hN (q + N) (by omega)
    · exact D.positive (q + N) j
  have hdiverges : ∀ i, Tendsto (fun q => scales q i) atTop atTop := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hdiv.comp (D.strictMono.tendsto_atTop.comp hshift)
    · exact (D.diverges j).comp hshift
  have htrans : Tendsto (fun q => D.coordinateChange
      ((e (input (D.subsequence q)) 0)⁻¹ • Fin.tail (e (input (D.subsequence q)))))
      atTop (𝓝 (0 : Coordinates (D.scaleCount + D.ordinaryCount))) := by
    simpa only [map_zero, Function.comp_def] using
      (D.coordinateChange.continuous.tendsto 0).comp
        (hsmall.comp D.strictMono.tendsto_atTop)
  have hratio : ∀ j, Tendsto (fun q => D.scale q j /
      e (input (D.subsequence q)) 0) atTop (𝓝 0) := by
    intro j
    have h := (tendsto_pi_nhds.mp htrans) (Fin.castAdd D.ordinaryCount j)
    simpa only [map_smul, D.exact_coordinates, Pi.smul_apply, smul_eq_mul,
      Fin.append_left, Pi.zero_apply, div_eq_mul_inv, mul_comm] using h
  have hhierarchy : ∀ i j, i < j →
      Tendsto (fun q => scales q j / scales q i) atTop (𝓝 0) := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j => simpa only [scales, Fin.cons_zero, Fin.cons_succ, Function.comp_def] using
          (hratio j).comp hshift
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
      | succ j => simpa only [scales, Fin.cons_succ, Function.comp_def] using
          (D.hierarchy i j (Fin.succ_lt_succ_iff.mp hij)).comp hshift
  refine ⟨{
    scaleCount := D.scaleCount + 1
    ordinaryCount := D.ordinaryCount
    coordinateChange := (e.trans (prependEquiv D.coordinateChange)).trans
      (spaceCongr (Nat.add_right_comm D.scaleCount D.ordinaryCount 1))
    scale := scales
    positive := hpositive
    diverges := hdiverges
    hierarchy := hhierarchy
    ordinary := fun q => D.ordinary (q + N)
    ordinaryLimit := D.ordinaryLimit
    ordinary_converges := D.ordinary_converges.comp hshift
    subsequence := fun q => D.subsequence (q + N)
    strictMono := D.strictMono.comp (fun a b h => Nat.add_lt_add_right h N)
    exact_coordinates := ?_ }⟩
  intro q
  simp only [ContinuousLinearEquiv.trans_apply, prependEquiv_apply,
    D.exact_coordinates, scales, Fin.append_cons]
  rfl

/-- Compose the exact subsequence map of a linear reduction with an earlier
subsequence selection. -/
theorem reduction_subsequence {r : ℕ} (input : ℕ → Coordinates r)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (D : ReductionData (input ∘ φ)) :
    Nonempty (ReductionData input) := by
  exact ⟨{
    scaleCount := D.scaleCount
    ordinaryCount := D.ordinaryCount
    coordinateChange := D.coordinateChange
    scale := D.scale
    positive := D.positive
    diverges := D.diverges
    hierarchy := D.hierarchy
    ordinary := D.ordinary
    ordinaryLimit := D.ordinaryLimit
    ordinary_converges := D.ordinary_converges
    subsequence := φ ∘ D.subsequence
    strictMono := hφ.comp D.strictMono
    exact_coordinates := D.exact_coordinates }⟩

/-- Finite-dimensional elimination terminates by dropping one complementary
dimension at each unbounded limiting direction. -/
theorem linear_reduction {r : ℕ} (input : ℕ → Coordinates r) :
    Nonempty (ReductionData input) := by
  classical
  induction r with
  | zero =>
    exact reduction_of_converges input 0 id strictMono_id
      (tendsto_pi_nhds.mpr fun i => i.elim0)
  | succ r ih =>
    rcases convergent_or_direction input with hbounded | hescapes
    · obtain ⟨v, φ, hφ, hv⟩ := hbounded
      exact reduction_of_converges input v φ hφ hv
    · obtain ⟨v, φ, hφ, hunit, hnorm, hv⟩ := hescapes
      have hvne : v ≠ 0 := by
        intro h
        simpa [h] using hunit
      obtain ⟨p, hp⟩ := Function.ne_iff.mp hvne
      let e := directionEquiv v p hp
      obtain ⟨hdiv, hsmall⟩ := direction_split (input ∘ φ) v p hp hnorm hv
      obtain ⟨D⟩ := ih (fun q => Fin.tail (e (input (φ q))))
      obtain ⟨E⟩ := reduction_prepend (input ∘ φ) e D hdiv hsmall
      exact reduction_subsequence input φ hφ E

end Hilbert16.PackageProofs.LinearReduction
