import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.JoinSourceDecay
/-!
# The actual supported source of one seam

Extend the adjacent-value difference times the actual cutoff defect by
zero outside its original collar. Its own cost is the original join cost,
with lower comparison one, common prefactor and retained positive precision.
Source: 03-separation.tex:270–294,379–411,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The exact seam source on the original collar, with its actual value,
cost and common positive quantitative metadata. -/
theorem leaf_supported_join_source (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (H : RateThreshold m)
    (cutoff lower upper : ℂ → ℂ) (K β : ℝ) (hK : 0 < K) (hβ : 0 < β)
    (hpaid : ∀ z ∈ (T.geometry.room sign j).collar, H.Ready T.path z.re →
      ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
      logPlusNorm (fderiv ℝ cutoff z direction) ≤ (β / 2) * T.path.joinCost j z.re)
    (hjoin : ∀ z ∈ (T.geometry.room sign j).collar, H.Ready T.path z.re →
      ‖lower z - upper z‖ ≤ K * Real.exp (-β * T.path.joinCost j z.re)) :
    ∃ Q : PacketSource E sign ⟨j.val + 1, hj⟩ H,
      Q.mechanism = .join j (show j < (⟨j.val + 1, hj⟩ : Fin m) from Nat.lt_succ_self _) ∧
      (∀ z ∈ (T.geometry.room sign j).collar, Q.value z = (upper z - lower z) *
        (fderiv ℝ cutoff z Complex.I - Complex.I * fderiv ℝ cutoff z 1)) ∧
      (∀ z, z ∉ (T.geometry.room sign j).collar → Q.value z = 0) ∧
      Q.cost = (fun z => T.path.joinCost j z.re) ∧
      Q.costLower = 1 ∧ Q.precision = β / 2 ∧ Q.prefactor = 2 * K := by
  classical
  let collar := (T.geometry.room sign j).collar
  let sourceValue : ℂ → ℂ := fun z => if z ∈ collar then (upper z - lower z) *
    (fderiv ℝ cutoff z Complex.I - Complex.I * fderiv ℝ cutoff z 1) else 0
  let source : PacketSource E sign ⟨j.val + 1, hj⟩ H := {
    mechanism := .join j (Nat.lt_succ_self _)
    value := sourceValue
    support := by
      intro z hz
      change sourceValue z ≠ 0 at hz
      change z ∈ collar
      by_contra hnot
      simp [sourceValue, hnot] at hz
    cost := fun z => T.path.joinCost j z.re
    costLower := 1
    costLower_positive := zero_lt_one
    cost_comparison := by
      intro z hz hready hne
      exact le_of_eq (one_mul _)
    cost_positive := by
      intro z hz hready hne
      have hcol : z ∈ collar := by
        by_contra hnot
        simp [sourceValue, hnot] at hne
      exact div_pos (Real.exp_pos _) (T.geometry.rates_positive sign j z.re hcol.1.1)
    prefactor := 2 * K
    prefactor_positive := by positivity
    precision := β / 2
    precision_positive := half_pos hβ
    estimate := by
      intro z hzdom hready
      by_cases hcol : z ∈ collar
      · have hgap : ‖upper z - lower z‖ ≤ K * Real.exp (-β * T.path.joinCost j z.re) := by
          rw [norm_sub_rev]
          exact hjoin z hcol hready
        simp only [sourceValue, if_pos hcol]
        exact leaf_join_defect_decay hK.le (le_refl _)
          (hpaid z hcol hready Complex.I (by simp))
          (hpaid z hcol hready 1 (by simp)) hgap
      · simp [sourceValue, hcol]
        positivity
  }
  refine ⟨source, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro z hz
    change sourceValue z = _
    simp [sourceValue, collar, hz]
  · intro z hz
    change sourceValue z = 0
    simp [sourceValue, collar, hz]

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
