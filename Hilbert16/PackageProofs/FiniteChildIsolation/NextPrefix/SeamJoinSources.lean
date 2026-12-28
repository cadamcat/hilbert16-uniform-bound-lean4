import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamSourceBounds
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamSourceThreshold
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Thresholds
/-!
# Supported seam sources with common precision and prefactor

The source is the adjacent-value difference times the directional defect
of the cutoff on the original collar, extended by zero elsewhere. Its cost
is the same selected join cost, with lower comparison one.
Source: 03-separation.tex:270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem exists_uniform_seam_join_sources {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (L : VanishingModulus) {K β : ℝ}
    (hK : 0 < K) (hβ : 0 < β) :
    ∃ H₀ : RateThreshold m, familyGate A H₀ ∧
      ∀ H : RateThreshold m, ThresholdAbove A H H₀ →
      ∀ (i : ι) (E : PacketEvaluation C (A.test i)) (sign : Bool)
        (j : Fin m) (hj : j.val + 1 < m) (cutoff lower upper : ℂ → ℂ),
      (∀ z ∈ ((A.test i).geometry.room sign j).collar,
        H.Ready (A.test i).path z.re → ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
          logPlusNorm (fderiv ℝ cutoff z direction) ≤
            L.value z.re * (A.test i).path.joinCost j z.re) →
      (∀ z ∈ ((A.test i).geometry.room sign j).collar,
        H.Ready (A.test i).path z.re → ‖lower z - upper z‖ ≤
          K * Real.exp (-β * (A.test i).path.joinCost j z.re)) →
      ∃ Q : PacketSource E sign ⟨j.val + 1, hj⟩ H,
        Q.mechanism = .join j (show j < (⟨j.val + 1, hj⟩ : Fin m) from Nat.lt_succ_self _) ∧
        (∀ z ∈ ((A.test i).geometry.room sign j).collar,
          Q.value z = (upper z - lower z) *
            (fderiv ℝ cutoff z Complex.I - Complex.I * fderiv ℝ cutoff z 1)) ∧
        (∀ z, z ∉ ((A.test i).geometry.room sign j).collar → Q.value z = 0) ∧
        Q.cost = (fun z => (A.test i).path.joinCost j z.re) ∧
        Q.costLower = 1 ∧ Q.precision = β / 2 ∧ Q.prefactor = 2 * K := by
  classical
  obtain ⟨H₀, hgate, hsmall⟩ := exists_seam_loss_threshold A L hβ
  refine ⟨H₀, hgate, ?_⟩
  intro H hAbove i E sign j hj cutoff lower upper hloss hjoin
  let collar := ((A.test i).geometry.room sign j).collar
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
    cost := fun z => (A.test i).path.joinCost j z.re
    costLower := 1
    costLower_positive := zero_lt_one
    cost_comparison := by
      intro z hz hready hne
      change 1 * (A.test i).path.joinCost j z.re ≤ (A.test i).path.joinCost j z.re
      exact le_of_eq (one_mul _)
    cost_positive := by
      intro z hz hready hne
      have hcol : z ∈ collar := by
        by_contra hnot
        simp [sourceValue, hnot] at hne
      change 0 < (A.test i).path.scale j z.re / (A.test i).path.rate j z.re
      exact div_pos (Real.exp_pos _)
        ((A.test i).geometry.rates_positive sign j z.re hcol.1.1)
    prefactor := 2 * K
    prefactor_positive := by positivity
    precision := β / 2
    precision_positive := half_pos hβ
    estimate := by
      intro z hzdom hready
      by_cases hcol : z ∈ collar
      · have hpath : (A.test i).path.start < z.re := by
          apply (A.test i).geometry.path_start.trans_lt
          have hcommon : (A.test i).geometry.commonStart < z.re := by
            rw [← (A.test i).geometry.common_start sign j]
            exact hcol.1.1
          exact hcommon
        have hL := hsmall H hAbove i z.re hpath hready
        have hcost : 0 < (A.test i).path.joinCost j z.re := by
          change 0 < (A.test i).path.scale j z.re / (A.test i).path.rate j z.re
          exact div_pos (Real.exp_pos _)
            ((A.test i).geometry.rates_positive sign j z.re hcol.1.1)
        have hgap : ‖upper z - lower z‖ ≤
            K * Real.exp (-β * (A.test i).path.joinCost j z.re) := by
          rw [norm_sub_rev]
          exact hjoin z hcol hready
        simp only [sourceValue, if_pos hcol]
        exact seam_defect_decay hK.le hcost.le hL
          (hloss z hcol hready Complex.I (by simp))
          (hloss z hcol hready 1 (by simp)) hgap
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

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
