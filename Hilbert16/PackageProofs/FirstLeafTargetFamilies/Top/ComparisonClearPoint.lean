import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonClearCenters
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonClearGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonClearSides
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsPhases
/-!
# Pointwise clearance between two good collars

Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Clear
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : FreePath F}

/-- At one height, a common sensitivity bound and sufficiently large rate
put the new collar above the old collar and below the old side. -/
theorem collar_clears_at_point {P1 : FreePath F} (Gnew : AngularGeometry P) (Gold : AngularGeometry P1)
    (hrate : ∀ i v, P.rate i v = P1.rate i v) {sign : Bool} {p : Fin m} {u Csens K0 εlow : ℝ}
    (hK0pos : 0 < K0) (hC : 0 ≤ Csens) (hεlow : 0 < εlow)
    (hKnew : Gnew.constant ≤ K0) (hKold : Gold.constant ≤ K0)
    (hεNlow : εlow ≤ Gnew.epsilon p) (hεOlow : εlow ≤ Gold.epsilon p)
    (hepsq : 2 * Gnew.epsilon p ≤ Gold.epsilon p)
    (hstartN : (Gnew.room sign p).start < u) (hstartO : (Gold.room sign p).start < u)
    (herrOle : Gold.error.value u ≤ 1 / 25)
    (hcross : ∀ i, i ≤ p → (Gnew.room sign i).good u < (Gold.room sign i).side u ∧
      (Gold.room sign i).good u < (Gnew.room sign i).side u)
    (hclose : ∀ v, atHeight sign u v ∈ (Gnew.room sign p).domain →
      atHeight sign u v ∈ (Gold.room sign p).domain → |v| ≤ 1 →
      |ecPhase Gnew sign p p u v - ecPhase Gold sign p p u v| ≤ Csens * P.rate p u * |v| ^ 3)
    (hΛp : max (max K0 (1 : ℝ))
      (max (4 * (Csens * K0 ^ 3) / εlow) (104 * (Csens * K0 ^ 3) / (11 * εlow))) ≤ P.rate p u)
    (hη : P1.rate p u * Real.cos (ecPhase Gold sign p p u ((Gold.room sign p).side u)) ≤ εlow / 4) :
    (Gold.room sign p).good u + (Gold.room sign p).collarWidth u ≤
      (Gnew.room sign p).good u - (Gnew.room sign p).collarWidth u ∧
    (Gnew.room sign p).good u + (Gnew.room sign p).collarWidth u < (Gold.room sign p).side u := by
  let Λ := P.rate p u
  let εN := Gnew.epsilon p
  let εO := Gold.epsilon p
  let gN := (Gnew.room sign p).good u
  let gO := (Gold.room sign p).good u
  let E := Csens * K0 ^ 3
  have hEnonneg : 0 ≤ E := mul_nonneg hC (pow_nonneg hK0pos.le 3)
  have hΛ : 0 < Λ := Gnew.rates_positive sign p u hstartN
  have hεN : 0 < εN := Gnew.epsilon_positive p
  have hεO : 0 < εO := Gold.epsilon_positive p
  have hεle : εN ≤ εO / 2 := by linarith [hepsq]
  have hKΛ : K0 ≤ Λ := le_trans (le_max_left K0 (1 : ℝ))
    (le_trans (le_max_left _ _) hΛp)
  have h4low : 4 * E / εlow ≤ Λ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hΛp)
  have h104low : 104 * E / (11 * εlow) ≤ Λ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hΛp)
  have h4 : 4 * E / εN ≤ Λ := by
    have hden : 0 < εlow := hεlow
    have hnum : 0 ≤ 4 * E := by positivity
    exact (div_le_div_of_nonneg_left hnum hden hεNlow).trans h4low
  have h104 : 104 * E / (11 * εO) ≤ Λ := by
    have hnum : 0 ≤ 104 * E := by positivity
    have hden : 0 < 11 * εlow := by positivity
    have hden_le : 11 * εlow ≤ 11 * εO :=
      mul_le_mul_of_nonneg_left hεOlow (by norm_num)
    exact (div_le_div_of_nonneg_left hnum hden hden_le).trans h104low
  have hEΛ : E / Λ ≤ (11 / 104) * εO := by
    have hmul : 104 * E ≤ Λ * (11 * εO) :=
      (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 11) hεO)).mp h104
    rw [div_le_iff₀ hΛ]
    linarith
  have hmemO := foreign_good_domain Gold Gnew hstartO hstartN
    (fun i hi => (hcross i hi.le).2) (hcross p le_rfl).1
  have hΔ := good_phase_error Gnew Gold hstartN hmemO hKnew hKΛ hC hclose
  have hgap := good_center_gap Gnew Gold hrate hstartN hstartO hmemO herrOle hepsq hEΛ hΔ
  have hcwN : (Gnew.room sign p).collarWidth u ≤ εN / (4 * Λ ^ 2) := by
    simpa [Λ] using Gnew.collar_width_quarter sign p u hstartN
  have hcwO : (Gold.room sign p).collarWidth u ≤ εO / (4 * Λ ^ 2) := by
    simpa [Λ, hrate p u] using Gold.collar_width_quarter sign p u hstartO
  have hsumcw : (Gold.room sign p).collarWidth u + (Gnew.room sign p).collarWidth u ≤
      (3 / 8) * εO / Λ ^ 2 := by
    have hN : (Gnew.room sign p).collarWidth u ≤ (εO / 2) / (4 * Λ ^ 2) :=
      hcwN.trans (div_le_div_of_nonneg_right hεle (by positivity))
    have hnum : (εO / 2) / (4 * Λ ^ 2) + εO / (4 * Λ ^ 2) = (3 / 8) * εO / Λ ^ 2 := by ring
    linarith [hcwO]
  have hsep : gO + (Gold.room sign p).collarWidth u ≤
      gN - (Gnew.room sign p).collarWidth u := by linarith [hgap, hsumcw]
  refine ⟨hsep, ?_⟩
  exact collar_below_side Gnew Gold hrate hstartN hstartO hmemO herrOle
    (hcross p le_rfl).1 h4 (hη.trans (by linarith [hεNlow])) hΔ

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Clear
