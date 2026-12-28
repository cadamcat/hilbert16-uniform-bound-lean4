import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonClearCenters
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonClearGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsArccos
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
/-!
# Space between the new collar and the old buffered side

Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Clear
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : FreePath F}

/-- The new upper collar boundary stays below the old buffered side. -/
theorem collar_below_side {P1 : FreePath F} (Gnew : AngularGeometry P) (Gold : AngularGeometry P1)
    (hrate : ∀ i v, P.rate i v = P1.rate i v) {sign : Bool} {p : Fin m} {u E : ℝ}
    (hstartN : (Gnew.room sign p).start < u) (hstartO : (Gold.room sign p).start < u)
    (hmemO : atHeight sign u ((Gnew.room sign p).good u) ∈ (Gold.room sign p).domain)
    (herrOle : Gold.error.value u ≤ 1 / 25)
    (hcrossN : (Gnew.room sign p).good u < (Gold.room sign p).side u)
    (h4 : 4 * E / Gnew.epsilon p ≤ P.rate p u)
    (hη : P1.rate p u * Real.cos (ecPhase Gold sign p p u ((Gold.room sign p).side u)) ≤ Gnew.epsilon p / 4)
    (hΔ : |ecPhase Gnew sign p p u ((Gnew.room sign p).good u) -
      ecPhase Gold sign p p u ((Gnew.room sign p).good u)| ≤ E / (P.rate p u) ^ 2) :
    (Gnew.room sign p).good u + (Gnew.room sign p).collarWidth u < (Gold.room sign p).side u := by
  let Λ := P.rate p u
  let εN := Gnew.epsilon p
  let gN := (Gnew.room sign p).good u
  let sideO := (Gold.room sign p).side u
  have hΛ : 0 < Λ := Gnew.rates_positive sign p u hstartN
  have hεN : 0 < εN := Gnew.epsilon_positive p
  have herrO : Gold.error.value u < 1 := by linarith
  have hlower : (Gold.room sign p).lower u < gN :=
    ((ec_atHeight_mem_band_iff _ _ _).mp hmemO).2.1
  have hφN : ecPhase Gnew sign p p u gN = Real.arccos (εN / Λ) :=
    ec_good_phase_eq_arccos Gnew hstartN
  have hεNΛ : εN / Λ ≤ 1 := by
    rw [← Gnew.good_equation sign p u hstartN]
    exact Real.cos_le_one _
  have hcwN : (Gnew.room sign p).collarWidth u ≤ εN / (4 * Λ ^ 2) := by
    simpa [Λ] using Gnew.collar_width_quarter sign p u hstartN
  have hηle : Real.cos (ecPhase Gold sign p p u sideO) ≤ εN / (4 * Λ) := by
    have hprod : Λ * Real.cos (ecPhase Gold sign p p u sideO) ≤ εN / 4 := by
      simpa [Λ, sideO, hrate p u] using hη
    have : Real.cos (ecPhase Gold sign p p u sideO) ≤ (εN / 4) / Λ :=
      (le_div_iff₀ hΛ).mpr (by simpa [mul_comm] using hprod)
    simpa [div_div] using this
  have hsidePhase : ecPhase Gold sign p p u sideO =
      Real.arccos (Real.cos (ecPhase Gold sign p p u sideO)) := by
    have hmem := ec_side_height_mem_band (Gold.room sign p) hstartO
    have hsidepos : 0 < sideO := by
      exact ((Gnew.room sign p).collar_small u hstartN).1.trans hcrossN
    have h0 := ec_phase_nonneg Gold hmem le_rfl hsidepos.le herrO.le
    have hhalf := ec_phase_lt_pi_div_two Gold hmem le_rfl herrO
    exact (Real.arccos_cos h0 (by linarith [hhalf, Real.pi_pos])).symm
  have hΔN : E / Λ ^ 2 ≤ εN / (4 * Λ) := by
    have hmul : 4 * E ≤ Λ * εN := (div_le_iff₀ hεN).mp (by simpa [εN] using h4)
    have hquarter : E / Λ ≤ εN / 4 := by rw [div_le_iff₀ hΛ]; linarith
    calc E / Λ ^ 2
        = (E / Λ) / Λ := by field_simp [hΛ.ne']
      _ ≤ (εN / 4) / Λ := div_le_div_of_nonneg_right hquarter hΛ.le
      _ = εN / (4 * Λ) := by ring
  -- The old phase at the new good is at most the new phase plus the cubic gap,
  -- so the side, whose cosine is at most `εN / (4 Λ)`, sits at least `εN / (2 Λ)`
  -- in phase above that good.
  have hupφ : ecPhase Gold sign p p u gN ≤ Real.arccos (εN / Λ) + E / Λ ^ 2 := by
    have hleft : -(E / Λ ^ 2) ≤
        ecPhase Gnew sign p p u gN - ecPhase Gold sign p p u gN := (abs_le.mp hΔ).1
    rw [hφN] at hleft
    linarith
  have hηpos : 0 ≤ Real.cos (ecPhase Gold sign p p u sideO) := by
    have hmem := ec_side_height_mem_band (Gold.room sign p) hstartO
    exact (ec_cos_phase_pos Gold hmem le_rfl).le
  have hηΛ : Real.cos (ecPhase Gold sign p p u sideO) ≤ εN / Λ := by
    have hcoe : (1 / 4 : ℝ) ≤ 1 := by norm_num
    have hsplit : εN / (4 * Λ) = (1 / 4) * (εN / Λ) := by ring
    have h4le : εN / (4 * Λ) ≤ εN / Λ := by
      rw [hsplit]
      exact (mul_le_mul_of_nonneg_right hcoe (div_nonneg hεN.le hΛ.le)).trans_eq
        (one_mul _)
    exact hηle.trans h4le
  have hcos : εN / Λ - Real.cos (ecPhase Gold sign p p u sideO) ≤
      Real.arccos (Real.cos (ecPhase Gold sign p p u sideO)) - Real.arccos (εN / Λ) :=
    ec_arccos_sub_ge hηpos hηΛ hεNΛ
  have hphaseGap : εN / (2 * Λ) ≤
      ecPhase Gold sign p p u sideO - ecPhase Gold sign p p u gN := by
    have hnum : εN / Λ - εN / (4 * Λ) - εN / (4 * Λ) = εN / (2 * Λ) := by ring
    have hdrop : εN / (2 * Λ) ≤
        εN / Λ - Real.cos (ecPhase Gold sign p p u sideO) - E / Λ ^ 2 := by
      rw [← hnum]
      linarith [hηle, hΔN]
    have harc : εN / Λ - Real.cos (ecPhase Gold sign p p u sideO) - E / Λ ^ 2 ≤
        Real.arccos (Real.cos (ecPhase Gold sign p p u sideO)) -
          Real.arccos (εN / Λ) - E / Λ ^ 2 := by
      exact sub_le_sub_right hcos _
    have hlast : Real.arccos (Real.cos (ecPhase Gold sign p p u sideO)) -
        Real.arccos (εN / Λ) - E / Λ ^ 2 ≤
        ecPhase Gold sign p p u sideO - ecPhase Gold sign p p u gN := by
      conv_rhs => rw [hsidePhase]
      rw [sub_sub]
      exact sub_le_sub_left hupφ _
    exact hdrop.trans (harc.trans hlast)
  have hcwBound : Λ * (Gnew.room sign p).collarWidth u ≤ εN / (4 * Λ) := by
    have hmul := mul_le_mul_of_nonneg_left hcwN hΛ.le
    have hcancel : Λ * (εN / (4 * Λ ^ 2)) = εN / (4 * Λ) := by
      calc Λ * (εN / (4 * Λ ^ 2))
          = (Λ * εN) / (4 * Λ ^ 2) := by ring
        _ = εN / (4 * Λ) := by rw [pow_two]; field_simp [hΛ.ne']
    exact hmul.trans_eq hcancel
  have herr26 : 1 + Gold.error.value u ≤ (26 : ℝ) / 25 := by linarith [herrOle]
  have herrnn : 0 ≤ 1 + Gold.error.value u := by linarith [Gold.error.nonnegative u]
  have hphaseSide : (1 + Gold.error.value u) * Λ * (Gnew.room sign p).collarWidth u <
      ecPhase Gold sign p p u sideO - ecPhase Gold sign p p u gN := by
    have hle : (1 + Gold.error.value u) * Λ * (Gnew.room sign p).collarWidth u ≤
        (1 + Gold.error.value u) * (εN / (4 * Λ)) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hcwBound herrnn
    have h26 : (1 + Gold.error.value u) * (εN / (4 * Λ)) ≤
        ((26 : ℝ) / 25) * (εN / (4 * Λ)) :=
      mul_le_mul_of_nonneg_right herr26
        (div_nonneg hεN.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hΛ.le))
    have heq26 : ((26 : ℝ) / 25) * (εN / (4 * Λ)) = (26 / 100) * (εN / Λ) := by ring
    have hlt : (26 / 100) * (εN / Λ) < (1 / 2) * (εN / Λ) :=
      mul_lt_mul_of_pos_right (by norm_num : (26 / 100 : ℝ) < 1 / 2) (div_pos hεN hΛ)
    have heqhalf : (1 / 2) * (εN / Λ) = εN / (2 * Λ) := by ring
    exact ((((hle.trans h26).trans_eq heq26).trans_lt hlt).trans_eq heqhalf).trans_le
      hphaseGap
  have hsideGap : gN + (Gnew.room sign p).collarWidth u < sideO := by
    by_contra hle
    have hle' : sideO - gN ≤ (Gnew.room sign p).collarWidth u := by linarith
    have hupS : sideO < (Gold.room sign p).upper u := by
      rcases (Gold.room sign p).ordered u hstartO with ⟨_, _, hup⟩
      linarith [hup, (Gold.room sign p).side_positive u hstartO]
    have hbound := ec_height_of_phase Gold hstartO hlower hupS hcrossN.le
    have hbound' : ecPhase Gold sign p p u sideO - ecPhase Gold sign p p u gN ≤
        (1 + Gold.error.value u) * Λ * (sideO - gN) := by
      simpa [Λ, sideO, hrate p u] using hbound
    have hpos : 0 ≤ (1 + Gold.error.value u) * Λ := mul_nonneg herrnn hΛ.le
    have hmul : (1 + Gold.error.value u) * Λ * (sideO - gN) ≤
        (1 + Gold.error.value u) * Λ * (Gnew.room sign p).collarWidth u :=
      mul_le_mul_of_nonneg_left hle' hpos
    exact lt_irrefl _ (hphaseSide.trans_le (hbound'.trans hmul))
  exact hsideGap

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Clear
