import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonClearGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonClearNumerics
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsArccos
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
/-!
# Cubic phase errors and separation of good contours

Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Clear
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : FreePath F}

/-- At the new good contour, cubic logarithm sensitivity has size at most
`Csens * K0^3 / rate^2`. -/
theorem good_phase_error {P1 : FreePath F} (Gnew : AngularGeometry P) (Gold : AngularGeometry P1)
    {sign : Bool} {p : Fin m} {u Csens K0 : ℝ}
    (hstartN : (Gnew.room sign p).start < u)
    (hmemO : atHeight sign u ((Gnew.room sign p).good u) ∈ (Gold.room sign p).domain)
    (hKnew : Gnew.constant ≤ K0) (hKΛ : K0 ≤ P.rate p u) (hC : 0 ≤ Csens)
    (hclose : ∀ v, atHeight sign u v ∈ (Gnew.room sign p).domain →
      atHeight sign u v ∈ (Gold.room sign p).domain → |v| ≤ 1 →
      |ecPhase Gnew sign p p u v - ecPhase Gold sign p p u v| ≤ Csens * P.rate p u * |v| ^ 3) :
    |ecPhase Gnew sign p p u ((Gnew.room sign p).good u) -
      ecPhase Gold sign p p u ((Gnew.room sign p).good u)| ≤ Csens * K0 ^ 3 / (P.rate p u) ^ 2 := by
  let gN := (Gnew.room sign p).good u
  let Λ := P.rate p u
  let E := Csens * K0 ^ 3
  have hΛ : 0 < Λ := Gnew.rates_positive sign p u hstartN
  have hmemN : atHeight sign u gN ∈ (Gnew.room sign p).domain :=
    ec_good_height_mem_band (Gnew.room sign p) hstartN
  have hgpos : 0 < gN := ((Gnew.room sign p).collar_small u hstartN).1
  have hgK : gN ≤ K0 / Λ := by
    have him : |(atHeight sign u gN).im| = gN := by
      rw [ec_atHeight_im, abs_mul]
      have hs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
      rw [hs, one_mul, abs_of_pos hgpos]
    have hw := Gnew.angular_width sign p _ hmemN
    have h1 : gN ≤ Gnew.constant / Λ := by simpa only [him, ec_atHeight_re, Λ] using hw
    exact h1.trans (div_le_div_of_nonneg_right hKnew hΛ.le)
  have hg1 : |gN| ≤ 1 := by rw [abs_of_pos hgpos]; exact hgK.trans ((div_le_one hΛ).mpr hKΛ)
  have hΔ : |ecPhase Gnew sign p p u gN - ecPhase Gold sign p p u gN| ≤ E / Λ ^ 2 := by
    have hraw := hclose gN hmemN hmemO hg1
    rw [abs_of_pos hgpos] at hraw
    have hv3 : gN ^ 3 ≤ (K0 / Λ) ^ 3 := pow_le_pow_left₀ hgpos.le hgK 3
    have hmul : Csens * Λ * gN ^ 3 ≤ Csens * Λ * (K0 / Λ) ^ 3 :=
      mul_le_mul_of_nonneg_left hv3 (mul_nonneg hC hΛ.le)
    have hpow : Csens * Λ * (K0 / Λ) ^ 3 = Csens * K0 ^ 3 / Λ ^ 2 := by field_simp [hΛ.ne']
    have hraw' : |ecPhase Gnew sign p p u gN - ecPhase Gold sign p p u gN| ≤ Csens * Λ * gN ^ 3 := by
      simpa [Λ] using hraw
    simpa [E] using hraw'.trans (hmul.trans_eq hpow)
  exact hΔ

/-- Halving the new epsilon separates the good contour centers by a fixed
multiple of the old epsilon over the square rate. -/
theorem good_center_gap {P1 : FreePath F} (Gnew : AngularGeometry P) (Gold : AngularGeometry P1)
    (hrate : ∀ i v, P.rate i v = P1.rate i v) {sign : Bool} {p : Fin m} {u E : ℝ}
    (hstartN : (Gnew.room sign p).start < u) (hstartO : (Gold.room sign p).start < u)
    (hmemO : atHeight sign u ((Gnew.room sign p).good u) ∈ (Gold.room sign p).domain)
    (herrOle : Gold.error.value u ≤ 1 / 25)
    (hepsq : 2 * Gnew.epsilon p ≤ Gold.epsilon p)
    (hEΛ : E / P.rate p u ≤ (11 / 104) * Gold.epsilon p)
    (hΔ : |ecPhase Gnew sign p p u ((Gnew.room sign p).good u) -
      ecPhase Gold sign p p u ((Gnew.room sign p).good u)| ≤ E / (P.rate p u) ^ 2) :
    (3 / 8) * Gold.epsilon p / (P.rate p u) ^ 2 ≤
      (Gnew.room sign p).good u - (Gold.room sign p).good u := by
  let Λ := P.rate p u
  let εN := Gnew.epsilon p
  let εO := Gold.epsilon p
  let gN := (Gnew.room sign p).good u
  let gO := (Gold.room sign p).good u
  have hΛ : 0 < Λ := Gnew.rates_positive sign p u hstartN
  have hεN : 0 < εN := Gnew.epsilon_positive p
  have hεO : 0 < εO := Gold.epsilon_positive p
  have hεle : εN ≤ εO / 2 := by linarith [hepsq]
  have herrO : Gold.error.value u < 1 := by linarith
  have hφN : ecPhase Gnew sign p p u gN = Real.arccos (εN / Λ) :=
    ec_good_phase_eq_arccos Gnew hstartN
  have hφO : ecPhase Gold sign p p u gO = Real.arccos (εO / Λ) := by
    simpa [Λ, hrate p u] using ec_good_phase_eq_arccos Gold hstartO
  have hεNΛ : εN / Λ ≤ 1 := by
    rw [← Gnew.good_equation sign p u hstartN]
    exact Real.cos_le_one _
  have hεOΛ : εO / Λ ≤ 1 := by
    have hcos := Gold.good_equation sign p u hstartO
    rw [← hrate p u] at hcos
    dsimp only [εO, Λ]
    rw [← hcos]
    exact Real.cos_le_one _
  have hxy : εN / Λ ≤ εO / Λ := div_le_div_of_nonneg_right (by linarith [hepsq] : εN ≤ εO) hΛ.le
  have harc : εO / Λ - εN / Λ ≤ Real.arccos (εN / Λ) - Real.arccos (εO / Λ) :=
    ec_arccos_sub_ge (div_nonneg hεN.le hΛ.le) hxy hεOΛ
  have hhalf : εO / (2 * Λ) ≤ εO / Λ - εN / Λ := by
    have hN : εN / Λ ≤ εO / (2 * Λ) := by
      have hnum : εN * (2 * Λ) ≤ (εO / 2) * (2 * Λ) := by nlinarith [hεle, hΛ.le]
      have hden : 0 < Λ * (2 * Λ) := by positivity
      -- εN / Λ ≤ (εO / 2) / Λ = εO / (2 * Λ)
      have : εN / Λ ≤ (εO / 2) / Λ :=
        div_le_div_of_nonneg_right hεle hΛ.le
      have hsplit : (εO / 2) / Λ = εO / (2 * Λ) := by ring
      linarith
    have hdiff : εO / Λ - εO / (2 * Λ) = εO / (2 * Λ) := by ring
    linarith [hN, hdiff]
  have hφlow : εO / (2 * Λ) - E / Λ ^ 2 ≤
      ecPhase Gold sign p p u gN - ecPhase Gold sign p p u gO := by
    have hge : ecPhase Gnew sign p p u gN - E / Λ ^ 2 ≤ ecPhase Gold sign p p u gN := by
      linarith [(abs_le.mp hΔ).2]
    rw [hφN] at hge
    rw [hφO]
    linarith [hge, harc, hhalf]
  have hgOmem := ec_good_height_mem_band (Gold.room sign p) hstartO
  have horder : gO < gN := by
    have hpos : 0 < ecPhase Gold sign p p u gN - ecPhase Gold sign p p u gO := by
      have hfloor : (41 / 104) * (εO / Λ) ≤ εO / (2 * Λ) - E / Λ ^ 2 := by
        have hcoeff : (41 / 104 : ℝ) ≤ 1 / 2 - 11 / 104 := by norm_num
        have hsub : E / Λ ^ 2 ≤ (11 / 104) * (εO / Λ) := by
          have := hEΛ
          calc E / Λ ^ 2 = (E / Λ) / Λ := by field_simp [hΛ.ne']
            _ ≤ ((11 / 104) * εO) / Λ := div_le_div_of_nonneg_right hEΛ hΛ.le
            _ = (11 / 104) * (εO / Λ) := by ring
        have h2 : εO / (2 * Λ) = (1 / 2) * (εO / Λ) := by ring
        linarith [hcoeff, hsub, h2]
      have hposfloor : 0 < (41 / 104) * (εO / Λ) := by positivity
      linarith [hφlow, hfloor, hposfloor]
    by_contra hle
    have hle' : gN ≤ gO := not_lt.mp hle
    have hgI : gO ∈ Ioo ((Gold.room sign p).lower u) ((Gold.room sign p).upper u) :=
      ((ec_atHeight_mem_band_iff _ _ _).1 hgOmem).2
    have hnI : gN ∈ Ioo ((Gold.room sign p).lower u) ((Gold.room sign p).upper u) :=
      ((ec_atHeight_mem_band_iff _ _ _).1 hmemO).2
    rcases eq_or_lt_of_le hle' with heq | hlt
    · simp [heq] at hpos
    · have hmono := (ec_phase_strictMonoOn Gold hstartO le_rfl herrO) hnI hgI hlt
      exact not_lt_of_gt hpos (sub_lt_zero.mpr hmono)
  have hheight : ecPhase Gold sign p p u gN - ecPhase Gold sign p p u gO ≤
      (1 + Gold.error.value u) * Λ * (gN - gO) := by
    have hlowO : (Gold.room sign p).lower u < gO :=
      ((ec_atHeight_mem_band_iff _ _ _).1 hgOmem).2.1
    have hupN : gN < (Gold.room sign p).upper u :=
      ((ec_atHeight_mem_band_iff _ _ _).1 hmemO).2.2
    simpa [Λ, hrate p u] using
      ec_height_of_phase Gold hstartO hlowO hupN horder.le
  exact center_gap_numeric hΛ hεO (Gold.error.nonnegative u) herrOle hEΛ hφlow hheight

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Clear
