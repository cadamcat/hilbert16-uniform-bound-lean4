import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.CollarClearanceBounds
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar3
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar7
/-!
# EarlierCollar

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem ec_collar_clears
    {P1 : FreePath F} (Gnew : AngularGeometry P) (Gold : AngularGeometry P1)
    (hrate : ∀ i u, P.rate i u = P1.rate i u)
    {C : ℝ} (hC : 0 ≤ C) {U : ℝ}
    (hclose : ∀ (sign : Bool) (j : Fin m) (v u : ℝ),
      atHeight sign u v ∈ (Gnew.room sign j).domain →
      atHeight sign u v ∈ (Gold.room sign j).domain → |v| ≤ 1 → U ≤ u →
      |ecPhase Gnew sign j j u v - ecPhase Gold sign j j u v| ≤ C * P.rate j u * |v| ^ 3)
    {p : Fin m} (heps : 2 * Gnew.epsilon p ≤ Gold.epsilon p)
    (hunder : ∀ᶠ u in atTop, ∀ (j : Fin m) (sign : Bool),
      (Gnew.room sign j).good u < (Gold.room sign j).side u ∧
      (Gold.room sign j).good u < (Gnew.room sign j).side u) :
    ∀ᶠ u in atTop, ∀ sign : Bool,
      (Gold.room sign p).good u + (Gold.room sign p).collarWidth u ≤
        (Gnew.room sign p).good u - (Gnew.room sign p).collarWidth u ∧
      (Gnew.room sign p).good u + (Gnew.room sign p).collarWidth u <
        (Gold.room sign p).side u := by
  set K := max Gnew.constant Gold.constant
  have hKnew : Gnew.constant ≤ K := le_max_left _ _
  set E := C * K ^ 3
  have herr : ∀ᶠ u in atTop, Gnew.error.value u < 1 / 25 ∧ Gold.error.value u < 1 / 25 := by
    filter_upwards [
      Gnew.error.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 25)),
      Gold.error.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 25))]
      with u a b
    exact ⟨a, b⟩
  have hstarts : ∀ᶠ u in atTop, Gnew.commonStart < u ∧ Gold.commonStart < u ∧ U ≤ u := by
    filter_upwards [eventually_gt_atTop Gnew.commonStart, eventually_gt_atTop Gold.commonStart,
      eventually_ge_atTop U] with u a b c
    exact ⟨a, b, c⟩
  have hrate_large : ∀ᶠ u in atTop,
      max (max K (1 : ℝ))
        (max (4 * E / Gnew.epsilon p) (104 * E / (11 * Gold.epsilon p))) ≤ P.rate p u :=
    (Gnew.rate_diverges p).eventually_ge_atTop _
  have hη : ∀ᶠ u in atTop, ∀ sign : Bool,
      P1.rate p u * Real.cos (ecPhase Gold sign p p u ((Gold.room sign p).side u)) ≤
        Gnew.epsilon p / 4 := by
    rw [eventually_all]
    intro sign
    filter_upwards [(ec_side_rate_cos_tendsto Gold sign p).eventually
      (Iio_mem_nhds (div_pos (Gnew.epsilon_positive p) (by norm_num : (0 : ℝ) < 4)))] with u hu
    exact hu.le
  filter_upwards [hunder, herr, hstarts, hrate_large, hη] with u hcross herru hst hΛp hηu
  intro sign
  have hstartN : (Gnew.room sign p).start < u := by rw [Gnew.common_start]; exact hst.1
  have hstartO : (Gold.room sign p).start < u := by rw [Gold.common_start]; exact hst.2.1
  have herrN : Gnew.error.value u < 1 := lt_trans herru.1 (by norm_num)
  have herrO : Gold.error.value u < 1 := lt_trans herru.2 (by norm_num)
  have herrOle : Gold.error.value u ≤ 1 / 25 := herru.2.le
  set Λ := P.rate p u
  set εN := Gnew.epsilon p
  set εO := Gold.epsilon p
  set gN := (Gnew.room sign p).good u
  set gO := (Gold.room sign p).good u
  set sideO := (Gold.room sign p).side u
  have hΛ : 0 < Λ := Gnew.rates_positive sign p u hstartN
  have hεN : 0 < εN := Gnew.epsilon_positive p
  have hεO : 0 < εO := Gold.epsilon_positive p
  have hεle : εN ≤ εO / 2 := by linarith [heps]
  have hKΛ : K ≤ Λ := le_trans (le_max_left K (1 : ℝ)) (le_trans (le_max_left _ _) hΛp)
  have h4 : 4 * E / εN ≤ Λ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hΛp)
  have h104 : 104 * E / (11 * εO) ≤ Λ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hΛp)
  have hEΛ : E / Λ ≤ (11 / 104) * εO := by
    have hmul : 104 * E ≤ Λ * (11 * εO) :=
      (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 11) hεO)).mp h104
    rw [div_le_iff₀ hΛ]
    linarith
  have hcrossN : gN < sideO := hcross p sign |>.1
  have hlower : (Gold.room sign p).lower u < gN :=
    ec_new_good_above_old_lower Gnew Gold p sign u ⟨hst.1, hst.2.1⟩ hcross
  have hmemN : atHeight sign u gN ∈ (Gnew.room sign p).domain :=
    ec_good_height_mem_band _ hstartN
  have hmemO : atHeight sign u gN ∈ (Gold.room sign p).domain := by
    refine (ec_atHeight_mem_band_iff _ _ _).2 ⟨hstartO, hlower, ?_⟩
    rcases (Gold.room sign p).ordered u hstartO with ⟨_, _, hup⟩
    linarith [hup, (Gold.room sign p).side_positive u hstartO, hcrossN]
  have hgpos : 0 < gN := ((Gnew.room sign p).collar_small u hstartN).1
  have hgK : gN ≤ K / Λ := by
    have him : |(atHeight sign u gN).im| = gN := by
      rw [ec_atHeight_im, abs_mul]
      have hs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
      rw [hs, one_mul, abs_of_pos hgpos]
    have hw := Gnew.angular_width sign p _ hmemN
    have h1 : gN ≤ Gnew.constant / Λ := by simpa only [him, ec_atHeight_re, Λ] using hw
    exact h1.trans (div_le_div_of_nonneg_right hKnew hΛ.le)
  have hg1 : |gN| ≤ 1 := by rw [abs_of_pos hgpos]; exact hgK.trans ((div_le_one hΛ).mpr hKΛ)
  have hΔ : |ecPhase Gnew sign p p u gN - ecPhase Gold sign p p u gN| ≤ E / Λ ^ 2 := by
    have hraw := hclose sign p gN u hmemN hmemO hg1 hst.2.2
    rw [abs_of_pos hgpos] at hraw
    have hv3 : gN ^ 3 ≤ (K / Λ) ^ 3 := pow_le_pow_left₀ hgpos.le hgK 3
    have hmul : C * Λ * gN ^ 3 ≤ C * Λ * (K / Λ) ^ 3 :=
      mul_le_mul_of_nonneg_left hv3 (mul_nonneg hC hΛ.le)
    have hpow : C * Λ * (K / Λ) ^ 3 = C * K ^ 3 / Λ ^ 2 := by field_simp [hΛ.ne']
    have hraw' : |ecPhase Gnew sign p p u gN - ecPhase Gold sign p p u gN| ≤ C * Λ * gN ^ 3 := by
      simpa [Λ] using hraw
    simpa [E] using hraw'.trans (hmul.trans_eq hpow)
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
  have hxy : εN / Λ ≤ εO / Λ := div_le_div_of_nonneg_right (by linarith [heps] : εN ≤ εO) hΛ.le
  have harc : εO / Λ - εN / Λ ≤ Real.arccos (εN / Λ) - Real.arccos (εO / Λ) :=
    ec_arccos_sub_ge (div_nonneg hεN.le hΛ.le) hxy hεOΛ
  have hhalf : εO / (2 * Λ) ≤ εO / Λ - εN / Λ := by
    have hN : εN / Λ ≤ εO / (2 * Λ) := by
      have hnum : εN * (2 * Λ) ≤ (εO / 2) * (2 * Λ) := by nlinarith [hεle, hΛ.le]
      have hden : 0 < Λ * (2 * Λ) := by positivity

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
  have hgap : (3 / 8) * εO / Λ ^ 2 ≤ gN - gO :=
    ec_height_gap_of_phase_bounds hΛ hεO (Gold.error.nonnegative u) herrOle hEΛ hφlow hheight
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
  have hηle : Real.cos (ecPhase Gold sign p p u sideO) ≤ εN / (4 * Λ) := by
    have hprod : Λ * Real.cos (ecPhase Gold sign p p u sideO) ≤ εN / 4 := by
      simpa [Λ, sideO, hrate p u] using hηu sign
    have : Real.cos (ecPhase Gold sign p p u sideO) ≤ (εN / 4) / Λ :=
      (le_div_iff₀ hΛ).mpr (by simpa [mul_comm] using hprod)
    simpa [div_div] using this
  have hsidePhase : ecPhase Gold sign p p u sideO =
      Real.arccos (Real.cos (ecPhase Gold sign p p u sideO)) := by
    have hmem := ec_side_height_mem_band (Gold.room sign p) hstartO
    have hsidepos : 0 < sideO := by
      have hord := (Gold.room sign p).ordered u hstartO
      linarith [((Gold.room sign p).collar_small u hstartO).1]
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
      linarith [hcos]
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
  exact ⟨by simpa [gO, gN] using hsep, by simpa [gN, sideO] using hsideGap⟩

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
