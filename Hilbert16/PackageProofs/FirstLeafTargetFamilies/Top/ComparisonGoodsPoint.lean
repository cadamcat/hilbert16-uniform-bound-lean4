import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsArccos
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
/-!
# A foreign buffered side lies beyond a good contour

Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : FreePath F}

/-- A side with `Λ cos(phase) ≤ ε/4` lies strictly above the other geometry's good contour. -/
theorem ec_good_lt_foreign_side
    {P1 : FreePath F} (Ha : AngularGeometry P) (Hb : AngularGeometry P1)
    (hrate : ∀ i u, P.rate i u = P1.rate i u)
    {C K : ℝ} (hC : 0 ≤ C) (hKb : Hb.constant ≤ K) {u : ℝ}
    (hclose : ∀ (sign : Bool) (j : Fin m) (v : ℝ),
      atHeight sign u v ∈ (Ha.room sign j).domain →
      atHeight sign u v ∈ (Hb.room sign j).domain → |v| ≤ 1 →
      |ecPhase Ha sign j j u v - ecPhase Hb sign j j u v| ≤ C * P.rate j u * |v| ^ 3)
    {sign : Bool} {j : Fin m} {v : ℝ}
    (hstarta : (Ha.room sign j).start < u) (hstartb : (Hb.room sign j).start < u)
    (herra : Ha.error.value u < 1) (herrb : Hb.error.value u < 1)
    (hvmema : atHeight sign u v ∈ (Ha.room sign j).domain)
    (hvside : v = (Hb.room sign j).side u) (hvpos : 0 < v)
    (hη : P1.rate j u * Real.cos (ecPhase Hb sign j j u ((Hb.room sign j).side u)) ≤
      Ha.epsilon j / 4)
    (hΛ4 : 4 * C * K ^ 3 / Ha.epsilon j ≤ P.rate j u) (hKΛ : K ≤ P.rate j u) :
    (Ha.room sign j).good u < v := by
  set Λ := P.rate j u
  set ε := Ha.epsilon j
  set g := (Ha.room sign j).good u
  have hΛ : 0 < Λ := Ha.rates_positive sign j u hstarta
  have hε : 0 < ε := Ha.epsilon_positive j
  have hvb : atHeight sign u v ∈ (Hb.room sign j).domain := by
    simpa [hvside] using ec_side_height_mem_band (Hb.room sign j) hstartb
  have him : |(atHeight sign u v).im| = v := by
    rw [ec_atHeight_im, abs_mul]
    have hs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
    rw [hs, one_mul, abs_of_pos hvpos]
  have hvK : v ≤ K / Λ := by
    have hw := Hb.angular_width sign j (atHeight sign u v) hvb
    have hvb' : v ≤ Hb.constant / Λ := by simpa only [him, ec_atHeight_re, Λ, hrate j u] using hw
    exact hvb'.trans (div_le_div_of_nonneg_right hKb hΛ.le)
  have hv1 : |v| ≤ 1 := by
    rw [abs_of_pos hvpos]
    exact hvK.trans ((div_le_one hΛ).mpr hKΛ)
  have hΔ : |ecPhase Ha sign j j u v - ecPhase Hb sign j j u v| ≤ C * K ^ 3 / Λ ^ 2 := by
    have hraw := hclose sign j v hvmema hvb hv1
    rw [abs_of_pos hvpos] at hraw
    have hv3 : v ^ 3 ≤ (K / Λ) ^ 3 := pow_le_pow_left₀ hvpos.le hvK 3
    have hmul : C * Λ * v ^ 3 ≤ C * Λ * (K / Λ) ^ 3 :=
      mul_le_mul_of_nonneg_left hv3 (mul_nonneg hC hΛ.le)
    have hpow : C * Λ * (K / Λ) ^ 3 = C * K ^ 3 / Λ ^ 2 := by field_simp [hΛ.ne']
    have hraw' : |ecPhase Ha sign j j u v - ecPhase Hb sign j j u v| ≤ C * Λ * v ^ 3 := by
      simpa [Λ] using hraw
    exact hraw'.trans (hmul.trans_eq hpow)
  have hΔε : C * K ^ 3 / Λ ^ 2 ≤ ε / (4 * Λ) := by
    have hmul : 4 * C * K ^ 3 ≤ Λ * ε := (div_le_iff₀ hε).mp hΛ4
    have hquarter : C * K ^ 3 / Λ ≤ ε / 4 := by rw [div_le_iff₀ hΛ]; nlinarith
    calc C * K ^ 3 / Λ ^ 2
        = (C * K ^ 3 / Λ) / Λ := by field_simp [hΛ.ne']
      _ ≤ (ε / 4) / Λ := div_le_div_of_nonneg_right hquarter hΛ.le
      _ = ε / (4 * Λ) := by ring
  set η := Real.cos (ecPhase Hb sign j j u v)
  have hηle : η ≤ ε / (4 * Λ) := by
    have hprod : Λ * η ≤ ε / 4 := by simpa [η, hvside, Λ, hrate j u] using hη
    have : η ≤ (ε / 4) / Λ := (le_div_iff₀ hΛ).mpr (by simpa [mul_comm] using hprod)
    simpa [div_div] using this
  have hεΛ : ε / Λ ≤ 1 := by
    rw [← Ha.good_equation sign j u hstarta]
    exact Real.cos_le_one _
  have hη0 : 0 ≤ η := by
    simpa [η] using (ec_cos_phase_pos Hb hvb le_rfl).le
  have hηε : η ≤ ε / Λ := hηle.trans <| by
    refine div_le_div_of_nonneg_left hε.le hΛ ?_
    linarith
  have hthree : (3 / 4) * (ε / Λ) ≤ Real.arccos η - Real.arccos (ε / Λ) := by
    have hgap := ec_arccos_sub_ge hη0 hηε hεΛ
    have hrest : (3 / 4) * (ε / Λ) ≤ ε / Λ - η := by
      have hq : ε / (4 * Λ) = (1 / 4) * (ε / Λ) := by ring
      linarith [hηle, hq]
    exact hrest.trans hgap
  have hsidePhase : ecPhase Hb sign j j u v = Real.arccos η := by
    have h0 := ec_phase_nonneg Hb hvb le_rfl hvpos.le herrb.le
    have hhalf := ec_phase_lt_pi_div_two Hb hvb le_rfl herrb
    exact (Real.arccos_cos h0 (by linarith [hhalf, Real.pi_pos])).symm
  have hgoodPhase : ecPhase Ha sign j j u g = Real.arccos (ε / Λ) :=
    ec_good_phase_eq_arccos Ha hstarta
  have hlow : Real.arccos (ε / Λ) + (1 / 2) * (ε / Λ) ≤ ecPhase Ha sign j j u v := by
    have habs := hΔ
    have hge : ecPhase Hb sign j j u v - C * K ^ 3 / Λ ^ 2 ≤ ecPhase Ha sign j j u v := by
      have := (abs_le.mp habs).1
      linarith
    rw [hsidePhase] at hge
    have hq : ε / (4 * Λ) = (1 / 4) * (ε / Λ) := by ring
    have hh : (1 / 2) * (ε / Λ) = (3 / 4) * (ε / Λ) - (1 / 4) * (ε / Λ) := by ring
    linarith [hthree, hΔε, hq, hh, hge]
  have hgt : ecPhase Ha sign j j u g < ecPhase Ha sign j j u v := by
    rw [hgoodPhase]
    have : 0 < (1 / 2) * (ε / Λ) := by positivity
    linarith
  by_contra hle
  have hle' : v ≤ g := not_lt.mp hle
  have hgoodMem := ec_good_height_mem_band (Ha.room sign j) hstarta
  have hgI : g ∈ Ioo ((Ha.room sign j).lower u) ((Ha.room sign j).upper u) :=
    ((ec_atHeight_mem_band_iff _ _ _).1 hgoodMem).2
  have hvI : v ∈ Ioo ((Ha.room sign j).lower u) ((Ha.room sign j).upper u) :=
    ((ec_atHeight_mem_band_iff _ _ _).1 hvmema).2
  rcases eq_or_lt_of_le hle' with heq | hlt
  · rw [heq] at hgt
    exact lt_irrefl _ hgt
  · exact not_lt_of_gt hgt ((ec_phase_strictMonoOn Ha hstarta le_rfl herra) hvI hgI hlt)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
