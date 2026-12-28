import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar9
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

/-- Crossed good contours lie above the old entering boundary. -/
theorem ec_new_good_above_old_lower {P1 : FreePath F}
    (Gnew : AngularGeometry P) (Gold : AngularGeometry P1)
    (p : Fin m) (sign : Bool) (u : ℝ)
    (hstarts : Gnew.commonStart < u ∧ Gold.commonStart < u)
    (hcross : ∀ j sign, (Gnew.room sign j).good u < (Gold.room sign j).side u ∧
      (Gold.room sign j).good u < (Gnew.room sign j).side u) :
    (Gold.room sign p).lower u < (Gnew.room sign p).good u := by
  let gN := (Gnew.room sign p).good u
  have hstartN : (Gnew.room sign p).start < u := by rw [Gnew.common_start]; exact hstarts.1
  have hstartO : (Gold.room sign p).start < u := by rw [Gold.common_start]; exact hstarts.2
  by_cases hp0 : p.val = 0
  · have hray := Gold.root_ray p hp0 sign u hstartO
    have hmem0 : atHeight sign u 0 ∈ (Gold.room sign p).domain := by simpa [atHeight] using hray
    have hlow : (Gold.room sign p).lower u < 0 :=
      ((ec_atHeight_mem_band_iff _ u 0).1 hmem0).2.1
    linarith [((Gnew.room sign p).collar_small u hstartN).1]
  · have hppos : 0 < p.val := by omega
    let i : Fin m := ⟨p.val - 1, by omega⟩
    have hloweq := Gold.entering_boundary sign p hppos u hstarts.2
    have hi_eq : (⟨p.val - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp [i])
    simp only [hi_eq] at hloweq
    have hgood : (Gold.room sign i).good u < (Gnew.room sign i).side u := (hcross i sign).2
    have hlt : i.val + 1 < m := by
      have : i.val + 1 = p.val := by simp [i]; omega
      omega
    have hcon := Gnew.contours_nested sign i hlt u hstarts.1
    have hidx : (⟨i.val + 1, hlt⟩ : Fin m) = p := Fin.ext (by simp [i]; omega)
    simp only [hidx] at hcon
    have hstarti := by
      have : (Gnew.room sign i).start < u := by rw [Gnew.common_start]; exact hstarts.1
      exact this
    have hsw := (Gnew.room sign i).side_positive u hstarti
    have hcon' : (Gnew.room sign i).side u + (Gnew.room sign i).sideWidth u <
        (Gnew.room sign p).good u - (Gnew.room sign p).collarWidth u := by
      simpa [hidx] using hcon
    have hside_lt : (Gnew.room sign i).side u < (Gnew.room sign p).good u := by
      have hcwpos : 0 ≤ (Gnew.room sign p).collarWidth u :=
        ((Gnew.room sign p).collar_positive u hstartN).le
      have hlt1 : (Gnew.room sign i).side u <
          (Gnew.room sign i).side u + (Gnew.room sign i).sideWidth u := by
        linarith [hsw]
      have hlt2 : (Gnew.room sign i).side u + (Gnew.room sign i).sideWidth u <
          (Gnew.room sign p).good u := by
        linarith [hcon', hcwpos]
      exact hlt1.trans hlt2
    have hcw : 0 ≤ (Gold.room sign i).collarWidth u :=
      ((Gold.room sign i).collar_positive u (by rw [Gold.common_start]; exact hstarts.2)).le
    rw [hloweq]
    exact (sub_le_self _ hcw).trans_lt (hgood.trans hside_lt)

/-- A positive phase separation pays the sum of two quarter collar widths. -/
theorem ec_height_gap_of_phase_bounds {Λ εO E err gN gO φN φO : ℝ}
    (hΛ : 0 < Λ) (hεO : 0 < εO) (herr0 : 0 ≤ err) (herrOle : err ≤ 1 / 25)
    (hEΛ : E / Λ ≤ (11 / 104) * εO)
    (hφlow : εO / (2 * Λ) - E / Λ ^ 2 ≤ φN - φO)
    (hheight : φN - φO ≤ (1 + err) * Λ * (gN - gO)) :
    (3 / 8) * εO / Λ ^ 2 ≤ gN - gO := by
  have herr25 : 1 + err ≤ (26 : ℝ) / 25 := by linarith [herrOle]
  have hkey : (3 / 8) * εO * (1 + err) ≤ εO / 2 - E / Λ := by
    have hle : 1 + err ≤ (26 : ℝ) / 25 := by linarith [herrOle]
    have hleft := mul_le_mul_of_nonneg_left hle
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8) hεO.le)
    have hrational : (3 / 8 : ℝ) * (26 / 25) ≤ 1 / 2 - 11 / 104 := by norm_num
    have hmid := mul_le_mul_of_nonneg_right hrational hεO.le
    have hsub : E / Λ ≤ (11 / 104) * εO := hEΛ
    have hhalf : εO / 2 - (11 / 104) * εO = (1 / 2 - 11 / 104) * εO := by ring
    linarith [hleft, hmid, hsub, hhalf]
  have hquot : (εO / (2 * Λ) - E / Λ ^ 2) / ((1 + err) * Λ) ≤ gN - gO := by
    have herrnn := herr0
    have hden : 0 < (1 + err) * Λ := mul_pos (by linarith [herrnn]) hΛ
    rw [div_le_iff₀ hden]
    linarith [hheight, hφlow]
  have heq : (εO / 2 - E / Λ) / ((1 + err) * Λ ^ 2) =
      (εO / (2 * Λ) - E / Λ ^ 2) / ((1 + err) * Λ) := by
    have herrnn := herr0
    have ha : 0 < 1 + err := by linarith
    have hdenL : (1 + err) * Λ ^ 2 ≠ 0 :=
      (mul_pos ha (pow_pos hΛ 2)).ne'
    have hdenR : (1 + err) * Λ ≠ 0 := (mul_pos ha hΛ).ne'
    rw [div_eq_div_iff hdenL hdenR]
    have hL : (εO / 2 - E / Λ) * Λ = εO / 2 * Λ - E := by
      rw [sub_mul, div_mul_cancel₀ _ hΛ.ne']
    have hR : (εO / (2 * Λ) - E / Λ ^ 2) * Λ ^ 2 = εO / 2 * Λ - E := by
      rw [sub_mul, pow_two]
      have hA : (εO / (2 * Λ)) * (Λ * Λ) = εO / 2 * Λ := by field_simp [hΛ.ne']
      have hB : E / (Λ * Λ) * (Λ * Λ) = E :=
        div_mul_cancel₀ _ (mul_ne_zero hΛ.ne' hΛ.ne')
      rw [hA, hB]
    calc (εO / 2 - E / Λ) * ((1 + err) * Λ)
        = (1 + err) * ((εO / 2 - E / Λ) * Λ) := by rw [mul_left_comm]
      _ = (1 + err) * (εO / 2 * Λ - E) := by rw [hL]
      _ = (1 + err) *
          ((εO / (2 * Λ) - E / Λ ^ 2) * Λ ^ 2) := by rw [← hR]
      _ = (εO / (2 * Λ) - E / Λ ^ 2) *
          ((1 + err) * Λ ^ 2) := by rw [mul_left_comm]
  have hden2 : 0 < (1 + err) * Λ ^ 2 := by
    have herrnn := herr0
    exact mul_pos (by linarith [herrnn]) (pow_pos hΛ 2)
  have hstep : (3 / 8) * εO / Λ ^ 2 ≤
      (εO / 2 - E / Λ) / ((1 + err) * Λ ^ 2) := by
    rw [div_le_div_iff₀ (pow_pos hΛ 2) hden2]
    have hmul := mul_le_mul_of_nonneg_right hkey (sq_nonneg Λ)
    convert hmul using 1 <;> ring
  calc (3 / 8) * εO / Λ ^ 2
      ≤ (εO / 2 - E / Λ) / ((1 + err) * Λ ^ 2) := hstep
    _ = (εO / (2 * Λ) - E / Λ ^ 2) / ((1 + err) * Λ) := heq
    _ ≤ gN - gO := hquot

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
