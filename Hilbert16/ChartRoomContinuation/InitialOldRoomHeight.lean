import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerSourceCosines
/-! # The angular range of the original chart rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation

/-- Every point of an original chart room is within twice the reciprocal
rate on a column with small angular error. Positive heights stay in the
cosine component selected by the good contour; the root lower edge
controls negative heights. Source: `02-flags.tex:581–630`, `03-separation.tex:115–120`. -/
theorem initialOldRoom_height_le_two_div_rate
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {sign : Bool} {j : Fin m} {z : ℂ} (inside : z ∈ (T.geometry.room sign j).domain)
    (error : T.geometry.error.value z.re ≤ 1 / 100) :
    |z.im| ≤ 2 / T.path.rate j z.re := by
  let G := T.geometry
  let v := signedHeight sign z
  have realHeight : |v| = |z.im| := by
    change |signedHeight sign z| = |z.im|
    cases sign <;> simp [signedHeight, lateralSign]
  have positiveRate := G.rates_positive sign j z.re inside.1
  rw [← realHeight]
  by_cases positive : 0 ≤ v
  · have inSlice : atHeight sign z.re v ∈ (G.room sign j).domain := by
      simpa only [v, atHeight_signedHeight] using inside
    have phase := signedPhase_lt_pi_div_two G inSlice (le_refl j) (error.trans_lt (by norm_num))
    have imaginary := G.angular_imaginary sign j j (atHeight sign z.re v) (le_refl j) inSlice
    rw [atHeight_re, atHeight_im] at imaginary
    have absolute : |lateralSign sign * v| = v := by
      have hsign : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
      rw [abs_mul, hsign, one_mul, abs_of_nonneg positive]
    rw [absolute] at imaginary
    have phaseLower : (1 - G.error.value z.re) * (v * T.path.rate j z.re) ≤
        signedPhase G sign j j z.re v := by
      obtain ⟨low, high⟩ := abs_le.mp imaginary
      unfold signedPhase
      cases sign <;> simp only [lateralSign, Bool.false_eq_true, ↓reduceIte] at low high ⊢ <;> nlinarith
    have errorPay := mul_le_mul_of_nonneg_right error (mul_nonneg positive positiveRate.le)
    rw [abs_of_nonneg positive, le_div_iff₀ positiveRate]
    nlinarith [Real.pi_lt_d2]
  · have root : j.val = 0 := by
      by_contra nonroot
      exact positive (signedHeight_positive_of_nonroot G (by omega) inside).le
    rw [abs_of_neg (lt_of_not_ge positive)]
    have rootBound := rooms.2.2.2 sign j root z.re inside.1
    have lower := inside.2.1
    have radius : 0 < 1 / T.path.rate j z.re := div_pos one_pos positiveRate
    rw [← mul_one_div]
    linarith

#print axioms initialOldRoom_height_le_two_div_rate

end Hilbert16.FramePolynomial.ChartRoomAssembly
