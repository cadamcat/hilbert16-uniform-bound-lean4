import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceEnvelope.Top.BelowGoodRatio
import Hilbert16.PackageProofs.SourceEnvelope.Top.BelowGoodTail
import Hilbert16.PackageProofs.SourceRatios.PointCutoffLog
/-!
# Uniform tail levels for outer side expressions

Source: 03-separation.tex:632–700.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A gap level giving any prescribed later real-part tolerance below good. -/
theorem exists_point_tail_level (Q : CoupledQuantitativeControl G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 1 ≤ T ∧
      ∀ i sign (j child l : Fin m) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).domain → j ≤ child → child < l →
        0 ≤ signedHeight sign z →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re →
        (A.test i).geometry.error.value z.re ≤ 1 / 2 →
        T ≤ (A.test i).path.referenceLog child z.re - (A.test i).path.referenceLog l z.re →
        (((A.test i).geometry.determination sign j).scale l z).re ≤
          δ * (((A.test i).geometry.determination sign j).scale child z).re := by
  obtain ⟨e, he, hepsilon⟩ := exists_common_epsilon_lower Q
  let K := 2 * A.commonBound / e
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) A.commonBound_positive.le) he.le
  obtain ⟨T, hT1, hT⟩ := exists_exp_gap_polynomial_small
    A.commonBound K Q.polylogPower A.commonBound_positive hK hδ
  refine ⟨T, hT1, ?_⟩
  intro i sign j child l z hz hjchild hchildl hheight hgood herror hgap
  let P := (A.test i).path
  let geometry := (A.test i).geometry
  let g := P.referenceLog child z.re - P.referenceLog l z.re
  let r := P.rate child z.re - P.rate l z.re
  have hg : T ≤ g := hgap
  have hg1 : 1 ≤ g := hT1.trans hg
  have hg0 : 0 ≤ g := zero_le_one.trans hg1
  have hlog := Real.log_nonneg hg1
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log g by linarith) (Q.polylog_bound i)
  have hrate := (geometry.real_gap_bounds sign j child l z.re hz.1 hchildl).2
  have hrate' : r ≤ A.commonBound * g * (1 + Real.log g) ^ Q.polylogPower := by
    calc
      _ ≤ geometry.constant * g * (1 + Real.log g) ^ geometry.polylogPower := hrate
      _ ≤ A.commonBound * g * (1 + Real.log g) ^ geometry.polylogPower :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (A.geometry_bound i) hg0)
          (pow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hg0)
  have hscalar := hT g r hg hrate'
  have hr : 0 ≤ r := sub_nonneg.mpr (geometry.real_rate_order sign j child l z.re hz.1 hchildl).le
  have heps : e ≤ geometry.epsilon j := hepsilon i j
  have hfactor : 2 * geometry.constant / geometry.epsilon j ≤ K := by
    calc
      _ ≤ 2 * A.commonBound / geometry.epsilon j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (A.geometry_bound i) (by norm_num))
          (geometry.epsilon_positive j).le
      _ ≤ K := div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) A.commonBound_positive.le) he heps
  have herror1 : geometry.error.value z.re < 1 := lt_of_le_of_lt herror (by norm_num)
  have hraw := realPart_le_mul_gap_factor_of_below geometry hz hjchild hchildl hheight hgood herror1
  have hcost : Real.exp (-g + 2 * geometry.error.value z.re) *
      (1 + (2 * geometry.constant / geometry.epsilon j) * r) ≤ δ := by
    calc
      _ ≤ Real.exp (-g + 2) * (1 + K * r) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hfactor hr))
          (add_nonneg zero_le_one (mul_nonneg
            (div_nonneg (mul_nonneg (by norm_num) geometry.constant_positive.le)
              (geometry.epsilon_positive j).le) hr)) (Real.exp_pos _).le
      _ ≤ δ := hscalar
  have hretained := geometry.retained_buffer sign j child z hjchild hz
  have hf := geometry.reference_positive sign j child z.re hz.1
  have hx : 0 ≤ ((geometry.determination sign j).scale child z).re :=
    (div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)).trans hretained
  exact hraw.trans (mul_le_mul_of_nonneg_right hcost hx)

end Hilbert16.PackageProofs.SourceRatios
