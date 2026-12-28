import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
/-!
# Branch readings: `tube_open`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε} {ρ₁ ρ₂ M₁ C₁ : ℝ} {ω₀ : Space N.factor.ordinaryCount} {ζ₀ : ℝ}

namespace ZeroLinearization

variable (L : ZeroLinearization N.factor.field.value N.profiles.clockPower (complexify ω₀) ζ₀
  ρ₁ ρ₂ M₁ C₁)

/-
Proof sketch:
`L.root_analytic` makes `w ↦ L.rRoot w` continuous on the open set
`{‖argOrd w - ω₀‖ < ρ₁ ∧ ‖argProf w‖ < ρ₁}` (via `complexify_mem_baseBoxC`,
`AnalyticAt.continuousAt`, `Complex.continuous_re`, continuity of `complexify`).
`profRad ≤ ρ₁/2 < ρ₁` and `t ≤ ρ₁`, so `tube t` is the intersection of that open
set with preimages of open sets under continuous maps (`ContinuousOn.isOpen_inter_preimage`).
-/
/-- The tubes are open. Source: continuity of the root. -/
theorem tube_open (hC₁ : 1 ≤ C₁) {t : ℝ} (ht : t ≤ ρ₁) : IsOpen (L.tube t) := by
  let U : Set (Space (N.factor.ordinaryCount + N.profiles.count + 1)) :=
    {w | ‖argOrd w - ω₀‖ < ρ₁ ∧ ‖argProf w‖ < ρ₁}
  let G : Space (N.factor.ordinaryCount + N.profiles.count + 1) → ℝ :=
    fun w => |w (Fin.last _) - L.rRoot w|
  have hOrdPi : Continuous (fun w : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
      argOrd w) := by
    unfold argOrd
    exact continuous_pi fun i => continuous_apply _
  have hProfPi : Continuous (fun w : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
      argProf w) := by
    unfold argProf
    exact continuous_pi fun i => continuous_apply _
  have hOrd : Continuous (fun w : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
      ‖argOrd w - ω₀‖) := continuous_norm.comp (hOrdPi.sub continuous_const)
  have hProf : Continuous (fun w : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
      ‖argProf w‖) := continuous_norm.comp hProfPi
  have hU : IsOpen U := by
    dsimp [U]
    exact (isOpen_lt hOrd continuous_const).inter (isOpen_lt hProf continuous_const)
  have hcomplexify : Continuous (@complexify (N.factor.ordinaryCount + N.profiles.count + 1)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hroot : ContinuousOn (fun w : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
      L.rRoot w) U := by
    change ContinuousOn (fun w => (L.root (complexify w)).re) U
    have hmap : MapsTo complexify U (baseBoxC (complexify ω₀) ρ₁) := by
      intro w hw
      exact complexify_mem_baseBoxC hw.1 hw.2
    have hrootC : ContinuousOn (fun w => L.root (complexify w)) U :=
      L.root_analytic.continuousOn.comp hcomplexify.continuousOn hmap
    exact (Complex.continuous_re.continuousOn (s := Set.univ)).comp hrootC
      (by intro w hw; simp)
  have hlast : ContinuousOn (fun w : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
      w (Fin.last _)) U := (continuous_apply _).continuousOn
  have hG : ContinuousOn G U := by
    dsimp [G]
    exact (hlast.sub hroot).abs
  have hGapOpen : IsOpen (U ∩ G ⁻¹' Set.Iio (ρ₂ / 2)) :=
    hG.isOpen_inter_preimage hU isOpen_Iio
  have hOrdOpen : IsOpen {w : Space (N.factor.ordinaryCount + N.profiles.count + 1) |
      ‖argOrd w - ω₀‖ < t} := isOpen_lt hOrd continuous_const
  have hProfOpen : IsOpen {w : Space (N.factor.ordinaryCount + N.profiles.count + 1) |
      ‖argProf w‖ < profRad ρ₁ ρ₂ C₁} := isOpen_lt hProf continuous_const
  let V : Set (Space (N.factor.ordinaryCount + N.profiles.count + 1)) :=
    ((U ∩ G ⁻¹' Set.Iio (ρ₂ / 2)) ∩ {w | ‖argOrd w - ω₀‖ < t}) ∩
      {w | ‖argProf w‖ < profRad ρ₁ ρ₂ C₁}
  have hV : IsOpen V := by
    dsimp [V]
    exact (hGapOpen.inter hOrdOpen).inter hProfOpen
  have hEq : L.tube t = V := by
    ext w
    change (‖argOrd w - ω₀‖ < t ∧ ‖argProf w‖ < profRad ρ₁ ρ₂ C₁ ∧
        |w (Fin.last _) - L.rRoot w| < ρ₂ / 2) ↔
      (((‖argOrd w - ω₀‖ < ρ₁ ∧ ‖argProf w‖ < ρ₁) ∧
        |w (Fin.last _) - L.rRoot w| < ρ₂ / 2) ∧
        ‖argOrd w - ω₀‖ < t) ∧ ‖argProf w‖ < profRad ρ₁ ρ₂ C₁
    constructor
    · rintro ⟨hOrd', hProf', hGap⟩
      have hρ₁ : 0 < ρ₁ := lt_of_le_of_lt (norm_nonneg _) (lt_of_lt_of_le hOrd' ht)
      have hprofRad : profRad ρ₁ ρ₂ C₁ ≤ ρ₁ := by
        dsimp [profRad]
        calc
          min (ρ₁ / 2) (ρ₂ / (2 * C₁)) ≤ ρ₁ / 2 := min_le_left _ _
          _ ≤ ρ₁ := by linarith
      exact ⟨⟨⟨⟨hOrd'.trans_le ht, lt_of_lt_of_le hProf' hprofRad⟩, hGap⟩,
        hOrd'⟩, hProf'⟩
    · rintro ⟨⟨⟨⟨hOrdBase, hProfBase⟩, hGap⟩, hOrd'⟩, hProf'⟩
      exact ⟨hOrd', hProf', hGap⟩
  rw [hEq]
  exact hV

end ZeroLinearization

end Hilbert16.BoxKernels
