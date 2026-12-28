import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalCauchyWindows.ClosedValue
import Hilbert16.PackageProofs.TerminalCauchyWindows.CoordinateData
/-!
# Lateral angles of the last free logarithm

On either last good contour the signed angle is between zero and π/2.
Its cosine is the fixed contour parameter divided by the exponential
last rate, so a logarithmic threshold gives any prescribed angular slack.
Source: 03-separation.tex:1178–1186; 02-flags.tex:581–597.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalCauchyWindows

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
  {Q : SelectedCoupledPrefix V p ell} {earlier : EarlierTerminalZero Q a}

/-- A logarithmic lower bound on the real parameter places the last good
contour's actual free logarithm within the prescribed signed angular slack.
Source: 03-separation.tex:1178–1186; 02-flags.tex:581–597. -/
theorem terminal_lateral_angle_bound (I : TerminalIsolation Q a last earlier)
    (sign : Bool) {u δ : ℝ} (hu : I.left < u) (hδ : 0 < δ)
    (hδlt : δ < Real.pi / 2)
    (hlog : Real.log (I.narrowing.geometry.epsilon p / Real.sin δ) ≤ u) :
    |(I.next.test.path.freeLog
      (atHeight sign u ((I.narrowing.geometry.room sign p).good u)) I.lastFree).im -
        lateralSign sign * (Real.pi / 2)| ≤ δ := by
  let G := I.narrowing.geometry
  let P := I.next.test.path
  let w := atHeight sign u ((G.room sign p).good u)
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have he_pos := G.epsilon_positive p
  have hdiv_pos : 0 < G.epsilon p / Real.sin δ := div_pos he_pos hsin_pos
  have hcommon_lt_u : G.commonStart < u := terminal_commonStart_lt_left I hu
  have hroom_start : (G.room sign p).start < u := by
    rwa [G.common_start sign p]
  have hw_room : w ∈ (G.room sign p).domain := good_height_mem_band (G.room sign p) hroom_start
  have hw_det := G.domain_inside sign p hw_room
  have hfree := (G.determination sign p).free_identity w hw_det I.lastFree
  rw [I.last_free] at hfree
  have hcoord_eq : I.next.test.path.freeLog w I.lastFree =
      (G.determination sign p).logarithm p w := hfree.symm
  have hrate_exp : P.rate p u = Real.exp u := terminal_last_rate_eq_exp I hu
  set Im := (I.next.test.path.freeLog w I.lastFree).im with hIm_def
  set θ := lateralSign sign * Im with hθ_def
  have hIm_eq : Im = ((G.determination sign p).logarithm p (atHeight sign u ((G.room sign p).good u))).im := by
    simp only [hIm_def, hcoord_eq, w]
  have hθ_eq : θ = lateralSign sign * ((G.determination sign p).logarithm p (atHeight sign u ((G.room sign p).good u))).im := by
    simp only [hθ_def, hIm_eq]
  have hphase := G.good_phase sign p u hroom_start
  have hθ_pos : 0 < θ := by rw [hθ_eq]; exact hphase.1
  have hθ_lt_pi2 : θ < Real.pi / 2 := by rw [hθ_eq]; exact hphase.2
  have hcos_θ : Real.cos θ = Real.cos Im := by
    cases sign
    · simp only [hθ_def, lateralSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, Real.cos_neg]
    · simp only [hθ_def, lateralSign, ↓reduceIte, one_mul]
  have hgood_eq := G.good_equation sign p u hroom_start
  have hcos_Im : Real.cos Im = G.epsilon p / P.rate p u := by
    simpa only [hIm_eq] using hgood_eq
  rw [hrate_exp] at hcos_Im
  rw [hcos_Im] at hcos_θ
  have hexp_C : Real.exp (Real.log (G.epsilon p / Real.sin δ)) ≤ Real.exp u :=
    Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hdiv_pos] at hexp_C
  have hcos_le_sin : Real.cos θ ≤ Real.sin δ := by
    rw [hcos_θ, div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hsin_pos] at hexp_C
    linarith
  have hsin_sub : Real.sin (Real.pi / 2 - θ) = Real.cos θ := Real.sin_pi_div_two_sub θ
  have hsin_le : Real.sin (Real.pi / 2 - θ) ≤ Real.sin δ := by
    rwa [hsin_sub]
  have hmem1 : Real.pi / 2 - θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [hθ_pos, hθ_lt_pi2, Real.pi_pos]
  have hmem2 : δ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [hδ, hδlt, Real.pi_pos]
  have hsub_le_δ0 : Real.pi / 2 - θ ≤ δ :=
    (Real.strictMonoOn_sin.le_iff_le hmem1 hmem2).mp hsin_le
  have hdiff_pos : 0 < Real.pi / 2 - θ := by linarith
  have habs_diff : |θ - Real.pi / 2| = Real.pi / 2 - θ := by
    rw [abs_sub_comm, abs_of_pos hdiff_pos]
  have habs_le_δ0 : |θ - Real.pi / 2| ≤ δ := by
    rw [habs_diff]
    exact hsub_le_δ0
  have hsign_eq : |Im - lateralSign sign * (Real.pi / 2)| = |θ - Real.pi / 2| := by
    cases sign
    · simp only [hθ_def, lateralSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, sub_neg_eq_add]
      have : -Im - Real.pi / 2 = -(Im + Real.pi / 2) := by ring
      rw [this, abs_neg]
    · simp only [hθ_def, lateralSign, ↓reduceIte, one_mul]
  rw [hsign_eq]
  exact habs_le_δ0

end Hilbert16.PackageProofs.TerminalCauchyWindows
