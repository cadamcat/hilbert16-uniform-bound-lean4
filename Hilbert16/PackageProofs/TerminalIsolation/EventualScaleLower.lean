import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Root
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.CollarScaleLower
/-!
# A positive scale comparison on the eventual native collar

Source: 03-separation.tex:1080–1094.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem exists_terminal_collar_scale_lower {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (sign : Bool) :
    ∃ margin left : ℝ, 0 < margin ∧ G.test.path.start < left ∧
      ∀ z, z ∈ (G.test.geometry.room sign p).collar → left < z.re →
        0 ≤ G.test.path.joinCost p z.re ∧
        margin * G.test.path.joinCost p z.re ≤
          ((G.test.geometry.determination sign p).scale p z).re := by
  have error_small : ∀ᶠ u in atTop, G.test.geometry.error.value u ≤ (1 : ℝ) / 100 :=
    G.test.geometry.error.tends_zero.eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))
  obtain ⟨errorStart, herror⟩ := eventually_atTop.mp error_small
  let left := max errorStart G.test.path.start + 1
  have hleftError : errorStart < left := by
    dsimp [left]
    linarith [le_max_left errorStart G.test.path.start]
  have hleftPath : G.test.path.start < left := by
    dsimp [left]
    linarith [le_max_right errorStart G.test.path.start]
  let margin := Real.exp (-(1 / 100 : ℝ)) * G.test.geometry.epsilon p / 2
  have hmargin : 0 < margin :=
    div_pos (mul_pos (Real.exp_pos _) (G.test.geometry.epsilon_positive p)) (by norm_num)
  refine ⟨margin, left, hmargin, hleftPath, ?_⟩
  intro z hz hzleft
  have herrorZ := herror z.re (hleftError.trans hzleft).le
  have hrate := G.test.geometry.rates_positive sign p z.re hz.1.1
  have hthin := terminalQuarterCollarThin (G.test.path.rate p z.re)
    (G.test.geometry.epsilon p) ((G.test.geometry.room sign p).collarWidth z.re)
    (G.test.geometry.error.value z.re) hrate (G.test.geometry.epsilon_positive p).le
    (G.test.geometry.error.nonnegative z.re) herrorZ
    (G.test.geometry.collar_width_quarter sign p z.re hz.1.1)
  have hscale := terminalCollarScale_re_lower G.test.geometry sign p z hz hthin
  have hjoin : 0 ≤ G.test.path.joinCost p z.re := by
    change 0 ≤ Real.exp (G.test.path.referenceLog p z.re) / G.test.path.rate p z.re
    exact div_nonneg (Real.exp_pos _).le hrate.le
  have hmarginLe : margin ≤
      Real.exp (-G.test.geometry.error.value z.re) * G.test.geometry.epsilon p / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [herrorZ])) (G.test.geometry.epsilon_positive p).le
  refine ⟨hjoin, ?_⟩
  calc
    _ ≤ (Real.exp (-G.test.geometry.error.value z.re) * G.test.geometry.epsilon p / 2) *
        G.test.path.joinCost p z.re := mul_le_mul_of_nonneg_right hmarginLe hjoin
    _ = Real.exp (-G.test.geometry.error.value z.re) * G.test.geometry.epsilon p *
        G.test.path.joinCost p z.re / 2 := by ring
    _ ≤ _ := hscale

end Hilbert16.PackageProofs.TerminalIsolation
