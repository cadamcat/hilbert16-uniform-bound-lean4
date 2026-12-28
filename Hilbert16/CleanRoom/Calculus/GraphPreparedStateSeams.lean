import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SeamCutoffs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphPreparedSeamWidth
import Hilbert16.Separation.StateSeams
/-! # The prepared cutoff on the literal graph state's seams -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b}

/-- The selected upper seam uses the lower quantitative width of the
original collar. Its value has the required two pins independent of the
choice of later threshold controlling the derivative loss.
Source: 02-flags.tex:581–597; 03-separation.tex:270–294,379–411. -/
def graphPreparedStateSeams (T : PacketTest F n b R) (H : RateThreshold m) (p : Fin m)
    (loss : VanishingModulus)
    (paid : ∀ sign (j : Fin m), j < p → ∀ z, z ∈ (T.geometry.room sign j).collar →
      H.Ready T.path z.re → ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
      let w := fun u => T.geometry.epsilon j / (T.geometry.constant * (T.path.rate j u) ^ 2)
      logPlusNorm (fderiv ℝ (seamCutoffValue sign (fun u => (T.geometry.room sign j).good u + w u / 4)
        (fun u => w u / 2)) z direction) ≤ loss.value z.re * T.path.joinCost j z.re) :
    StateSeams T H p := by
  let w (j : Fin m) (u : ℝ) := T.geometry.epsilon j / (T.geometry.constant * (T.path.rate j u) ^ 2)
  have widthPositive sign j u (past : (T.geometry.room sign j).start < u) : 0 < w j u :=
    div_pos (T.geometry.epsilon_positive j)
      (mul_pos T.geometry.constant_positive (pow_pos (T.geometry.rates_positive sign j u past) 2))
  let rule (sign : Bool) (j : Fin m) : SeamCutoff (T.geometry.room sign j).collar := {
      value := seamCutoffValue sign (fun u => (T.geometry.room sign j).good u + w j u / 4)
        (fun u => w j u / 2)
      smooth := (preparedSeam_on_graphRoom T.geometry sign j).1.mono (fun _ h => h.1.1)
      real_range := fun z _ => seamCutoffValue_mem_real_Icc sign _ _ z }
  refine ⟨fun sign j _ => rule sign j, ?_, ?_, loss, paid⟩
  · intro sign j earlier z inside left
    apply seamCutoffValue_eq_zero_of_le (sign := sign)
      (g := fun u => (T.geometry.room sign j).good u + w j u / 4) (w := fun u => w j u / 2)
      (z := z) (half_pos (widthPositive sign j z.re inside.1.1))
    change signedHeight sign z ≤ (T.geometry.room sign j).good z.re + w j z.re / 4 - (w j z.re / 2) / 2
    linarith
  · intro sign j earlier z inside right
    apply seamCutoffValue_eq_one_of_le (sign := sign)
      (g := fun u => (T.geometry.room sign j).good u + w j u / 4) (w := fun u => w j u / 2)
      (z := z) (half_pos (widthPositive sign j z.re inside.1.1))
    change (T.geometry.room sign j).good z.re + w j z.re / 4 + (w j z.re / 2) / 2 ≤ signedHeight sign z
    have width : w j z.re ≤ (T.geometry.room sign j).collarWidth z.re :=
      T.geometry.collar_width_lower sign j z.re inside.1.1
    linarith

#print axioms graphPreparedStateSeams

end Hilbert16.CleanRoom
