import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SeamCutoffs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphJoinReferenceLoss
import Hilbert16.CleanRoom.Calculus.GraphPreparedSeamLoss
import Hilbert16.CleanRoom.Calculus.GraphPreparedStateSeams
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.StateSeams
/-! # The prepared graph seams with one common vanishing loss -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The selected differentiated graph bounds give the prepared upper seams
on all the actual tests. Both their value formula and their common
vanishing loss are retained by a further restriction of readiness.
Source: 02-flags.tex:581–597; 03-separation.tex:270–294,379–411;
04-calculus.tex:101–127,972–1004. -/
theorem exists_graphPreparedStateSeams (B : DifferentiatedPacketBounds A E)
    (empty : [] ∈ R.derivatives) (angle : AngularParameters m)
    (rooms : ∀ i, (A.test i).InAngularRoomsAt angle) (epsPos : ∀ j, 0 < angle.epsilon j) :
    ∃ (H : RateThreshold m) (loss : VanishingModulus), CommonFar A H ∧
      (∀ u, loss.value u = Real.exp (-u)) ∧
      ∀ H' : RateThreshold m, (∀ e ∈ B.threshold.comparisons, e ∈ H'.comparisons) →
        (∀ e ∈ H.comparisons, e ∈ H'.comparisons) → ∀ p : Fin m,
        ∃ seams : ∀ i, StateSeams (A.test i) H' p,
          (∀ i, (seams i).loss = loss) ∧
          ∀ i sign (j : Fin m) (earlier : j < p),
            let T := A.test i
            let w := fun u => T.geometry.epsilon j / (T.geometry.constant * (T.path.rate j u) ^ 2)
            ((seams i).rule sign j earlier).value =
              seamCutoffValue sign (fun u => (T.geometry.room sign j).good u + w u / 4) (fun u => w u / 2) := by
  obtain ⟨H₁, d, named₁, dpos, derivative⟩ := exists_graphPreparedSeam_logDerivative B empty angle rooms epsPos
  obtain ⟨H₂, named₂, absorption⟩ := exists_graphJoin_referenceLoss A dpos.le
  let H : RateThreshold m := ⟨H₁.comparisons ++ H₂.comparisons⟩
  let loss : VanishingModulus := ⟨fun u => Real.exp (-u), fun _ => (Real.exp_pos _).le,
    Real.tendsto_exp_neg_atTop_nhds_zero⟩
  refine ⟨H, loss, named₁.append named₂, fun _ => rfl, ?_⟩
  intro H' first additional p
  have paid i sign j (_ : j < p) z (inside : z ∈ ((A.test i).geometry.room sign j).collar)
      (ready : H'.Ready (A.test i).path z.re) direction (dir : direction ∈ ({1, Complex.I} : Finset ℂ)) :
      let T := A.test i
      let w := fun u => T.geometry.epsilon j / (T.geometry.constant * (T.path.rate j u) ^ 2)
      logPlusNorm (fderiv ℝ (seamCutoffValue sign (fun u => (T.geometry.room sign j).good u + w u / 4)
        (fun u => w u / 2)) z direction) ≤ loss.value z.re * T.path.joinCost j z.re := by
    have cut := (A.test i).cut_le_re_of_mem_room inside.1
    have window : (A.test i).InWindow B.threshold z.re := ⟨cut, fun e he => ready e (first e he)⟩
    exact (derivative i sign j z inside.1 window (fun e he => ready e
      (additional e (List.mem_append_left _ he))) direction dir).trans
      (absorption i sign j z inside.1 (fun e he => ready e (additional e (List.mem_append_right _ he))))
  exact ⟨fun i => graphPreparedStateSeams (A.test i) H' p loss (paid i), fun _ => rfl,
    fun _ _ _ _ => rfl⟩

#print axioms exists_graphPreparedStateSeams

end Hilbert16.CleanRoom
