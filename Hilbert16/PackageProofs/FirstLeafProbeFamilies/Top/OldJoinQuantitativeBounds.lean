import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoupledPieceGrowth
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.JoinSourceDecay
/-!
# The common error bound on each original coupled join

Positive join costs allow the common precision and prefactor to replace
those of each member. Actual adjacent pieces and the original readiness
condition are retained.
Source: 03-separation.tex:270–294,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The family's actual positive precision and common bound control each
adjacent defect on the entire ready original collar. -/
theorem probe_coupled_join_error_uniform
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} (G : CoupledFamily A E p ell)
    (i : ι) (sign : Bool) (j j' : Fin m) (hj : j < p) (hj' : j' ≤ p)
    (hstep : j'.val = j.val + 1) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).collar)
    (hready : (A.test i).InWindow G.bounds.threshold z.re) :
    ‖((G.packet i sign).piece j hj.le).jet [] z -
        ((G.packet i sign).piece j' hj').jet [] z‖ ≤
      G.commonBound * Real.exp (-G.sourcePrecision * (A.test i).path.joinCost j z.re) := by
  have hidx : (⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ : Fin m) = j' :=
    Fin.ext hstep.symm
  cases hidx
  have hcost : 0 ≤ (A.test i).path.joinCost j z.re :=
    div_nonneg (Real.exp_pos _).le
      ((A.test i).geometry.rates_positive sign j z.re hz.1.1).le
  have h := (G.packet i sign).join_error j hj z hz hready
  exact h.trans (mul_le_mul (G.join_constant i sign)
    (Real.exp_le_exp.mpr (by
      have hprecision := G.join_precision i sign
      nlinarith)) (Real.exp_pos _).le G.commonBound_positive.le)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
