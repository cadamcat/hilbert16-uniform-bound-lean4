import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.CollarInterior
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Rooms
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.Retest.FormalArray
/-!
# A uniform bound on the actual normalized terminal collar

The finite compact ordinary room bounds the selected coefficient. The
normalized isolation error and positive join cost then bound the full
normalized coupled value throughout the collar.
Source: 03-separation.tex:435–475,1065–1116,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m}

theorem terminalCollar_normalized_norm_le (G : SelectedCoupledPrefix V p ell)
    (sign : Bool) (a : ℝ) (last : p.val + 1 = m)
    (lf : Fin k) (hlf : F.freeNode lf = p)
    {Ω : Set ℂ}
    (S : FormulaEvaluation (G.evaluation ()) (childIsolationFormula C sign p ell a) Ω)
    (hcoeff : G.request.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell p a)).domain)
    (constant precision coefficientBound left : ℝ)
    (hconstant : 0 ≤ constant) (hprecision : 0 ≤ precision)
    (hdom : ∀ z, z ∈ ((terminalNarrowing G.test.geometry p last).geometry.room sign p).collar →
      left < z.re → G.test.InWindow G.coupled.bounds.threshold z.re ∧ z ∈ Ω)
    (hcoefficient : ∀ z,
      z ∈ ((terminalNarrowing G.test.geometry p last).geometry.room sign p).collar →
      ‖(C.coefficient sign (Function.update ell p a)).value (G.test.ordinary.value z)‖ ≤ coefficientBound)
    (hIso : ∀ z,
      z ∈ ((terminalNarrowing G.test.geometry p last).geometry.room sign p).collar →
      left < z.re → ‖S.jet [] z‖ ≤ constant * Real.exp (-precision * G.test.path.joinCost p z.re)) :
    ∀ z, z ∈ ((terminalNarrowing G.test.geometry p last).geometry.room sign p).collar →
      left < z.re →
      ‖(G.coupled.packet () sign).value z * terminalNormalizer G.test.path lf a z‖ ≤
        constant + coefficientBound := by
  intro z hz hzleft
  have hzold := terminalNarrowRoom_collar_subset G.test.geometry p sign p hz
  have hjoin : 0 ≤ G.test.path.joinCost p z.re := by
    change 0 ≤ Real.exp (G.test.path.referenceLog p z.re) / G.test.path.rate p z.re
    exact div_nonneg (Real.exp_pos _).le
      (G.test.geometry.rates_positive sign p z.re hzold.1.1).le
  have hexp : Real.exp (-precision * G.test.path.joinCost p z.re) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hprecision) hjoin
  have herror : ‖S.jet [] z‖ ≤ constant := by
    exact (hIso z hz hzleft).trans (by simpa using mul_le_mul_of_nonneg_left hexp hconstant)
  have hdiff := terminalCollar_difference_eq_jet G sign a last lf hlf S hcoeff hz
    (hdom z hz hzleft).1 (hdom z hz hzleft).2
  have hvalue : (G.coupled.packet () sign).value z * terminalNormalizer G.test.path lf a z =
      S.jet [] z + (C.coefficient sign (Function.update ell p a)).value (G.test.ordinary.value z) := by
    rw [← hdiff]
    ring
  rw [hvalue]
  exact (norm_add_le _ _).trans (add_le_add herror (hcoefficient z hz))

end Hilbert16.PackageProofs.TerminalIsolation
