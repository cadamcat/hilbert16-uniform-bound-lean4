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
import Hilbert16.PackageProofs.TerminalIsolation.BoundaryValues
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Domains
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Rooms
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.Retest.FormalArray
/-!
# The ordinary terminal boundary value on the actual good contour

The narrower collar keeps the original good contour. Its normalized value
minus the ordinary coefficient is the empty isolation jet there.
Source: 03-separation.tex:1065–1147,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem goodContour_mem_collar {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (p : Fin m)
    {u : ℝ} (hu : (geometry.room sign p).start < u) :
    atHeight sign u ((geometry.room sign p).good u) ∈ (geometry.room sign p).collar := by
  obtain ⟨hroom, hheight, _⟩ := goodContour_mem_room geometry sign p hu
  refine ⟨hroom, ?_⟩
  change |signedHeight sign (atHeight sign u ((geometry.room sign p).good u)) -
    (geometry.room sign p).good (atHeight sign u ((geometry.room sign p).good u)).re| < _
  have hre : (atHeight sign u ((geometry.room sign p).good u)).re = u := by simp [atHeight]
  rw [hre, hheight, sub_self, abs_zero]
  exact (geometry.room sign p).collar_positive u hu

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m}

theorem terminalGoodContour_difference_eq_jet (G : SelectedCoupledPrefix V p ell)
    (sign : Bool) (a : ℝ) (last : p.val + 1 = m)
    (lf : Fin k) (hlf : F.freeNode lf = p)
    {Ω : Set ℂ}
    (S : FormulaEvaluation (G.evaluation ()) (childIsolationFormula C sign p ell a) Ω)
    (hcoeff : G.request.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell p a)).domain)
    {u : ℝ} (hu : G.test.geometry.commonStart < u)
    (hwin : G.test.InWindow G.coupled.bounds.threshold u)
    (hΩ : atHeight sign u
      (((terminalNarrowing G.test.geometry p last).geometry.room sign p).good u) ∈ Ω) :
    let z := atHeight sign u
      (((terminalNarrowing G.test.geometry p last).geometry.room sign p).good u)
    (G.coupled.packet () sign).value z * terminalNormalizer G.test.path lf a z -
      (C.coefficient sign (Function.update ell p a)).value (G.test.ordinary.value z) =
      S.jet [] z := by
  let N := terminalNarrowing G.test.geometry p last
  have huOld : (G.test.geometry.room sign p).start < u := by
    rw [G.test.geometry.common_start]
    exact hu
  have hgood : (N.geometry.room sign p).good u = (G.test.geometry.room sign p).good u :=
    congrFun (terminalNarrowRoom_good G.test.geometry p sign p) u
  apply (terminalIsolation_jet_nil_eq_difference G sign a last lf hlf S hcoeff
    hΩ ?_ ?_ (by simpa [atHeight] using hwin)).symm
  · rw [hgood]
    exact goodContour_mem_terminalInterior G.test.geometry sign p huOld
  · rw [hgood]
    exact (goodContour_mem_terminalDomain G.test.geometry sign p hu).1

end Hilbert16.PackageProofs.TerminalIsolation
