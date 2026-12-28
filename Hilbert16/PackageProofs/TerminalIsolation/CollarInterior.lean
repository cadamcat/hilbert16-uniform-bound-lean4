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
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Rooms
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.Retest.FormalArray
/-!
# The last collar lies in the terminal coupled interior

The nested contours place the entire last collar above every preceding
join. Its normalized coefficient difference is the empty isolation jet
throughout that collar.
Source: 03-separation.tex:435–475,1065–1116; 02-flags.tex:581–634.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem terminalCollar_mem_interior {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (p : Fin m)
    {z : ℂ} (hz : z ∈ (geometry.room sign p).collar) :
    z ∈ coupledInterior geometry sign p p ∧ z ∈ coupledDomain geometry sign p := by
  have huStart : (geometry.room sign p).start < z.re := hz.1.1
  have huCommon : geometry.commonStart < z.re := by
    rw [geometry.common_start] at huStart
    exact huStart
  have htop : signedHeight sign z < (geometry.room sign p).good z.re +
      (geometry.room sign p).collarWidth z.re := by
    have hright := (abs_lt.mp hz.2).2
    linarith
  have hbelowSide : signedHeight sign z < (geometry.room sign p).side z.re := by
    have hord := (geometry.room sign p).ordered z.re huStart
    have hsw := (geometry.room sign p).side_positive z.re huStart
    linarith
  have hinterior : z ∈ coupledInterior geometry sign p p := by
    refine ⟨hz.1, ?_, fun h => absurd h (lt_irrefl p)⟩
    intro hpos
    let prev : Fin m := ⟨p.val - 1, by omega⟩
    have hprevval : prev.val = p.val - 1 := rfl
    have hnextval : prev.val + 1 = p.val := by omega
    have hnext : prev.val + 1 < m := by rw [hnextval]; exact p.isLt
    have hsucc : (⟨prev.val + 1, hnext⟩ : Fin m) = p := Fin.ext hnextval
    have hstartPrev : (geometry.room sign prev).start < z.re := by
      rw [geometry.common_start]
      exact huCommon
    have hprevOrdered := (geometry.room sign prev).ordered z.re hstartPrev
    have hprevSideWidth := (geometry.room sign prev).side_positive z.re hstartPrev
    have hcont := geometry.contours_nested sign prev hnext z.re huCommon
    rw [hsucc] at hcont
    have hlow : (geometry.room sign p).good z.re -
        (geometry.room sign p).collarWidth z.re < signedHeight sign z := by
      have hleft := (abs_lt.mp hz.2).1
      linarith
    linarith [hprevOrdered.2.1]
  refine ⟨hinterior, p, le_rfl, hz.1, ?_⟩
  simpa only [lt_self_iff_false, ite_false] using hbelowSide

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m}

theorem terminalCollar_difference_eq_jet (G : SelectedCoupledPrefix V p ell)
    (sign : Bool) (a : ℝ) (last : p.val + 1 = m)
    (lf : Fin k) (hlf : F.freeNode lf = p)
    {Ω : Set ℂ}
    (S : FormulaEvaluation (G.evaluation ()) (childIsolationFormula C sign p ell a) Ω)
    (hcoeff : G.request.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell p a)).domain)
    {z : ℂ} (hz : z ∈ ((terminalNarrowing G.test.geometry p last).geometry.room sign p).collar)
    (hwin : G.test.InWindow G.coupled.bounds.threshold z.re) (hΩ : z ∈ Ω) :
    (G.coupled.packet () sign).value z * terminalNormalizer G.test.path lf a z -
      (C.coefficient sign (Function.update ell p a)).value (G.test.ordinary.value z) =
      S.jet [] z := by
  have hzold := terminalNarrowRoom_collar_subset G.test.geometry p sign p hz
  obtain ⟨hinterior, hcoupled⟩ := terminalCollar_mem_interior G.test.geometry sign p hzold
  exact (terminalIsolation_jet_nil_eq_difference G sign a last lf hlf S hcoeff
    hΩ hinterior hcoupled hwin).symm

end Hilbert16.PackageProofs.TerminalIsolation
