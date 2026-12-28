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
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.TerminalIsolation.FormulaReadings
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.OrdinaryProjection
import Hilbert16.PackageProofs.TerminalIsolation.PieceValues
import Hilbert16.PackageProofs.TerminalIsolation.TerminalRawJets
import Hilbert16.PackageProofs.TerminalIsolation.TransitionFormula
import Hilbert16.Retest.FormalArray
/-!
# The normalized terminal value and its ordinary coefficient

On the terminal interior the coupled value is its raw parent value. The
empty jet of the isolation formula is therefore the normalized coupled
value minus the actual ordinary coefficient, with the same selected lifts.
Source: 03-separation.tex:1065–1147,1226–1238; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m}

theorem terminalCoupledValue_eq_parent (G : SelectedCoupledPrefix V p ell)
    (sign : Bool) {z : ℂ}
    (hzInterior : z ∈ coupledInterior G.test.geometry sign p p)
    (hzCoupled : z ∈ coupledDomain G.test.geometry sign p)
    (hwin : G.test.InWindow G.coupled.bounds.threshold z.re)
    (hraw : z ∈ (G.evaluation ()).domain sign ⟨p.castSucc, prefixCoefficients ell p⟩) :
    (G.coupled.packet () sign).value z =
      ((G.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
  let piece := (G.coupled.packet () sign).piece p le_rfl
  have hnone (l : Fin m) : ¬ (p ≤ l ∧ l < p) := fun h => not_lt_of_ge h.1 h.2
  calc
    _ = piece.jet [] z :=
      (G.coupled.packet () sign).interior_identity p le_rfl z hzInterior hzCoupled hwin
    _ = _ := by
      rw [coupled_formula_jet_nil (G.evaluation ()) sign p p ell piece inter_subset_left ⟨hzInterior.1, hraw⟩]
      simp [hnone]

theorem terminalIsolation_jet_nil_eq_difference (G : SelectedCoupledPrefix V p ell)
    (sign : Bool) (a : ℝ) (last : p.val + 1 = m)
    (lf : Fin k) (hlf : F.freeNode lf = p) {Ω : Set ℂ}
    (S : FormulaEvaluation (G.evaluation ()) (childIsolationFormula C sign p ell a) Ω)
    (hcoeff : G.request.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell p a)).domain)
    {z : ℂ} (hz : z ∈ Ω)
    (hzInterior : z ∈ coupledInterior G.test.geometry sign p p)
    (hzCoupled : z ∈ coupledDomain G.test.geometry sign p)
    (hwin : G.test.InWindow G.coupled.bounds.threshold z.re) :
    S.jet [] z = (G.coupled.packet () sign).value z *
      terminalNormalizer G.test.path lf a z -
      (C.coefficient sign (Function.update ell p a)).value (G.test.ordinary.value z) := by
  have hzRoom : z ∈ (G.test.geometry.room sign p).domain := hzInterior.1
  have hlogAtom : PacketAtom.logarithm (C := C) sign p p ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hprefixAtom : PacketAtom.raw (C := C) sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hchildAtom : PacketAtom.raw (C := C) sign
      (PacketLabel.child p (prefixCoefficients ell p) a) ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  obtain ⟨v, hjet, hread⟩ := terminalFormula_word_at_atoms S hz []
  have hread0 (atom : PacketAtom C) (ha : atom ∈ (childIsolationFormula C sign p ell a).atoms) :
      v atom (G.test.input z) = (atom.evaluation (G.evaluation ())).jet [] z := by
    simpa only [complexIndependentJet] using hread atom ha []
  have hformula : S.jet [] z =
      Complex.exp ((a : ℂ) * Complex.exp (((G.evaluation ()).logarithm sign p p).jet [] z)) *
        ((G.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
        ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
    rw [hjet]
    change (childIsolationFormula C sign p ell a).eval v (G.test.input z) = _
    rw [terminalFormula_eval, hread0 _ hlogAtom, hread0 _ hprefixAtom, hread0 _ hchildAtom]
    rfl
  have hnormalizer : terminalNormalizer G.test.path lf a z =
      Complex.exp ((a : ℂ) * Complex.exp (((G.evaluation ()).logarithm sign p p).jet [] z)) := by
    rw [terminalNormalizer_eq_band G.test.geometry hlf a sign p hzRoom,
      BandDetermination.scale, (G.evaluation ()).logarithm_identity sign p p z hzRoom]
  have hchild := terminalRawJet_eq_coefficientJet G sign a last hzRoom
    (S.atom_domains _ hchildAtom hz) hcoeff []
  have hprojection : terminalOrdinaryProjection (G.test.input z) = G.test.ordinary.value z := by
    rw [terminalOrdinaryProjection_coordinates]
    funext j
    simp [PacketTest.input]
  have hchildValue : ((G.evaluation ()).raw sign
      (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z =
      (C.coefficient sign (Function.update ell p a)).value (G.test.ordinary.value z) := by
    simpa only [complexIndependentJet, hprojection] using hchild
  rw [hformula, terminalCoupledValue_eq_parent G sign hzInterior hzCoupled hwin
    (S.atom_domains _ hprefixAtom hz), hnormalizer, hchildValue]
  ring

end Hilbert16.PackageProofs.TerminalIsolation
