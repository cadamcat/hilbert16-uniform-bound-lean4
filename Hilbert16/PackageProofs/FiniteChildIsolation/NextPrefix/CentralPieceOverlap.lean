import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.AnalyticInputs
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.PieceValues
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
/-!
# Equality of the actual central band pieces

The two raw root jets share their lift and central representative. The
prescribed root logarithms agree, so their same normalization agrees too.
Source: 03-separation.tex:114–120,270–277; 04-calculus.tex:90–100.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem coupledPiece_root_jet_value {p : Fin m}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) (ell : Space m)
    (V : FormulaEvaluation E (coupledFormula sign C.firstBand p ell)
      (T.geometry.room sign C.firstBand).domain)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign C.firstBand).domain) :
    V.jet [] z = (E.raw sign (PacketLabel.root m)).jet [] z *
      Complex.exp (∑ i, Complex.ofReal
        (if C.firstBand ≤ i ∧ i < p then ell i else (0 : ℝ)) *
        Complex.exp ((T.geometry.determination sign C.firstBand).logarithm i z)) := by
  have hlabel : (⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ : PacketLabel m) =
      PacketLabel.root m := Hilbert16.PackageProofs.FiniteChildIsolation.zero_band_raw_label C.firstBand_zero ell
  have hvalue := coupled_formula_jet_nil E sign C.firstBand p ell V (fun _ h => h) hz
  rw [hlabel] at hvalue
  exact hvalue

theorem coupledPiece_root_jet_eq {p : Fin m}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (ell : Space m)
    (V : FormulaEvaluation E (coupledFormula true C.firstBand p ell)
      (T.geometry.room true C.firstBand).domain)
    (V' : FormulaEvaluation E (coupledFormula false C.firstBand p ell)
      (T.geometry.room false C.firstBand).domain)
    {z : ℂ} (hz : z ∈ (T.geometry.room true C.firstBand).domain)
    (hz' : z ∈ (T.geometry.room false C.firstBand).domain) :
    V.jet [] z = V'.jet [] z := by
  rw [coupledPiece_root_jet_value E true ell V hz,
      coupledPiece_root_jet_value E false ell V' hz']
  have hlabel : (⟨C.firstBand.castSucc, prefixCoefficients (0 : Space m) C.firstBand⟩ : PacketLabel m) =
      PacketLabel.root m :=
    Hilbert16.PackageProofs.FiniteChildIsolation.zero_band_raw_label C.firstBand_zero (0 : Space m)
  have hleft : (E.raw true (PacketLabel.root m)).lift = E.lift true C.firstBand := by
    rw [← hlabel]
    exact E.raw_lift true C.firstBand (prefixCoefficients (0 : Space m) C.firstBand)
  have hright : (E.raw false (PacketLabel.root m)).lift = E.lift false C.firstBand := by
    rw [← hlabel]
    exact E.raw_lift false C.firstBand (prefixCoefficients (0 : Space m) C.firstBand)
  have hrawdomLabel : ∀ sign, (T.geometry.room sign C.firstBand).domain ⊆
      E.domain sign (PacketLabel.root m) := by
    intro sign
    have hlabel' : (⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ : PacketLabel m) =
        PacketLabel.root m :=
      Hilbert16.PackageProofs.FiniteChildIsolation.zero_band_raw_label C.firstBand_zero ell
    cases sign
    · have h := V'.atom_domains
        (PacketAtom.raw false ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩)
        (by rw [Hilbert16.PackageProofs.FiniteChildIsolation.coupledFormula_atoms]; simp)
      rw [hlabel'] at h
      exact h
    · have h := V.atom_domains
        (PacketAtom.raw true ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩)
        (by rw [Hilbert16.PackageProofs.FiniteChildIsolation.coupledFormula_atoms]; simp)
      rw [hlabel'] at h
      exact h
  have hraw_eq := Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.root_evaluations_eq C.toPacketAtlas
    (E.raw true (PacketLabel.root m)) (E.raw false (PacketLabel.root m))
    (hleft.trans (E.root_lifts.trans hright.symm)) (hrawdomLabel true hz) (hrawdomLabel false hz')
  have hlogs_eq : ∀ i : Fin m,
      (T.geometry.determination true C.firstBand).logarithm i z =
        (T.geometry.determination false C.firstBand).logarithm i z :=
    fun i => Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.root_logarithms_eq E hz hz' i
  have hsum_eq : (∑ i, Complex.ofReal (if C.firstBand ≤ i ∧ i < p then ell i else (0 : ℝ)) *
        Complex.exp ((T.geometry.determination true C.firstBand).logarithm i z)) =
      (∑ i, Complex.ofReal (if C.firstBand ≤ i ∧ i < p then ell i else (0 : ℝ)) *
        Complex.exp ((T.geometry.determination false C.firstBand).logarithm i z)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hlogs_eq i]
  rw [hraw_eq, hsum_eq]

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
