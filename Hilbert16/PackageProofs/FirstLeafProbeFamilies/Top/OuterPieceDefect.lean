import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.PieceValues
import Hilbert16.Separation.RateDefects
/-!
# The outer coupled piece has the original raw defect

At the outer band the normalization is empty. Local equality throughout
the open original room identifies the actual path derivatives as well.
Source: 03-separation.tex:270–277,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The actual outer formula is exactly its raw prefix, on the full room. -/
theorem probe_outer_piece_zeroth (E : PacketEvaluation C T) (sign : Bool)
    (p : Fin m) (ell : Space m)
    (V : FormulaEvaluation E (coupledFormula sign p p ell) ((T.geometry.room sign p).domain ∩
      E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩))
    (z : ℂ) (hz : z ∈ ((T.geometry.room sign p).domain ∩
      E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩)) :
    V.jet [] z = (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
  classical
  rw [probe_coupled_piece_zeroth E sign p p ell _ V z hz hz.1]
  have hsum : (∑ l : Fin m, ((if p ≤ l ∧ l < p then ell l else 0 : ℝ) : ℂ) *
      (T.geometry.determination sign p).scale l z) = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    have hn : ¬(p ≤ l ∧ l < p) := fun h => (not_lt.mpr h.1) h.2
    simp [hn]
  rw [hsum, Complex.exp_zero, mul_one]

/-- The outer piece's path defect is the defect of the same raw jet. -/
theorem probe_outer_piece_defect (E : PacketEvaluation C T) (sign : Bool)
    (p : Fin m) (ell : Space m)
    (V : FormulaEvaluation E (coupledFormula sign p p ell) ((T.geometry.room sign p).domain ∩
      E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩))
    (z : ℂ) (hz : z ∈ ((T.geometry.room sign p).domain ∩
      E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩)) :
    fderiv ℝ (V.jet []) z Complex.I - Complex.I * fderiv ℝ (V.jet []) z 1 =
      liftedDefect (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) [] .path z := by
  have heq : V.jet [] =ᶠ[𝓝 z] (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] := by
    filter_upwards [((Hilbert16.Separation.bandRoom_domain_isOpen
      (T.geometry.room sign p)).inter
        (E.domain_open sign ⟨p.castSucc, prefixCoefficients ell p⟩)).mem_nhds hz] with w hw
    exact probe_outer_piece_zeroth E sign p ell V w hw
  rw [heq.fderiv_eq]
  rfl

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
