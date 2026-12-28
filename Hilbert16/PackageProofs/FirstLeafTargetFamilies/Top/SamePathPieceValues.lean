import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.PieceValues
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SamePathValues
/-!
# Retaining coupled pieces on the same physical path

The same raw prefix and selected exponential factors have the same values
at their actual common inputs and lifts, independently of the request.
Source: 03-separation.tex:106–112,270–294,1118–1147.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
open scoped BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Every unchanged coupled formula keeps its actual value under a
same-path continuation with the same lifts. -/
theorem leaf_same_path_piece_value
    {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (E : PacketEvaluation C T) (E' : PacketEvaluation C T')
    (same : SamePacketPath T T') (lifts : E'.lift = E.lift)
    (sign : Bool) (j p : Fin m) (ell : Space m)
    (W : FormulaEvaluation E (coupledFormula sign j p ell) ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (W' : FormulaEvaluation E' (coupledFormula sign j p ell) ((T'.geometry.room sign j).domain ∩ E'.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (z : ℂ) (hz : z ∈ ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hz' : z ∈ ((T'.geometry.room sign j).domain ∩ E'.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) :
    W'.jet [] z = W.jet [] z := by
  have hraw := W.atom_domains (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    (by simp [coupledFormula, PacketFormula.atoms]) hz
  have hraw' := W'.atom_domains (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    (by simp [coupledFormula, PacketFormula.atoms]) hz'
  have hrawEq := leaf_same_path_prefix_value E E' same lifts sign j
    (prefixCoefficients ell j) z hraw hraw'
  rw [leaf_coupled_piece_zeroth E' sign j p ell _ W' z hz' hz'.1,
    leaf_coupled_piece_zeroth E sign j p ell _ W z hz hz.1, hrawEq]
  congr 2
  apply Finset.sum_congr rfl
  intro l _
  rw [leaf_same_path_band_scales E E' same lifts sign j l z hz.1 hz'.1]

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
