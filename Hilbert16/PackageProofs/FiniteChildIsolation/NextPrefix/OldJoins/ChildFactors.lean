import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.Identities1
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.Identities3
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.Identities4
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceEvaluation
import Hilbert16.PackageProofs.FiniteChildIsolation.Request
import Hilbert16.PackageProofs.FiniteChildIsolation.RequestExtension
/-!
# Exact normalization factors on the child continuation

On the overlap of the two states, the lifted atoms have the same input
and lift. Updating the prefix multiplies the parent formula by precisely
the additional later exponential.
Source: 03-separation.tex:270–294,1104–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
open Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m}

theorem child_piece_factor (G : SelectedCoupledPrefix V p ell) (a ε : ℝ)
    (hε : 0 < ε) (hp : p.val + 1 < m) (sign : Bool) (j : Fin m) (hj : j ≤ p)
    {Dp : Set ℂ}
    (hDp : Dp ⊆ (((V.state (V.next G.history (childRequest G a ε hε)
      (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).geometry.room sign j).domain)
    (piece : FormulaEvaluation
      ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).evaluation ())
      (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a)) Dp)
    {z : ℂ} (hOld : z ∈ (G.test.geometry.room sign j).domain ∩
      (G.evaluation ()).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    (hNew : z ∈ (((V.state (V.next G.history (childRequest G a ε hε)
      (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).geometry.room sign j).domain)
    (hNewRaw : z ∈ ((V.state (V.next G.history (childRequest G a ε hε)
      (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).evaluation ()).domain sign
        ⟨j.castSucc, prefixCoefficients ell j⟩)
    (hNewP : z ∈ Dp) :
    piece.jet [] z = ((G.coupled.packet () sign).piece j hj).jet [] z *
      Complex.exp ((a : ℂ) * (G.test.geometry.determination sign j).scale p z) := by
  let h := V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
  let S := V.state h
  let E := S.evaluation ()
  have hlabel : (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ S.request.labels := by
    apply (V.requested G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)).1
    exact Finset.mem_union_left _ (G.control.raw_labels sign j hj)
  let Y := (exists_coupled_piece_evaluation E sign j p ell hlabel).some
  have hpath := V.same_path G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
  have hlifts := V.lifts G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
  have hbase := coupled_formula_jet_nil E sign j p ell Y Set.inter_subset_left ⟨hNew, hNewRaw⟩
  have hsucc := coupled_formula_succ_level_jet E sign j p hp ell a hj hDp piece hNewP
  have hYeq := piece_jet_eq_of_same_path hpath hlifts sign j p ell
    ((G.coupled.packet () sign).piece j hj) Y hOld ⟨hNew, hNewRaw⟩
  have hscale := determination_scale_eq_of_same_path hpath hlifts sign j p hOld.1 hNew
  rw [← hbase, ← hYeq, ← hscale] at hsucc
  exact hsucc

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
