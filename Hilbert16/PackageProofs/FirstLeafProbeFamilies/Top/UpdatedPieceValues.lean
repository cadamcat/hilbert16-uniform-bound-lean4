import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildPieceValues
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.PieceValues
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SamePathValues
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.UpdatedNormalization
/-!
# A later normalization on each old coupled piece

The original raw value and retained scale determinations separate the new
coordinate multiplier exactly, before any estimate or change of background.
Source: 03-separation.tex:270–294,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
open scoped BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Every old piece acquires its new factor at that piece's own background. -/
theorem probe_updated_piece_eq_parent_mul
    {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (E : PacketEvaluation C T) (E' : PacketEvaluation C T')
    {sign : Bool} {p j : Fin m} {ell : Space m} {a : ℝ}
    (hp : p.val + 1 < m) (hj : j ≤ p)
    (same : SamePacketPath T T') (lifts : E'.lift = E.lift)
    (W : FormulaEvaluation E (coupledFormula sign j p ell) ((T.geometry.room sign j).domain ∩
      E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (V : FormulaEvaluation E' (coupledFormula sign j ⟨p.val + 1, hp⟩
      (Function.update ell p a)) ((T'.geometry.room sign j).domain ∩
      E'.domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩))
    (z : ℂ) (hz : z ∈ ((T.geometry.room sign j).domain ∩
      E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hz' : z ∈ ((T'.geometry.room sign j).domain ∩
      E'.domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩)) :
    V.jet [] z = W.jet [] z * Complex.exp
      ((a : ℂ) * (T'.geometry.determination sign j).scale p z) := by
  have hraw := W.atom_domains (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    (by simp [coupledFormula, PacketFormula.atoms]) hz
  have hraw' := V.atom_domains (.raw sign ⟨j.castSucc,
    prefixCoefficients (Function.update ell p a) j⟩)
    (by simp [coupledFormula, PacketFormula.atoms]) hz'
  change z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ at hraw
  change z ∈ E'.domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩ at hraw'
  rw [probe_prefix_update_before ell p a j hj] at hraw'
  have hrawEq := probe_same_path_prefix_value E E' same lifts sign j
    (prefixCoefficients ell j) z hraw hraw'
  rw [probe_coupled_piece_zeroth E' sign j ⟨p.val + 1, hp⟩ _ _ V z hz' hz'.1,
    probe_coupled_piece_zeroth E sign j p ell _ W z hz hz.1,
    probe_prefix_update_before ell p a j hj, hrawEq,
    probe_updated_normalization_sum hp hj]
  have hsum : (∑ l : Fin m, ((if j ≤ l ∧ l < p then ell l else 0 : ℝ) : ℂ) *
      (T'.geometry.determination sign j).scale l z) =
      ∑ l : Fin m, ((if j ≤ l ∧ l < p then ell l else 0 : ℝ) : ℂ) *
        (T.geometry.determination sign j).scale l z :=
    Finset.sum_congr rfl (fun l _ => by rw [probe_same_path_band_scales E E' same lifts sign j l z hz.1 hz'.1])
  rw [hsum, Complex.exp_add]
  ring

/-- An old join has its old defect and an explicit difference of the two
new multipliers. The two band backgrounds are both retained. -/
theorem probe_updated_old_join_identity
    {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (E : PacketEvaluation C T) (E' : PacketEvaluation C T')
    {sign : Bool} {p j j' : Fin m} {ell : Space m} {a : ℝ}
    (hp : p.val + 1 < m) (hj : j ≤ p) (hj' : j' ≤ p)
    (same : SamePacketPath T T') (lifts : E'.lift = E.lift)
    (W : FormulaEvaluation E (coupledFormula sign j p ell) ((T.geometry.room sign j).domain ∩
      E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (W' : FormulaEvaluation E (coupledFormula sign j' p ell) ((T.geometry.room sign j').domain ∩
      E.domain sign ⟨j'.castSucc, prefixCoefficients ell j'⟩))
    (V : FormulaEvaluation E' (coupledFormula sign j ⟨p.val + 1, hp⟩
      (Function.update ell p a)) ((T'.geometry.room sign j).domain ∩
      E'.domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩))
    (V' : FormulaEvaluation E' (coupledFormula sign j' ⟨p.val + 1, hp⟩
      (Function.update ell p a)) ((T'.geometry.room sign j').domain ∩
      E'.domain sign ⟨j'.castSucc, prefixCoefficients (Function.update ell p a) j'⟩))
    (z : ℂ) (hz : z ∈ ((T.geometry.room sign j).domain ∩
      E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hz' : z ∈ ((T'.geometry.room sign j).domain ∩
      E'.domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩))
    (hu : z ∈ ((T.geometry.room sign j').domain ∩
      E.domain sign ⟨j'.castSucc, prefixCoefficients ell j'⟩))
    (hu' : z ∈ ((T'.geometry.room sign j').domain ∩
      E'.domain sign ⟨j'.castSucc, prefixCoefficients (Function.update ell p a) j'⟩)) :
    V.jet [] z - V'.jet [] z =
      (W.jet [] z - W'.jet [] z) *
        Complex.exp ((a : ℂ) * (T'.geometry.determination sign j).scale p z) +
      W'.jet [] z * (Complex.exp ((a : ℂ) * (T'.geometry.determination sign j).scale p z) -
        Complex.exp ((a : ℂ) * (T'.geometry.determination sign j').scale p z)) := by
  rw [probe_updated_piece_eq_parent_mul E E' hp hj same lifts W V z hz hz',
    probe_updated_piece_eq_parent_mul E E' hp hj' same lifts W' V' z hu hu']
  ring

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
