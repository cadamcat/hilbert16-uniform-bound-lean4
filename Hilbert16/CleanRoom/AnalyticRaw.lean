import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticLifts
import Hilbert16.CleanRoom.AnalyticPrefix
import Hilbert16.CleanRoom.AnalyticTerminal
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.LocalElimination.TestLaws
/-! # The raw functions at each label of the analytic expression -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

open Hilbert16.ExponentialMonomial

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))

open Classical in
/-- Use the terminal coefficient at full length and the finite
Taylor calculation for shorter nonzero prefixes. A zero prefix
keeps the original operation at its actual input.
Source: `04-calculus.tex:128–134,245–285,623–652`. -/
def analyticRaw (sign : Bool) (α : PacketLabel M) : LiftedFunction Tag (N+K) :=
  if last : α.1.val = M then H.terminalRaw ok adm sign (castLeaf α last)
  else if α.2 = 0 then H.zeroRaw ok adm sign α
  else H.prefixRaw ok adm laws sign α

theorem analyticRaw_leaf (sign : Bool) (ν : Space M) :
    H.analyticRaw ok adm laws sign (PacketLabel.leaf M ν) = H.terminalRaw ok adm sign ν := by
  have last : (PacketLabel.leaf M ν).1.val = M := rfl
  simp only [analyticRaw,dite_eq_left last,castLeaf_leaf]

theorem analyticRaw_band (sign : Bool) (j : Fin M) :
    H.analyticRaw ok adm laws sign ⟨j.castSucc,0⟩ = H.zeroRaw ok adm sign ⟨j.castSucc,0⟩ := by
  have short : (⟨j.castSucc,0⟩ : PacketLabel M).1.val ≠ M := j.isLt.ne
  simp only [analyticRaw,dite_eq_right short,ite_true]

theorem analyticRaw_root (sign : Bool) :
    H.analyticRaw ok adm laws sign (PacketLabel.root M) =
      H.zeroRaw ok adm sign (PacketLabel.root M) := by
  have short : (PacketLabel.root M).1.val ≠ M := by
    change 0 ≠ M
    exact (Nat.zero_le _ |>.trans_lt (Y 0).core.firstBand.isLt).ne
  have zero : (PacketLabel.root M).2 = 0 := funext fun i => Fin.elim0 i
  simp only [analyticRaw,dite_eq_right short,ite_eq_left zero]

theorem analyticRaw_independent (sign : Bool) (α : PacketLabel M) :
    (H.analyticRaw ok adm laws sign α).IndependentBefore (fun i => (G.freeNode i).val) α.1.val := by
  unfold analyticRaw
  split_ifs
  · exact H.terminal_independent ok adm _ _ _
  · exact H.zeroRaw_independent ok adm _ _
  · exact H.prefixRaw_independent ok adm laws _ _

theorem analyticRaw_absent (sign : Bool) (j : Fin M) (α : Space j.val) (v : ℝ)
    (miss : v ∉ (H.analyticTree ok adm laws).children sign j α)
    (r : (H.analyticRaw ok adm laws sign (PacketLabel.child j α v)).Representative)
    (x : ComplexSpace (N+K)) :
    (H.analyticRaw ok adm laws sign (PacketLabel.child j α v)).value r x = 0 := by
  have nonzero : (PacketLabel.child j α v).2 ≠ 0 := by
    intro zero
    have h := congrFun zero (Fin.last j.val)
    change (Fin.snoc α v : Space (j.val+1)) (Fin.last j.val) = (0 : ℝ) at h
    rw [Fin.snoc_last] at h
    subst v
    exact miss (H.analyticTree_zero ok adm laws sign j α)
  revert r
  by_cases last : (PacketLabel.child j α v).1.val = M
  · have eq : H.analyticRaw ok adm laws sign (PacketLabel.child j α v) =
        H.terminalRaw ok adm sign (castLeaf (PacketLabel.child j α v) last) :=
      dite_eq_left last
    rw [eq]
    intro r
    refine H.terminal_absent ok adm laws sign (castLeaf (PacketLabel.child j α v) last) j ?_ r x
    rwa [castLeaf_child,castLeaf_child_prefix]
  · have eq : H.analyticRaw ok adm laws sign (PacketLabel.child j α v) =
        H.prefixRaw ok adm laws sign (PacketLabel.child j α v) := by
      simp only [analyticRaw,dite_eq_right last,ite_eq_right nonzero]
    rw [eq]
    exact fun r => H.prefixRaw_absent ok adm laws sign j α v miss r x

#print axioms analyticRaw
#print axioms analyticRaw_independent
#print axioms analyticRaw_absent

end Hilbert16.CleanRoom.RawStack
