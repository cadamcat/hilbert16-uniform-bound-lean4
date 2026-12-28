import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
/-! # A positive child gap for the original analytic inputs -/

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

/-- For a fixed finite list of arguments, one lower bound
serves every strictly positive child at every zero prefix,
independently of the transition budgets and tests.
Source: `04-calculus.tex:245–285,632–652`. -/
theorem analytic_child_gap :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (i : Fin s) (sign : Bool) (j : Fin M),
      ∀ a ∈ (H.argument ok i).core.tree.children sign j 0, 0 < a → δ ≤ a := by
  let S := fun p : Fin s × Bool × Fin M =>
    (H.argument ok p.1).core.tree.children p.2.1 p.2.2 0 ∩ Iic 1
  let W := insert 1 ((⋃ p, S p) ∩ Ioi 0)
  have finite : W.Finite :=
    ((finite_iUnion (fun p : Fin s × Bool × Fin M => (H.argument ok p.1).core.tree.children_left_finite
      p.2.1 p.2.2 0 1)).inter_of_left _).insert 1
  obtain ⟨δ,mem,least⟩ := Set.exists_min_image W id finite ⟨1,mem_insert _ _⟩
  have pos : 0 < δ := by
    rcases mem with rfl | ⟨_,gt⟩
    · exact zero_lt_one
    · exact gt
  have one : δ ≤ 1 := least 1 (mem_insert _ _)
  refine ⟨δ,pos,one,?_⟩
  intro i sign j a hit positive
  rcases le_total a 1 with below | above
  · exact least a (.inr ⟨mem_iUnion.mpr ⟨(i,sign,j),hit,below⟩,positive⟩)
  · exact one.trans above

#print axioms analytic_child_gap

end Hilbert16.CleanRoom.RawStack
