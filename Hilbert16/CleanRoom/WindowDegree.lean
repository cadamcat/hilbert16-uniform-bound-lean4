import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ChildValue
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputChildren
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
/-! # A common Taylor degree covering each requested transition window -/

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

theorem degree_for_windows (R : PacketRequest M N K c) :
    ∃ (δ : ℝ) (minimum : ℕ), 0 < δ ∧
    (∀ u i a, a ∈ H.positiveChildren ok u i → δ ≤ a) ∧
    ∀ p : ℕ, minimum ≤ p → ∀ u ∈ R.transitions,
      max 0 u.budget + 1 < (p : ℝ) * δ := by
  classical
  obtain ⟨δ,pos,_,sep⟩ := H.positive_child_gap ok
  have large (u : TransitionRequest M) :
      ∃ p : ℕ, max 0 u.budget + 1 < (p : ℝ) * δ := by
    obtain ⟨p,hp⟩ := exists_nat_gt ((max 0 u.budget + 1) / δ)
    exact ⟨p,(div_lt_iff₀ pos).mp hp⟩
  choose N high using large
  refine ⟨δ,R.transitions.toFinset.sup N,pos,sep,?_⟩
  intro p cutoff u hu
  have le : N u ≤ p := (Finset.le_sup (f := N) (List.mem_toFinset.mpr hu)).trans cutoff
  exact (high u).trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast le) pos.le)

#print axioms degree_for_windows

end Hilbert16.CleanRoom.RawStack
