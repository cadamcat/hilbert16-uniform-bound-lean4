import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticAdmission
import Hilbert16.CleanRoom.AnalyticRequests
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.OrdinaryRequestRooms
/-! # A finite common terminal room before selecting any test -/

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

/-- Narrow only the ordinary room of the request. Every indicated
terminal use is then inside its own holomorphic domain, on the whole
chosen ordinary range. In particular this depends on the finite list
and is independent of the family that will be tested later.
Source: `03-separation.tex:91–112`, `04-calculus.tex:34–77,128–134,623–652`. -/
theorem terminal_refinement (R : PacketRequest M N K c) :
    ∃ O : OrdinaryRoom N c, R.Refines (R.withRoom O) ∧ H.fitsTerminal ok adm (R.withRoom O) := by
  classical
  let V := ⋂ u : R.domainUses.toFinset, H.terminalRoom ok adm (u.val.sign,u.val.label)
  have openV : IsOpen V :=
    isOpen_iInter_of_finite fun u => (H.terminalRoom_valid ok adm _).2
  have good : (fun i => (c i : ℂ)) ∈ V :=
    mem_iInter.mpr fun u => mem_of_mem_nhds (H.terminalRoom_valid ok adm _).1
  obtain ⟨O,inside⟩ := ordinaryRoom_in_neighborhood c (R.ordinary.smaller ∩ V)
    (R.ordinary.smaller_open.inter openV) ⟨R.ordinary.contains_germ,good⟩
  refine ⟨O,?_,?_⟩
  · exact ⟨Finset.Subset.refl _,Finset.Subset.refl _,Finset.Subset.refl _,
      fun _ h => h,le_rfl,fun _ => le_rfl,fun _ h => h,Finset.Subset.refl _,
      le_rfl,le_rfl,le_rfl,
      fun _ h => (inside (O.closure_inside (subset_closure h))).1,
      fun _ h => R.ordinary.closure_inside (subset_closure (inside h).1),fun _ h => h⟩
  · intro u hu _ z hz
    exact mem_iInter.mp (show z ∈ V from (inside hz).2) ⟨u,List.mem_toFinset.mpr hu⟩

#print axioms terminal_refinement

end Hilbert16.CleanRoom.RawStack
