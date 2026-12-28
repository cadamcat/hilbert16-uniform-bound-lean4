import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BoundaryForward
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixFromHits
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The recorded order of a corrected promotion layout

The final completed prefix gives the prescribed record order. All
added coordinates are records when the promotion has consumed the
sole exogenous input. Use that record order together with the
already controlled square coordinates of the corrected layout.
Source: `05-elimination.tex:334–381,649–673,847–864`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} (M : Layout C 0 r)

/-- The terminal profile's actual completed layout orders precisely
the records already present in the corrected calculation. Choosing
this order leaves its square and independent inputs as before. -/
theorem terminal_profile_layout {D : PrefixData I} {ρ : ℕ → ℝ} {order : ℕ}
    (invariant : PrefixInvariant C D ρ order) :
    ∃ L : Layout C 0 r, L.perm = M.perm ∧
      List.ofFn L.records = D.recordOrder D.shape.length ∧
      List.ofFn L.exogenous = D.exogenousOrder D.shape.length := by
  have done := (invariant.2.2.2.1 C.changes.length le_rfl).1
  unfold Segment.Completed at done
  rw [C.stage_last,C.structuralIndex_last,invariant.1.1] at done
  obtain ⟨B,tail,ret,clock,changes,_,e',r',L,_,records,extra,_⟩ := done
  have same : B = C := by
    rw [List.take_length] at changes
    cases B
    cases C
    simp_all
  subst B
  have oldDim := Fintype.card_congr M.perm
  have profDim := Fintype.card_congr L.perm
  simp only [Fintype.card_fin] at oldDim profDim
  have hzero : e' = 0 := by omega
  subst e'
  have ranges : range M.records = range L.records := by
    ext j
    have noExtra (L : Layout C 0 r) : j ∉ range L.exogenous := by
      rintro ⟨i,_⟩; exact Fin.elim0 i
    have noExtra' : j ∉ range L.exogenous := by rintro ⟨i,_⟩; exact Fin.elim0 i
    have old := M.added j
    have new := L.added j
    rw [or_iff_left (noExtra M)] at old
    rw [or_iff_left noExtra'] at new
    exact old.trans new.symm
  let eqv := (Equiv.ofInjective M.records M.records.injective).trans
    ((Equiv.cast (congrArg (fun s : Set (Fin (I.n+I.k)) => ↥s) ranges)).trans
      (Equiv.ofInjective L.records L.records.injective).symm)
  have count := Fintype.card_congr eqv
  simp only [Fintype.card_fin] at count
  subst r'
  let N : Layout C 0 r := { L with
    perm := M.perm
    old := M.old
    passive := fun i => Fin.elim0 i }
  exact ⟨N,rfl,records,extra⟩

#print axioms terminal_profile_layout

end Hilbert16.CleanRoom.Layout
