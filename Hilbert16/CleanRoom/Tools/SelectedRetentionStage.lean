import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RootInputPrefix
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistorySuffix
/-! # The same retained comparison on a selected copy of a stage -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D J : Endpoint source} {p : Retention E D} {s t : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- A new selected history on the same stage fields with the same
original input map and retained node embedding has exactly the old
retained comparison on its selected clock. The matched instruction
relation and the retained coordinate projections are unchanged. -/
theorem SameStage.selectedCopy (h : p.SameStage s) (sel : D.SelectedFields J t) (ht : StrictMono t)
    (root : HEq J.input D.input) (node : HEq J.oldNode D.oldNode) :
    ∃ q : Retention E J, HEq q.node p.node ∧ HEq q.free p.free ∧ HEq q.ordinary p.ordinary ∧
      HEq (q.project (𝕜 := ℝ)) (p.project (𝕜 := ℝ)) ∧ q.SameStage (s ∘ t) ∧
      (p.Passive → q.Passive) ∧ (∀ i j, q.step i j ↔ p.step i j) := by
  obtain ⟨B',H',rfl,free,points,time⟩ := sel
  have root' := eq_of_heq root
  have node' := eq_of_heq node
  let q : Retention E H'.endpoint :=
    { node := p.node
      free := p.free
      ordinary := p.ordinary
      slot := p.slot
      zero := p.zero
      base := p.base
      original := fun j => (p.original j).trans (congrArg (fun u => u j) node'.symm)
      oldFree := fun j => (p.oldFree j).trans (congrArg (fun u => u j) free.symm)
      freeNode := p.freeNode
      dependent := p.dependent
      coefficients := p.coefficients
      unused := p.unused }
  obtain ⟨hs,proj,clock,⟨r,hr,room⟩,arrays⟩ := h
  have stage : q.SameStage (s ∘ t) := by
    refine ⟨hs.comp ht,?_,?_,⟨r,hr,?_⟩,arrays⟩
    · filter_upwards [ht.tendsto_atTop.eventually proj] with a ha
      change p.project (B'.point a) = E.anchors.point (s (t a))
      rw [points]
      exact ha
    · filter_upwards [ht.tendsto_atTop.eventually clock] with a ha
      rw [time]
      exact ha
    · filter_upwards [ht.tendsto_atTop.eventually room] with a ha
      obtain ⟨ε,hε,shared⟩ := ha
      refine ⟨ε,hε,fun x ho hf => ?_⟩
      have near : dist (D.field.freeInput x) (D.field.freeInput (D.anchors.point (t a))) < ε := by
        change dist (D.field.freeInput x) (D.field.freeInput (B'.point a)) < ε at hf
        rwa [points] at hf
      have eq := shared x ho near
      refine ⟨eq.1,eq.2.1,?_,eq.2.2.2.1,eq.2.2.2.2⟩
      rw [root']
      exact eq.2.2.1
  exact ⟨q,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,stage,id,fun _ _ => Iff.rfl⟩

#print axioms SameStage.selectedCopy

end Hilbert16.CleanRoom.Retention
