import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RetestAlongHistory
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Transport
/-! # The cut condition is read from the actual instruction positions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A position that records a restriction admits the specified free
slice in its incoming free domain. -/
def Position.AdmitsSlice {K N : ℕ} (p : Position source N) (old : Space K → Prop) : Prop :=
  ∀ (dim : p.before.k = K) (U : Set (Space p.before.n)) (W : Set (Space p.before.k)),
    p.instruction = .narrow U W →
    ∀ x ∈ p.before.field.core.freeDomain, old (fun j => x (Fin.cast dim.symm j)) → x ∈ W

private theorem Position.admitsSlice_append {K N : ℕ} {E : Endpoint source}
    {ps : List (Position source (E.n+E.k))} {i : Instruction} {f : Space N → Space (E.n+E.k)}
    {s : ℕ → ℕ} (old : Space K → Prop) :
    (∀ p ∈ Position.append E ps i f s, p.AdmitsSlice old) ↔
      (∀ p ∈ ps, p.AdmitsSlice old) ∧ (⟨E,i,f,s⟩ : Position source N).AdmitsSlice old := by
  constructor
  · intro h
    refine ⟨fun p hp => ?_,h _ (List.mem_append.mpr (Or.inr (List.mem_singleton_self _)))⟩
    exact h _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p,hp,rfl⟩)))
  · rintro ⟨before,last⟩ p hp
    rcases List.mem_append.mp hp with prior | final
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp prior
      exact before q hq
    · obtain rfl := List.mem_singleton.mp final
      exact last

set_option backward.isDefEq.respectTransparency false in
/-- The induction over explicit restrictions is exactly the condition
at each recorded position in the finite chronological list. -/
theorem StageChain.cutsAdmit_iff_positions {Tag : Type} {M K N d : ℕ}
    {G : FlagSignature M K} {c : Space N} {Y : Fin (d+1) → RealPacketField Tag G N c}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k ↪o Fin K}
    (H : StageChain source free Y B) (old : Space K → Prop) :
    H.cutsAdmit old ↔ ∀ p ∈ H.path, p.AdmitsSlice old := by
  induction H with
  | start => simp [StageChain.path,StageChain.cutsAdmit]
  | absorb H ready f adm ok pos can ih =>
    rw [StageChain.cutsAdmit,StageChain.path,Position.admitsSlice_append (E := H.endpoint) old]
    simp [Position.AdmitsSlice]
    exact ih
  | move H M ok points ih =>
    rw [StageChain.cutsAdmit,StageChain.path,Position.admitsSlice_append (E := H.endpoint) old]
    cases M <;> simp [Position.AdmitsSlice,Move.instruction] <;> exact ih
  | implicit H idx ready reg ok s strict along ih =>
    rw [StageChain.cutsAdmit,StageChain.path,Position.admitsSlice_append (E := H.endpoint) old]
    simp [Position.AdmitsSlice]
    exact ih
  | adjust H offset small fixed ok ih =>
    rw [StageChain.cutsAdmit,StageChain.path,Position.admitsSlice_append (E := H.endpoint) old]
    simp [Position.AdmitsSlice]
    exact ih
  | narrow H U W cut points ih =>
    rw [StageChain.cutsAdmit,StageChain.path,Position.admitsSlice_append (E := H.endpoint) old]
    apply and_congr ih
    constructor
    · intro h dim U' W' eq
      have dims := Instruction.narrow.inj eq
      rw [← eq_of_heq dims.2.2.2]
      intro x hx test
      exact h x hx (by simpa only [Fin.cast_refl,Fin.cast_eq_self,Function.comp_def] using test)
    · intro h x hx test
      apply h rfl U W rfl x hx
      exact test
  | subsequence H s strict ih =>
    rw [StageChain.cutsAdmit,StageChain.path,Position.admitsSlice_append (E := H.endpoint) old]
    simp [Position.AdmitsSlice]
    exact ih

#print axioms StageChain.cutsAdmit_iff_positions

end Hilbert16.CleanRoom
