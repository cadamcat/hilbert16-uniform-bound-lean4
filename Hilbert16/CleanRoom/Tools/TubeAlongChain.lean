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
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RetestCutReceipts
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Tools.RoomSteps
import Hilbert16.CleanRoom.Transport
/-! # The added free room through a history whose cuts keep tubes

The tube of admitted free points about every regime survives a finite history
once every explicit cut keeps it: near every regime of the chart before the cut,
each point of the incoming free room whose read free inputs are admitted lies in
the cut. The condition is read at the recorded positions of the history.
Source: `02-flags.tex:561–568`, `04-calculus.tex:675–687,1107–1137`,
`05-elimination.tex:110–115,139–143,387–400,495–506,624–626`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

/-- CUT: a cut which keeps the tube of admitted points about every regime of the
chart before it keeps the tube. -/
theorem TubeKept.cut_tube {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {U : Set (Space n)} {W : Set (Space k)} (inside : Inside C U W)
    {J : Set (Space k)} {old old' : Space k → Prop} (h : TubeKept J old C) (shrink : ∀ v, old' v → old v)
    (keeps : ∀ (V : PacketRegimeWitness C) (E : ℝ), ∀ᶠ a in atTop, ∀ v ∈ C.freeDomain,
      (∀ i, |v i - V.point a (Fin.natAdd n i)| ≤ E) → old' v → v ∈ W) :
    TubeKept J old' (recut C U W inside) := by
  refine h.step shrink (fun B => ?_) keeps
  obtain ⟨s, hs, V, hV⟩ := regimeAt_of_free B C B.point (fun a => inside.2.2.2 (B.admissible a))
    B.ordinary_converges (fun _ _ => rfl)
  exact ⟨s, V, hs, fun a i => by rw [hV]; rfl⟩

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A position that records a restriction keeps, near every regime of the chart
before it, the points of its incoming free room whose read free inputs are
admitted. -/
def Position.TubesSlice {K N : ℕ} (p : Position source N) (old : Space K → Prop) : Prop :=
  ∀ (dim : p.before.k = K) (U : Set (Space p.before.n)) (W : Set (Space p.before.k)),
    p.instruction = .narrow U W →
    ∀ (V : PacketRegimeWitness p.before.field.core) (E : ℝ), ∀ᶠ a in atTop,
      ∀ x ∈ p.before.field.core.freeDomain,
        (∀ i, |x i - V.point a (Fin.natAdd p.before.n i)| ≤ E) →
        old (fun j => x (Fin.cast dim.symm j)) → x ∈ W

private theorem Position.tubesSlice_append {K N : ℕ} {E : Endpoint source}
    {ps : List (Position source (E.n+E.k))} {i : Instruction} {f : Space N → Space (E.n+E.k)}
    {s : ℕ → ℕ} (old : Space K → Prop) :
    (∀ p ∈ Position.append E ps i f s, p.TubesSlice old) ↔
      (∀ p ∈ ps, p.TubesSlice old) ∧ (⟨E,i,f,s⟩ : Position source N).TubesSlice old := by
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
/-- The tube of admitted free points survives a history whose every recorded cut
keeps it. -/
theorem StageChain.tubeKept_of_positions {Tag : Type} {M K N d : ℕ}
    {G : FlagSignature M K} {c : Space N} {Y : Fin (d+1) → RealPacketField Tag G N c}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k ↪o Fin K}
    (H : StageChain source free Y B) (old : Space K → Prop)
    (cuts : ∀ p ∈ H.path, p.TubesSlice old) :
    TubeKept H.initialFreeDomain old (Y 0).core := by
  induction H with
  | start O h => exact TubeKept.start _ old
  | @absorb _ _ _ _ Y B H r f adm ok pos can ih =>
    rw [StageChain.path, Position.tubesSlice_append (E := H.endpoint) old] at cuts
    exact (ih cuts.1).restriction (Stage.store_restriction Y B f ok r can)
  | move H M ok points ih =>
    rw [StageChain.path, Position.tubesSlice_append (E := H.endpoint) old] at cuts
    exact TubeKept.move M ok (ih cuts.1)
  | @implicit _ _ _ _ b u Y B H idx r reg ok s strict along ih =>
    rw [StageChain.path, Position.tubesSlice_append (E := H.endpoint) old] at cuts
    exact TubeKept.solve ((Stage.solveWithRaws Y B idx r reg).get ok) (ih cuts.1) (fun _ x => x)
  | adjust H offset small fixed ok ih =>
    rw [StageChain.path, Position.tubesSlice_append (E := H.endpoint) old] at cuts
    exact ih cuts.1
  | narrow H U W cut points ih =>
    rw [StageChain.path, Position.tubesSlice_append (E := H.endpoint) old] at cuts
    have keeps := cuts.2 rfl U W rfl
    exact TubeKept.cut_tube (cut.choose 0) (ih cuts.1) (fun _ x => x)
      (fun V E => (keeps V E).mono fun _ ha v hv near ok => ha v hv near ok)
  | subsequence H s strict ih =>
    rw [StageChain.path, Position.tubesSlice_append (E := H.endpoint) old] at cuts
    exact ih cuts.1

#print axioms TubeKept.cut_tube
#print axioms StageChain.tubeKept_of_positions

end Hilbert16.CleanRoom
