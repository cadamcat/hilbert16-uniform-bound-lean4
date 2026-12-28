import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Indexing the reference widths by the selected center

Every index map in the history is strictly increasing. At a retained
index the numerical width is therefore that of the unique selected
center point. The base width is used for common domains, and its
specified power for the transverse comparison.
Source: `05-elimination.tex:43–48,233–252,389–400,425–435,1009–1012`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section Indices

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Position

/-- Every index map of the list is strictly increasing. -/
def IndexMono {N : ℕ} (ps : List (Position source N)) : Prop := ∀ p ∈ ps, StrictMono p.index

theorem IndexMono.append {N : ℕ} (E : Endpoint source) (kept : IndexMono E.path)
    (i : Instruction) (f : Space N → Space (E.n + E.k)) (s : ℕ → ℕ) (hs : StrictMono s) :
    IndexMono (Position.append E E.path i f s) := by
  intro p hp
  rcases List.mem_append.mp hp with old | last
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp old
    exact (kept q hq).comp hs
  · obtain rfl := List.mem_singleton.mp last
    exact hs

end Position

theorem StageChain.indexMono {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) : Position.IndexMono H.path := by
  induction H with
  | start _ _ => intro p hp; simp [StageChain.path] at hp
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    exact Position.IndexMono.append H.endpoint ih (.absorb f) id
      (fun a => a + (Stage.store_tail Y B f ok r can).choose)
      (fun _ _ hab => Nat.add_lt_add_right hab _)
  | move H M _ _ ih =>
    exact Position.IndexMono.append H.endpoint ih M.instruction (M.input _) id strictMono_id
  | @implicit _ _ _ _ b u Y B H idx r reg ok s strict _ ih =>
    exact Position.IndexMono.append H.endpoint ih (.solve b u idx)
      ((Stage.solveWithRaws Y B idx r reg).get ok).input s strict
  | adjust H _ _ _ _ ih =>
    exact Position.IndexMono.append H.endpoint ih .adjust id id strictMono_id
  | narrow H U W _ _ ih =>
    exact Position.IndexMono.append H.endpoint ih (.narrow U W) id id strictMono_id
  | subsequence H s strict ih =>
    exact Position.IndexMono.append H.endpoint ih .select id s strict

namespace Endpoint

/-- The anchor index of an earlier prefix is strictly increasing. -/
theorem indexAt_strictMono {D E : Endpoint source} (h : D.Earlier E) :
    StrictMono (D.indexAt E h) := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · intro a a' lt
    simpa [indexAt] using lt
  · rw [indexAt_before hp]
    exact E.history.chain.indexMono p hp

end Endpoint

end Indices

namespace LiftRequest

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

theorem onClock_at (clock : ℕ → ℕ) (hc : Function.Injective clock)
    (read : ℕ → ℝ) (t : ℕ) : onClock clock read (clock t) = read t := by
  let h : ∃ u, clock u = clock t := ⟨t, rfl⟩
  rw [onClock, dite_eq_left h]
  exact congrArg read (hc (Classical.choose_spec h))

theorem referenceIndex_inj : Function.Injective R.referenceIndex :=
  (Endpoint.indexAt_strictMono R.augmented.2.2.2.1).injective.comp
    (Endpoint.indexAt_strictMono C.earlier).injective

theorem alignedTransverse {V : Segment X I E} {e' r' : ℕ} {M : Layout V e' r'}
    {time : ℕ → ℕ} (h : R.keepsAt M time) :
    ambientReferenceTransverse R ∘ I.indexAt E V.earlier =
      referenceTransverse R ∘ time := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, indices⟩ := h
  funext a
  exact (congrArg (ambientReferenceTransverse R) (indices a)).trans
    (onClock_at _ (referenceIndex_inj R) _ _)

theorem centerClockWidth_at (t : ℕ) :
    centerClockWidth R (J.indexAt D C.earlier t) = referenceWidth R t :=
  onClock_at _ (Endpoint.indexAt_strictMono C.earlier).injective _ _

theorem alignedWidth {V : Segment X I E} {e' r' : ℕ} {M : Layout V e' r'}
    {time : ℕ → ℕ} (h : R.keepsAt M time) :
    R.ambientReferenceWidth ∘ I.indexAt E V.earlier = R.referenceWidth ∘ time := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, indices⟩ := h
  funext a
  exact (congrArg R.ambientReferenceWidth (indices a)).trans
    (onClock_at _ R.referenceIndex_inj _ _)

theorem ambientReferenceTransverse_at (t : ℕ) :
    R.ambientReferenceTransverse (R.referenceIndex t) = R.referenceTransverse t :=
  onClock_at _ R.referenceIndex_inj _ _

theorem ambientReferenceWidth_at (t : ℕ) :
    R.ambientReferenceWidth (R.referenceIndex t) = R.referenceWidth t :=
  onClock_at _ R.referenceIndex_inj _ _

#print axioms referenceIndex_inj
#print axioms alignedTransverse
#print axioms alignedWidth
#print axioms centerClockWidth_at
#print axioms ambientReferenceTransverse_at
#print axioms ambientReferenceWidth_at

end LiftRequest
end Hilbert16.CleanRoom
