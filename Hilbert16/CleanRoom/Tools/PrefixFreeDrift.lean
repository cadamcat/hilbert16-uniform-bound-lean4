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
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! Absolute free-coordinate errors along a finite chronological prefix.
Source: `05-elimination.tex:383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Position

/-- The free values differ from their indexed earlier anchors by
absolute errors tending to zero. -/
def FreeDrift {n k : ℕ} (ps : List (Position source (n + k)))
    (x : ℕ → Space (n + k)) : Prop :=
  ∀ p ∈ ps, ∃ hk : p.before.k = k, ∀ j : Fin k,
    Tendsto (fun a => x a (Fin.natAdd n j) -
      p.before.anchors.point (p.index a) (Fin.natAdd p.before.n (Fin.cast hk.symm j)))
      atTop (𝓝 0)

theorem FreeDrift.append {n k : ℕ} (E : Endpoint source) (hk : E.k = k)
    (old : FreeDrift (n := E.n) (k := E.k) E.path E.anchors.point)
    (i : Instruction) (f : Space (n + k) → Space (E.n + E.k)) (s : ℕ → ℕ)
    (hs : StrictMono s) (x : ℕ → Space (n + k))
    (near : ∀ j : Fin k, Tendsto (fun a => x a (Fin.natAdd n j) -
      E.anchors.point (s a) (Fin.natAdd E.n (Fin.cast hk.symm j))) atTop (𝓝 0)) :
    FreeDrift (n := n) (k := k) (Position.append E E.path i f s) x := by
  intro p hp
  rcases List.mem_append.mp hp with earlier | last
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp earlier
    obtain ⟨h, prev⟩ := old q hq
    refine ⟨h.trans hk, fun j => ?_⟩
    have limit := (near j).add ((prev (Fin.cast hk.symm j)).comp hs.tendsto_atTop)
    simpa only [Function.comp_apply, Fin.cast_cast, sub_add_sub_cancel, add_zero] using limit
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨hk, near⟩

end Position

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The only free-coordinate errors in a history are the finite
absolute corrections. Absorption, solving, restriction, and ordinary
coordinate replacements preserve them on the new clock. -/
theorem StageChain.freeDrift {free : Fin k₀ ↪o Fin k} (H : StageChain source free Y B) :
    Position.FreeDrift (n := n) (k := k) H.path B.point := by
  induction H with
  | start O _ => intro p hp; simp [StageChain.path] at hp
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    apply Position.FreeDrift.append (E := H.endpoint) rfl ih (.absorb f) id
      (fun a => a + (Stage.store_tail Y B f ok r can).choose) (fun _ _ h => Nat.add_lt_add_right h _)
    intro j
    change Fin k at j
    change Tendsto (fun a => B.point (a + (Stage.store_tail Y B f ok r can).choose) (Fin.natAdd _ j) -
      B.point (a + (Stage.store_tail Y B f ok r can).choose) (Fin.natAdd _ j)) atTop (𝓝 0)
    simp
  | @move _ _ l _ _ _ Y B H M ok points ih =>
    apply Position.FreeDrift.append (E := H.endpoint) rfl ih M.instruction (M.input k) id strictMono_id
    intro j
    change Fin k at j
    change Tendsto (fun a => points.choose.point a (Fin.natAdd l j) - B.point a (Fin.natAdd _ j)) atTop (𝓝 0)
    rw [points.choose_spec]
    simp only [Move.free_sample, sub_self]
    exact tendsto_const_nhds
  | @implicit _ _ _ _ b u Y B H idx r reg ok s hs along ih =>
    apply Position.FreeDrift.append (E := H.endpoint) rfl ih (.solve b u idx)
      ((Stage.solveWithRaws Y B idx r reg).get ok).input s hs
    intro j
    change Fin k at j
    change Tendsto (fun a => along.choose.point a (Fin.natAdd _ j) - B.point (s a) (Fin.natAdd _ j)) atTop (𝓝 0)
    rw [along.choose_spec]
    simp only [eraseGraphState, Fin.append_right, sub_self]
    exact tendsto_const_nhds
  | @adjust _ n d b Y B H offset small fixed ok ih =>
    apply Position.FreeDrift.append (E := H.endpoint) rfl ih .adjust id id strictMono_id
    intro j
    change Fin k at j
    change Tendsto (fun a => ok.choose.point a (Fin.natAdd n j) - B.point a (Fin.natAdd n j)) atTop (𝓝 0)
    rw [ok.choose_spec]
    have h := tendsto_pi_nhds.mp small (Fin.natAdd n j)
    change Tendsto (fun a => offset a (Fin.natAdd n j)) atTop (𝓝 0) at h
    simpa only [Pi.add_apply, add_sub_cancel_left] using h
  | narrow H U W h points ih =>
    apply Position.FreeDrift.append (E := H.endpoint) rfl ih (.narrow U W) id id strictMono_id
    intro j
    change Fin k at j
    change Tendsto (fun a => H.endpoint.anchors.point a (Fin.natAdd H.endpoint.n j) -
      H.endpoint.anchors.point a (Fin.natAdd H.endpoint.n j)) atTop (𝓝 0)
    simp
  | subsequence H s hs ih =>
    apply Position.FreeDrift.append (E := H.endpoint) rfl ih .select id s hs
    intro j
    change Fin k at j
    change Tendsto (fun a => H.endpoint.anchors.point (s a) (Fin.natAdd H.endpoint.n j) -
      H.endpoint.anchors.point (s a) (Fin.natAdd H.endpoint.n j)) atTop (𝓝 0)
    simp

namespace Endpoint

variable {D E : Endpoint source}

/-- A prefix and its completed chart have the same original free
values and an absolute vanishing error in every other free input. -/
theorem Earlier.freeDrift (h : D.Earlier E) :
    ∃ hk : D.k = E.k, (∀ j : Fin k₀, ∀ a,
      D.anchors.point (D.indexAt E h a) (Fin.natAdd D.n (D.oldFree j)) =
        E.anchors.point a (Fin.natAdd E.n (E.oldFree j))) ∧
      ∀ j : Fin E.k, Tendsto (fun a => E.anchors.point a (Fin.natAdd E.n j) -
        D.anchors.point (D.indexAt E h a) (Fin.natAdd D.n (Fin.cast hk.symm j))) atTop (𝓝 0) := by
  refine ⟨(h.oldFree).choose, (fun j a => h.anchor_original_free a j), ?_⟩
  rcases h with rfl | ⟨p,hp,rfl⟩
  · intro j
    have eq := indexAt_refl (X := D) (Or.inl rfl)
    rw [eq]
    simp only [id_eq, Fin.cast_eq_self, sub_self]
    exact tendsto_const_nhds
  · rw [indexAt_before hp]
    exact (E.history.chain.freeDrift p hp).choose_spec

end Endpoint

#print axioms StageChain.freeDrift
#print axioms Endpoint.Earlier.freeDrift

end Hilbert16.CleanRoom
