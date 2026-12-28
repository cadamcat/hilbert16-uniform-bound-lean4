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
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveRoom
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.Transport
/-! # Free domains through a calculation without an explicit cut

Each operation other than an explicit cut keeps admissible free inputs
within a fixed distance of the anchors, on a tail. This property composes
because the free coordinates of the later anchors approach those of the
earlier anchors at the corresponding indices.
Source: `04-calculus.tex:223–241,998–1105`, `05-elimination.tex:96–98,254–262,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

def Instruction.noCut : Instruction → Prop
  | .narrow .. => False
  | _ => True

namespace Endpoint

variable {D E Z : Endpoint source}

/-- The final free domain contains all nearby free points of the
earlier domain. -/
def KeepsFreeDomain (D E : Endpoint source) : Prop :=
  ∀ (hk : D.k = E.k) (M : ℝ), ∀ᶠ i in atTop, ∀ v : Space E.k,
    (fun j => v (Fin.cast hk j)) ∈ D.field.core.freeDomain →
    (∀ j, |v j - E.anchors.point i (Fin.natAdd E.n j)| ≤ M) →
    v ∈ E.field.core.freeDomain

theorem KeepsFreeDomain.refl (E : Endpoint source) : E.KeepsFreeDomain E :=
  fun _ _ => Eventually.of_forall fun _ _ hv _ => hv

theorem KeepsFreeDomain.trans (a : D.KeepsFreeDomain E) (b : E.KeepsFreeDomain Z)
    (h : E.Earlier Z) : D.KeepsFreeDomain Z := by
  obtain ⟨hk, flow⟩ := inputAt_free h
  have tr := h.tracks_anchors
  intro same M
  filter_upwards [tr.1.eventually (a (same.trans hk.symm) (M + 1)), b hk M, tr.2.2 1 one_pos]
    with i ha hb hc v hv near
  refine hb v (ha (fun j => v (Fin.cast hk j)) ?_ ?_) near
  · simpa only [Fin.cast_cast] using hv
  · intro j
    have e := hc j
    have eq := flow (Z.anchors.point i) (Fin.cast hk j)
    simp only [Fin.cast_cast, Fin.cast_eq_self] at eq
    rw [Function.comp_apply, eq] at e
    exact (abs_sub_le _ (Z.anchors.point i (Fin.natAdd Z.n (Fin.cast hk j))) _).trans
      (add_le_add (near _) e.le)

/-- Every earlier stage from which there has been no explicit cut. -/
def KeepsUncut (E : Endpoint source) : Prop :=
  ∀ D : Endpoint source, D.Earlier E →
    (∀ i ∈ E.instructions.drop D.instructions.length, i.noCut) → D.KeepsFreeDomain E

theorem KeepsUncut.append (old : E.KeepsUncut) (i : Instruction)
    (f : Space (Z.n + Z.k) → Space (E.n + E.k)) (s : ℕ → ℕ)
    (path : Z.path = Position.append E E.path i f s)
    (step : i.noCut → E.KeepsFreeDomain Z) : Z.KeepsUncut := by
  intro D h noCut
  rcases h with rfl | ⟨p, hp, rfl⟩
  · exact KeepsFreeDomain.refl _
  have prev : p.before.Earlier E := by
    rw [path] at hp
    rcases List.mem_append.mp hp with earlier | last
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp earlier
      exact before_earlier hq
    · obtain rfl := List.mem_singleton.mp last
      exact Or.inl rfl
  have le : p.before.instructions.length ≤ E.instructions.length := by
    simp only [instructions, List.length_map]
    rcases prev with eq | ⟨q, hq, eq⟩
    · rw [eq]
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
      rw [← eq, E.ordered j q hj]
      exact (List.getElem?_eq_some_iff.mp hj).choose.le
  have eq : Z.instructions = E.instructions ++ [i] := by
    rw [instructions, path, Position.append_instructions]
  rw [eq, List.drop_append_of_le_length le] at noCut
  exact (old _ prev (fun j hj => noCut _ (List.mem_append_left _ hj))).trans
    (step (noCut _ (List.mem_append_right _ (List.mem_singleton_self _))))
    (at_last_step path).choose

end Endpoint

theorem StageChain.keepsUncut {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) : H.endpoint.KeepsUncut := by
  induction H with
  | start O _ =>
    rintro D (rfl | ⟨p, hp, _⟩) _
    · exact Endpoint.KeepsFreeDomain.refl _
    · exact False.elim (List.not_mem_nil hp)
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    let N := (Stage.store_tail Y B f ok r can).choose
    refine ih.append (.absorb f) id (fun i => i + N) rfl fun _ _ M => ?_
    exact (tendsto_add_atTop_nat N).eventually (Stage.free_store Y B f ok can r M)
  | @move _ _ _ _ _ _ Y B H M ok _ ih =>
    refine ih.append M.instruction (M.input k) id rfl fun _ _ _ =>
      Eventually.of_forall fun _ v hv _ => ?_
    exact (M.free_eq Y ok 0).symm.subset hv
  | @implicit _ _ _ _ b u Y B H idx r reg ok s strict along ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    refine ih.append (.solve b u idx) J.input s rfl fun _ _ M => ?_
    filter_upwards [strict.tendsto_atTop.eventually (J.free_near B M)] with i hi v hv near
    refine hi v hv fun j => ?_
    have a : |v j - along.choose.point i (Fin.natAdd _ j)| ≤ M := near j
    have coord := congrFun (congrFun along.choose_spec i) (Fin.natAdd _ j)
    simp only [eraseGraphState, Fin.append_right] at coord
    rw [← coord]
    exact a
  | adjust H _ _ _ _ ih =>
    exact ih.append .adjust id id rfl fun _ _ _ => Eventually.of_forall fun _ _ hv _ => hv
  | narrow H U W _ _ ih =>
    exact ih.append (.narrow U W) id id rfl fun h => False.elim h
  | subsequence H s _ ih =>
    exact ih.append .select id s rfl fun _ _ _ => Eventually.of_forall fun _ _ hv _ => hv

theorem Endpoint.Earlier.keepsFreeDomain {D E : Endpoint source} (h : D.Earlier E)
    (noCut : ∀ i ∈ E.instructions.drop D.instructions.length, i.noCut) :
    D.KeepsFreeDomain E :=
  E.history.chain.keepsUncut _ h noCut

#print axioms Endpoint.KeepsFreeDomain.trans
#print axioms Endpoint.KeepsUncut.append
#print axioms StageChain.keepsUncut
#print axioms Endpoint.Earlier.keepsFreeDomain

end Hilbert16.CleanRoom
