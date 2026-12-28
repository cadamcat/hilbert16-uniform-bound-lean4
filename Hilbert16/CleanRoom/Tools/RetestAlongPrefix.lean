import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.RetestAlongHistory
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Transport
/-! # Transporting the input tests to an earlier calculated prefix -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E E' I J D : Endpoint source}

private def CorrectedFrom (I E J : Endpoint source) (g : Retention I J) (v t : ℕ → ℕ) : Prop :=
  ∀ (C : Endpoint source) (start : I.Earlier C) (later : C.Earlier E),
    C.path.getLast?.map Position.instruction = some .adjust →
    ∃ y : ℕ → Space (J.n + J.k),
      (∀ a, g.project (y a) = I.inputAt C start (C.anchors.point (C.indexAt E later (v a)))) ∧
      (∀ a i, i ∉ range g.position → y a i = J.anchors.point (t a) i) ∧
      RegimeAt J.field.core y ∧
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
        ∀ x, dist (J.field.ordinaryInput x) J.b < r →
          dist (J.field.freeInput x) (J.field.freeInput (y a)) < ε →
          x ∈ J.field.core.realDomain ∧ g.project x ∈ I.field.core.realDomain ∧
          J.input x = I.input (g.project x) ∧ g.matchesAt x

private theorem CorrectedFrom.prefix (g : Retention I J) {u v : ℕ → ℕ} (h : E.Earlier E')
    (corrected : CorrectedFrom I E' J g v u) :
    CorrectedFrom I E J g (E.indexAt E' h ∘ v) u := by
  intro C start later last
  obtain ⟨y, projected, rest⟩ := corrected C start (later.trans h) last
  refine ⟨y, fun a => ?_, rest⟩
  have clock : C.indexAt E' (later.trans h) (v a) =
      C.indexAt E later (E.indexAt E' h (v a)) := congrFun (Endpoint.indexAt_trans later h) (v a)
  exact (projected a).trans (congrArg (fun q => I.inputAt C start (C.anchors.point q)) clock)

private theorem CorrectedFrom.transport {I' : Endpoint source} (g : Retention I J)
    (h : I = I') {u v : ℕ → ℕ} (corrected : CorrectedFrom I E J g v u) :
    CorrectedFrom I' E J (h ▸ g) v u := by
  subst I'
  exact corrected

/-- The matching for an earlier stage is the given matching composed
with the actual suffix index of that stage. -/
theorem FloorPlan.correctedAt_prefix (h : E.Earlier E') (g : Retention E'.first J)
    {u v : ℕ → ℕ} (corrected : FloorPlan.correctedAt (V := E') g v u) :
    FloorPlan.correctedAt (V := E) (h.first_eq.symm ▸ g) (E.indexAt E' h ∘ v) u :=
  CorrectedFrom.transport g h.first_eq.symm (CorrectedFrom.prefix g h corrected)

theorem Retention.primitive_transport_first {I' : Endpoint source} (h : I = I') (g : Retention I J)
    {s : ℕ → ℕ} (primitive : g.Primitive s) : (h ▸ g : Retention I' J).Primitive s := by
  subst I'
  exact primitive

theorem Retention.sameInsertion_transport_first {I' : Endpoint source} (h : I = I') (g : Retention I J)
    (p : Retention E D) : p.sameInsertion (h ▸ g : Retention I' J) ↔ p.sameInsertion g := by
  subst I'
  rfl

/-- Call the replay of the actual prefix on the old suffix clock.
All added references still use the original given refined clock. -/
theorem ReplayAlongHistory.prefix (replay : ReplayAlongHistory E) (h : E.Earlier E')
    (g : Retention E'.first J) (s u v : ℕ → ℕ) (prim : g.Primitive s)
    (hu : StrictMono u) (hv : StrictMono v) (tick : ∀ a, J.index (u a) = E'.index (v a))
    (corrected : FloorPlan.correctedAt (V := E') g v u) :
    Reached source fun D => D.first = J ∧
      ∃ (p : Retention E D) (w : ℕ → ℕ), StrictMono w ∧ p.sameInsertion g ∧
        p.chronological (E.indexAt E' h ∘ v ∘ w) ∧
        (∀ a, p.project (D.anchors.point a) = E.anchors.point (E.indexAt E' h (v (w a)))) ∧
        p.KeepsAddedAt J (u ∘ w) ∧
        D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain) ∧
        p.CorrectionsKeepAdded := by
  let q : Retention E.first J := h.first_eq.symm ▸ g
  obtain ⟨mono, clock⟩ := Endpoint.ancestor_clock h
  obtain ⟨Tag,M,K,N,d,G,c,Y,B,H,first,p,w,hw,ins,chron,hit,keep,cuts,kept⟩ :=
    replay J q s u (E.indexAt E' h ∘ v) (g.primitive_transport_first h.first_eq.symm prim)
      hu (mono.comp hv) (fun a => (tick a).trans (congrFun clock (v a)).symm)
      (FloorPlan.correctedAt_prefix h g corrected)
  exact H.endpoint.reached _ ⟨first,p,w,hw,
    (Retention.sameInsertion_transport_first h.first_eq.symm g p).mp ins,chron,hit,keep,cuts,kept⟩

/-- If a final free room is smaller, an earlier cut admitting the
larger retained room also admits the smaller retained room. -/
theorem StageChain.cutsAdmit_mono {Tag : Type} {M K N d : ℕ}
    {G : FlagSignature M K} {c : Space N} {Y : Fin (d+1) → RealPacketField Tag G N c}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k ↪o Fin K}
    (H : StageChain source free Y B) {old old' : Space K → Prop}
    (cuts : H.cutsAdmit old) (shrink : ∀ x, old' x → old x) : H.cutsAdmit old' := by
  induction H with
  | start => trivial
  | absorb H _ _ _ _ _ _ ih | move H _ _ _ ih | implicit H _ _ _ _ _ _ _ ih
  | adjust H _ _ _ _ ih | subsequence H _ _ ih => exact ih cuts
  | narrow H U W cut points ih =>
    exact ⟨ih cuts.1,fun v hv adm => cuts.2 v hv (shrink v adm)⟩

/-- Read the earlier free-room inclusion with a specified equality of free dimensions. -/
theorem Endpoint.Earlier.free_subset_cast {E D : Endpoint source}
    (prior : E.Earlier D) (same : E.k = D.k) {x : Space D.k}
    (inside : x ∈ D.field.core.freeDomain) :
    (fun j : Fin E.k => x (Fin.cast same j)) ∈ E.field.core.freeDomain := by
  obtain ⟨hk,subset⟩ := prior.free_subset
  have membership := subset x inside
  have eq : hk = same := Subsingleton.elim _ _
  rw [eq] at membership
  exact membership

/-- The insertion is unchanged by composing two successive matched
replays of the same original passive block. -/
theorem Retention.sameInsertion_trans {U V X Y Z W : Endpoint source}
    {p : Retention U V} {q : Retention X Y} {r : Retention Z W}
    (pq : p.sameInsertion q) (qr : q.sameInsertion r) : p.sameInsertion r :=
  ⟨qr.1.trans pq.1, qr.2.1.trans pq.2.1, qr.2.2.1, qr.2.2.2.trans pq.2.2.2⟩

#print axioms FloorPlan.correctedAt_prefix
#print axioms ReplayAlongHistory.prefix
#print axioms StageChain.cutsAdmit_mono
#print axioms Retention.sameInsertion_trans

end Hilbert16.CleanRoom
