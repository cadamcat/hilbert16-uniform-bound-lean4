import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundaryInputs
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OrdinaryColumns
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.PromotionPositions
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedBoundedRequest
import Hilbert16.CleanRoom.Tools.ClosedCopyAdmission
import Hilbert16.CleanRoom.Tools.ClosedReaders
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedBackgroundPartial
import Hilbert16.CleanRoom.Tools.CompletedFreePromotionPartial
import Hilbert16.CleanRoom.Tools.CompletedStageChainTransfer
import Hilbert16.CleanRoom.Tools.FrontRows
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimePullback
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The fixed free residuals of a closed start

On a closed start every new operation keeps the block of the inserted ordinary
inputs, which comes first: a paired operation is a step of a stage comparison
with the same insertion, and a quiet operation is a store, a selection or a cut.
So the rows of the added dependent nodes, read at a front chart of the start,
stay rows up to the start. Before the first coordinate change of a calculation on such a start, a
fresh free residual then has zero partial in every dependent background: the
retained nodes match the old chart, which does not read the fresh input, and the
added nodes are rows in the inserted ordinary block. The admission of the
retained free inputs holds along every regime of the start.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–131,233–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Retention

/-- A quiet operation keeps every first block. -/
theorem quiet_keepsFirst (e : ℕ) (i : Instruction) (h : Retention.quiet i) : KeepsFirst e i := by
  cases i <;> first | trivial | exact (h : False).elim

/-- Every new operation of a closed pairing keeps the inserted block, which
comes first. -/
theorem ClosedPairs.keeps {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool} :
    {xs : List (Position source (X.n+X.k))} → {ys : List (Position source (D.n+D.k))} →
    ClosedPairs p s front last xs ys strict → ∀ q ∈ ys, KeepsFirst (D.n - X.n) q.instruction
  | _, _, .nil => fun q hq => by cases hq
  | _, _, .pair g _ _ _ _ _ step _ rest => fun q hq => by
      rcases List.mem_cons.mp hq with rfl | tail
      · obtain ⟨_, ins, st, _⟩ := step
        have k := g.step_keeps ins.2.2.1 st
        rw [ins.2.2.2] at k
        exact k
      · exact ClosedPairs.keeps rest q tail
  | _, _, .quiet extra _ rest => fun q hq => by
      rcases List.mem_cons.mp hq with rfl | tail
      · exact quiet_keepsFirst _ _ extra.1
      · exact ClosedPairs.keeps rest q tail
  | _, _, .frontAdjust correction rest => fun q hq => by
      rcases List.mem_cons.mp hq with rfl | tail
      · rw [correction]
        trivial
      · exact ClosedPairs.keeps rest q tail

/-- The rows of the added dependent nodes at a front chart stay rows along a
closed pairing of the two whole paths. -/
theorem ClosedPairs.rows_along {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool} (pairs : ClosedPairs p s front last X.path D.path strict)
    (rows : p.FrontRows) :
    ∀ i, i ∉ range p.node → i ∉ range D.F.freeNode →
      ∃ f : Space (D.n-X.n) → ℝ, AnalyticAt ℝ f 0 ∧ RowAlong D.field.core (D.n-X.n) f i := by
  intro i fresh dep
  obtain ⟨R, ⟨RD, _⟩, _, all⟩ := rows
  obtain ⟨f, an, start⟩ := all i fresh
  exact ⟨f, an, StageChain.rows_kept_from D.history.chain RD pairs.keeps start i rfl dep⟩

end Retention

namespace StageHistory

variable {Tag Tag' : Type} {M N K d d' : ℕ}
  {G : FlagSignature M K} {c c' : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c}
  {Z : Fin (d'+1) → RealPacketField Tag' G N c'}
  {B : PacketRegimeWitness (Y 0).core} {D : PacketRegimeWitness (Z 0).core}
  {X : Endpoint source}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- `inserted_free_partials_unchanged` with the admission of the retained free
inputs along every regime of the start. -/
theorem inserted_free_partials_admitted (H : StageHistory source Y B) (H' : StageHistory source Z D)
    (ret : Retention X H.endpoint)
    (earlier : H.endpoint.Earlier H'.endpoint) (map : H.endpoint.inputAt H'.endpoint earlier = id)
    (compare : ret.MatchesAlongFree) (passive : ret.Passive)
    (rows : ∀ i, i ∉ range ret.node → i ∉ range G.freeNode →
      ∃ f : Space (N-X.n) → ℝ, AnalyticAt ℝ f 0 ∧ RowAlong (Y 0).core (N-X.n) f i)
    (admits : ret.AdmitsAll)
    (W : PacketRegimeWitness (Z 0).core)
    (j : Fin K) (fresh : j ∉ range ret.free) :
    ∀ᶠ a in atTop, ∀ i, i ∉ range G.freeNode →
      Target.backgroundPartial (Z 0).core (W.point a) (Pi.single (Fin.natAdd N j) 1) i = 0 := by
  obtain ⟨same,scale⟩ := earlier.current
  have inside (x : Space (N+K)) (hx : x ∈ (Z 0).core.realDomain) :
      x ∈ (Y 0).core.realDomain := by
    have read := earlier.inside x hx
    rwa [map] at read
  have background (i : Fin M) (dep : i ∉ range G.freeNode) (x : Space (N+K))
      (hx : x ∈ (Z 0).core.realDomain) :
      (Z 0).core.realBackgroundFunction x i = (Y 0).core.realBackgroundFunction x i := by
    apply dependent_background (inside x hx) hx dep
    have values : (Z 0).scale x = (Y 0).scale x := by
      funext a
      have read := scale x hx a
      rw [map,Fin.cast_eq_self] at read
      exact read.symm
    rwa [RealPacketField.scale_eq_real _ _ hx,RealPacketField.scale_eq_real _ _ (inside x hx)] at values
  have derivative (i : Fin M) (dep : i ∉ range G.freeNode) (x : Space (N+K))
      (hx : x ∈ (Z 0).core.realDomain) :
      Target.backgroundPartial (Z 0).core x (Pi.single (Fin.natAdd N j) 1) i =
        Target.backgroundPartial (Y 0).core x (Pi.single (Fin.natAdd N j) 1) i := by
    have near : ∀ᶠ y in 𝓝 x, y ∈ (Z 0).core.realDomain := (Z 0).core.realDomain_open.mem_nhds hx
    have germ : (fun y => (Z 0).core.realBackgroundFunction y i) =ᶠ[𝓝 x]
        fun y => (Y 0).core.realBackgroundFunction y i := near.mono fun y hy => background i dep y hy
    change (fderiv ℝ (fun y => (Z 0).core.realBackgroundFunction y i) x) _ =
      (fderiv ℝ (fun y => (Y 0).core.realBackgroundFunction y i) x) _
    rw [Filter.EventuallyEq.fderiv_eq germ]
  apply eventually_of_subseq
  intro φ hφ
  obtain ⟨s,hs,V,read⟩ := earlier.regime_pullback (reindex W φ hφ)
  rw [map,Function.id_comp] at read
  have oldZero := ret.inserted_free_partials compare passive rows V (admits V) j fresh
  refine ⟨s,?_⟩
  filter_upwards [oldZero] with a ha i dep
  rw [derivative i dep _ (W.admissible _)]
  rw [← show V.point a = W.point (φ (s a)) by exact congrFun read a]
  exact ha i dep

end StageHistory

namespace Retention

variable {X I U : Endpoint source}

private theorem natAdd_heq' {a a' k : ℕ} (h : a = a') (i : Fin k) :
    HEq (Fin.natAdd a i) (Fin.natAdd a' i) := by subst a'; rfl

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- `inserted_free_partials_sameInputs` with the admission along every regime of
the start. -/
theorem inserted_free_partials_sameInputs_admitted (p : Retention X I) (same : I.SameInputs U)
    (compare : p.MatchesAlongFree) (passive : p.Passive)
    (rows : ∀ i, i ∉ range p.node → i ∉ range I.F.freeNode →
      ∃ f : Space (I.n-X.n) → ℝ, AnalyticAt ℝ f 0 ∧ RowAlong I.field.core (I.n-X.n) f i)
    (admits : p.AdmitsAll)
    (W : PacketRegimeWitness U.field.core)
    (j : Fin I.k) (fresh : j ∉ range p.free)
    (ξ : Fin (U.n+U.k)) (slot : HEq ξ (Fin.natAdd I.n j)) :
    ∀ᶠ a in atTop, ∀ i, i ∉ range U.F.freeNode →
      Target.backgroundPartial U.field.core (W.point a) (Pi.single ξ 1) i = 0 := by
  have ordinary := same.ordinary_eq
  obtain ⟨h,dim,read⟩ := same
  have frame := h.frame
  rcases I with ⟨Tag,M,K,N,d,G,c,Y,B,H⟩
  rcases U with ⟨Tag',M',K',N',d',G',c',Z,B',H'⟩
  change (⟨M,K,G⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨M',K',G'⟩ at frame
  cases frame
  change N = N' at ordinary
  subst N'
  obtain rfl := eq_of_heq slot
  have map : H.endpoint.inputAt H'.endpoint h = id := by
    funext x i
    exact read x i
  exact H.inserted_free_partials_admitted H' p h map compare passive rows admits W j fresh

end Retention

namespace Segment

variable {X I E : Endpoint source}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Before the first coordinate change of an admitted calculation on a closed
start of the stage kind, a fresh free residual has zero partial in every
dependent background, along every regime of its stage.
Source: `05-elimination.tex:100–131,233–269`. -/
theorem closed_free_residuals_fixed (C : Segment X I E) {strict : Bool}
    (here : C.retention.FrontStage C.clock)
    (pairs : Retention.ClosedPairs C.retention C.clock true true X.path I.path strict)
    (admits : C.retention.AdmitsAll)
    (valid : ∀ j c, C.changes[j]? = some c → C.validChange j c) : C.FreeResidualsFixed := by
  intro j d l b₀ p v read first ξ slot ⟨residual, free⟩ W
  obtain ⟨_,w,ξ₀,_,_,_,_,_,tests,_,_,_⟩ := valid j _ read
  obtain ⟨_,_,_,_,_,_,_,_,freeRead,_,_⟩ := (tests first).1
  have fresh := (freeRead residual free).1
  have models := pairs.rows_along here.2.2.2.2.2
  have same := C.sameInputs_initial (List.getElem?_eq_some_iff.mp read).choose.le first
  have dim := same.ordinary_eq.trans (C.promotion_origin read).1
  have direct : HEq ξ (Fin.natAdd I.n residual) := by
    rw [Promotion.directSlot,free] at slot
    exact slot.trans (Retention.natAdd_heq' dim.symm residual)
  exact C.retention.inserted_free_partials_sameInputs_admitted same here.2.2.1 here.2.1 models admits
    W residual fresh ξ direct

/-- Before the first coordinate change of an admitted calculation on a closed
start, a fresh free residual has zero partial in every dependent background.
On the unchanged start no free residual is fresh.
Source: `05-elimination.tex:100–131,233–269`. -/
theorem closed_free_residuals_fixed_of_closed (solved : SolvedRoomCofinal source)
    (C : Segment X I E) {strict : Bool} (closed : C.retention.Closed C.clock strict)
    (valid : ∀ j c, C.changes[j]? = some c → C.validChange j c) : C.FreeResidualsFixed := by
  have admits := Retention.Closed.admitsAll solved _ le_rfl closed
  rcases closed.unchanged_or_stage with ⟨same, hp, _⟩ | ⟨here, pairs⟩
  · intro j d l b₀ p v read first ξ slot ⟨residual, free⟩ W
    obtain ⟨_,w,ξ₀,_,_,_,_,_,tests,_,_,_⟩ := valid j _ read
    obtain ⟨_,_,_,_,_,_,_,_,freeRead,_,_⟩ := (tests first).1
    have fresh := (freeRead residual free).1
    exfalso
    apply fresh
    subst same
    rw [eq_of_heq hp]
    exact ⟨residual, rfl⟩
  · exact C.closed_free_residuals_fixed here pairs admits valid

end Segment

/-- The fixed free residuals of every admitted calculation on a closed start,
from the rows which every closed start carries at a front chart.
Source: `05-elimination.tex:100–131,233–269`. -/
theorem closedResidualsFixed (solved : SolvedRoomCofinal source) : ClosedResidualsFixed source := by
  intro X I E B closed _ valid
  exact B.closed_free_residuals_fixed_of_closed solved closed valid

namespace Segment

#print axioms Retention.quiet_keepsFirst
#print axioms Retention.ClosedPairs.keeps
#print axioms Retention.ClosedPairs.rows_along
#print axioms StageHistory.inserted_free_partials_admitted
#print axioms Retention.inserted_free_partials_sameInputs_admitted
#print axioms Segment.closed_free_residuals_fixed
#print axioms Segment.closed_free_residuals_fixed_of_closed
#print axioms closedResidualsFixed

end Segment

end Hilbert16.CleanRoom
