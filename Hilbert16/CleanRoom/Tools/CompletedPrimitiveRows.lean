import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.CompletedBackgroundPartial
import Hilbert16.CleanRoom.Tools.CompletedPrimitiveRealCompare
import Hilbert16.CleanRoom.Transport
/-! # The real ordinary background germs of a matched primitive -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source}

/-- The real scalar of an empty history is the original scalar at
the actual primitive input map. -/
theorem Endpoint.empty_real_value (E : Endpoint source) (empty : E.path = [])
    (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
    E.field.value x = P.value (E.input x) := by
  rcases E with ⟨Tag,M,K,N,d,G,c,Y,B,⟨free,H⟩⟩
  change H.path = [] at empty
  cases H
  case start O same => exact O.real_value x hx
  all_goals simp [StageChain.path,Position.append] at empty

namespace Retention

set_option maxHeartbeats 6000000 in
/-- The matched real ordinary room determines the retained primitive
background germ. The ordinary expressions therefore agree near the
base independently of whether some other free tuple is admitted
in the earlier chart. -/
theorem SameStage.retained_background_germ {p : Retention E D} {s : ℕ → ℕ}
    (stage : p.SameStage s) (i : Fin E.m) (dep : i ∉ range E.F.freeNode)
    (f : Space E.n → ℝ) (g : Space D.n → ℝ)
    (old : ∀ x ∈ E.field.core.realDomain,
      E.field.core.realBackgroundFunction x i = f (E.field.ordinaryInput x))
    (fresh : ∀ x ∈ D.field.core.realDomain,
      D.field.core.realBackgroundFunction x (p.node i) = g (D.field.ordinaryInput x)) :
    g =ᶠ[𝓝 D.b] f ∘ coordinateSelector p.ordinary := by
  obtain ⟨r,hr,room⟩ := stage.2.2.2.1
  obtain ⟨a,ε,hε,shared⟩ := room.exists
  filter_upwards [ball_mem_nhds D.b hr] with u hu
  let x := Fin.append u (D.field.freeInput (D.anchors.point a))
  have ord : D.field.ordinaryInput x = u := funext fun j => Fin.append_left _ _ _
  have free : D.field.freeInput x = D.field.freeInput (D.anchors.point a) := funext fun j => Fin.append_right _ _ _
  obtain ⟨hx,hy,_,scale,slots⟩ := shared x (by rw [ord]; exact mem_ball.mp hu) (by rwa [free,dist_self])
  have bg := p.matched_background_value hx hy ⟨scale,slots⟩ i dep
  have projected : E.field.ordinaryInput (p.project x) = coordinateSelector p.ordinary u := by
    funext j
    simp [Retention.project,RealPacketField.ordinaryInput,x]
  rw [old _ hy,fresh _ hx,ord,projected] at bg
  exact bg

end Retention

section Row

variable {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : PacketCore Tag G N c} {B : PacketRegimeWitness Y}
  {e : ℕ} {f : Space e → ℝ} {i : Fin M}

/-- A row that is already an ordinary function on its primitive
real chart has the same ordinary germ as any representation
verified on every admitted regime of that chart. -/
theorem RowAlong.framed_germ (row : RowAlong Y e f i) (B : PacketRegimeWitness Y) (g : Space N → ℝ)
    (read : ∀ x ∈ Y.realDomain, Y.realBackgroundFunction x i = g (packetOrdinaryInput x)) :
    g =ᶠ[𝓝 c] f ∘ coordinateSelector (Fin.castLE row.choose) := by
  let test (x : Space (N+K)) :=
    Y.realBackgroundFunction x i = f (coordinateSelector (Fin.castLE row.choose) (packetOrdinaryInput x))
  have tested (W : PacketRegimeWitness Y) : ∀ᶠ a in atTop, test (W.point a) := row.choose_spec W
  obtain ⟨r,hr,room⟩ := ordinary_free_box B test tested 1
  obtain ⟨ρ,hρ,ordinary⟩ := Metric.mem_nhds_iff.mp (Y.ordinaryDomain_open.mem_nhds Y.ordinary_contains)
  obtain ⟨a,compare⟩ := room.exists
  filter_upwards [ball_mem_nhds c (lt_min hr hρ)] with u hu
  let x := Fin.append u (packetFreeInput (B.point a))
  have ord : packetOrdinaryInput x = u := funext fun j => Fin.append_left _ _ _
  have free : packetFreeInput x = packetFreeInput (B.point a) := funext fun j => Fin.append_right _ _ _
  have near := lt_min_iff.mp (mem_ball.mp hu)
  have inside : x ∈ Y.realDomain := (Y.real_domain_product _).mpr
    ⟨by change packetOrdinaryInput x ∈ Y.ordinaryDomain; rw [ord]; exact ordinary (mem_ball.mpr near.2),
      by change packetFreeInput x ∈ Y.freeDomain; rw [free]; exact ((Y.real_domain_product _).mp (B.admissible a)).2⟩
  have equal := compare x inside
    (fun j => by change dist (packetOrdinaryInput x j) (c j) < r; rw [ord]
                 exact (dist_le_pi_dist u c j).trans_lt near.1)
    (fun j => by change |packetFreeInput x j-packetFreeInput (B.point a) j| ≤ 1; rw [free,sub_self,abs_zero]; exact zero_le_one)
  change Y.realBackgroundFunction x i = f (coordinateSelector (Fin.castLE row.choose) (packetOrdinaryInput x)) at equal
  rwa [read x inside,ord] at equal

end Row

#print axioms Endpoint.empty_real_value
#print axioms Retention.SameStage.retained_background_germ
#print axioms RowAlong.framed_germ

end Hilbert16.CleanRoom
