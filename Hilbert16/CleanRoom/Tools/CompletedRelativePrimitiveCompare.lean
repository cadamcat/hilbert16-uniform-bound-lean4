import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.CommonPrimitiveScales
import Hilbert16.CleanRoom.Tools.CompletedPrimitiveRows
import Hilbert16.CleanRoom.Tools.StageCommonAlong
/-! # The common real fields of two matched primitive tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T Tag Tag' : Type} {m n k M N K d e : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c}
  {Z : Fin (d+1) → RealPacketField Tag' G N c}
  {B : PacketRegimeWitness (Y 0).core} {D : PacketRegimeWitness (Z 0).core}
  {E : Endpoint source}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two actual primitive retests of the same earlier primitive
have identical real fields near their ordinary base on common
admitted inputs if the newly added row models agree. The retained
rows are compared as ordinary germs using each actual matched
room; no common global admission in the earlier primitive is
needed. The original scalar is read at the identical retained
physical input map. -/
theorem relative_primitive_common (H : StageHistory source Y B) (H' : StageHistory source Z D)
    (p : Retention E H.endpoint) (q : Retention E H'.endpoint) {s t : ℕ → ℕ}
    (prim : p.Primitive s) (prim' : q.Primitive t)
    (node : q.node = p.node) (free : q.free = p.free) (ord : q.ordinary = p.ordinary)
    (rows : ∀ i, i ∉ range p.node → i ∉ range G.freeNode →
      ∃ f : Space e → ℝ, RowAlong (Y 0).core e f i ∧ RowAlong (Z 0).core e f i) :
    Stage.CommonAlong Y Z := by
  obtain ⟨_,⟨C,_,_,_,_,_,read⟩,_⟩ := E.empty_frame prim.1
  obtain ⟨count,⟨CY,_,_,_,_,_,readY⟩,_⟩ := H.endpoint.empty_frame prim.2.1
  obtain ⟨_,⟨CZ,_,_,_,_,_,readZ⟩,_⟩ := H'.endpoint.empty_frame prim'.2.1
  have backgrounds (i : Fin M) : i ∉ range G.freeNode →
      (fun u => CY.background u i) =ᶠ[𝓝 c] fun u => CZ.background u i := by
    intro dep
    by_cases keep : i ∈ range p.node
    · obtain ⟨j,rfl⟩ := keep
      have oldDep : j ∉ range E.F.freeNode := by
        rintro ⟨a,rfl⟩
        exact dep ⟨p.free a,(p.freeNode a).symm⟩
      have left := prim.2.2.2.1.retained_background_germ j oldDep
        (fun u => C.background u j) (fun u => CY.background u (p.node j))
        (fun x hx => congrFun (read x hx).2 j) (fun x hx => congrFun (readY x hx).2 (p.node j))
      have right := prim'.2.2.2.1.retained_background_germ j oldDep
        (fun u => C.background u j) (fun u => CZ.background u (q.node j))
        (fun x hx => congrFun (read x hx).2 j) (fun x hx => congrFun (readZ x hx).2 (q.node j))
      rw [node,ord] at right
      exact left.trans right.symm
    · obtain ⟨f,a,b⟩ := rows i keep dep
      have left := a.framed_germ (B := B) (fun u => CY.background u i) (fun x hx => congrFun (readY x hx).2 i)
      have right := b.framed_germ (B := D) (fun u => CZ.background u i) (fun x hx => congrFun (readZ x hx).2 i)
      exact left.trans right.symm
  have all : ∀ᶠ u in 𝓝 c, ∀ i, i ∉ range G.freeNode → CY.background u i = CZ.background u i := by
    apply eventually_all.mpr
    intro i
    by_cases dep : i ∉ range G.freeNode
    · exact (backgrounds i dep).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (dep h).elim
  have project : (p.project : Space (N+K) → Space (E.n+E.k)) = q.project := by
    funext x
    change Fin.append (fun i => x (Fin.castAdd K (p.ordinary i))) (fun j => x (Fin.natAdd N (p.free j))) =
      Fin.append (fun i => x (Fin.castAdd K (q.ordinary i))) (fun j => x (Fin.natAdd N (q.free j)))
    rw [ord,free] <;> rfl
  have input : H.endpoint.input = H'.endpoint.input := calc
    H.endpoint.input = E.input ∘ p.project := prim.input_eq
    _ = E.input ∘ q.project := congrArg (fun f : Space (N+K) → Space (E.n+E.k) => E.input ∘ f) project
    _ = H'.endpoint.input := prim'.input_eq.symm
  intro W
  filter_upwards [W.ordinary_converges.eventually all] with a bg hx
  have hy := W.admissible a
  have readScale := common_scales_of_backgrounds hx hy (fun i dep => by
    change H.endpoint.field.core.realBackgroundFunction (W.point a) i = H'.endpoint.field.core.realBackgroundFunction (W.point a) i
    rw [(readY _ hx).2,(readZ _ hy).2]
    exact bg i dep)
  have scalar : (Y 0).value (W.point a) = (Z 0).value (W.point a) := by
    exact (H.endpoint.empty_real_value prim.2.1 _ hx).trans (by rw [input]; exact (H'.endpoint.empty_real_value prim'.2.1 _ hy).symm)
  refine ⟨fun i => ?_,?_⟩
  · have zero : i = 0 := Fin.ext (by have lt := i.isLt; change d = 0 at count; omega)
    rw [zero]
    exact scalar
  · rw [RealPacketField.scale_eq_real _ _ hx,RealPacketField.scale_eq_real _ _ hy]
    exact readScale

#print axioms relative_primitive_common

end Hilbert16.CleanRoom.StageHistory
