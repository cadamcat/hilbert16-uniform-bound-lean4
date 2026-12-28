import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.ComparedHistoryIdentity
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.ComparedInputComposition
import Hilbert16.CleanRoom.Tools.RestrictionRegimePullback
import Hilbert16.CleanRoom.Tools.SelectedHistoryIdentity
import Hilbert16.CleanRoom.Tools.StageCommonAlong
/-! # The common comparison on actual narrowed rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Tag Tag' : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {Z : Fin (d+1) → RealPacketField Tag' G N c}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Narrowing the two lists to admitted product rooms retains their
common comparison on every common admitted new regime. -/
theorem narrow_common_along (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (common : Stage.CommonAlong Y Z)
    (U : Set (Space N)) (W : Set (Space K)) (cut : Stage.cuttable Y U W)
    (inside : ∀ a, B.point a ∈ productSet U W)
    (U' : Set (Space N)) (W' : Set (Space K)) (cut' : Stage.cuttable Z U' W')
    (inside' : ∀ a, B'.point a ∈ productSet U' W') :
    Stage.CommonAlong (Stage.cut Y U W cut) (Stage.cut Z U' W' cut') := by
  intro V
  apply eventually_of_subseq
  intro φ hφ
  let E' := H'.narrow U' W' cut' inside'
  let g := H'.narrow_earlier U' W' cut' inside'
  obtain ⟨s,hs,L,read⟩ := g.regime_pullback (reindex V φ hφ)
  have input := (Endpoint.at_last_step (D := H'.endpoint) (E := E'.endpoint) (i := .narrow U' W') (f := id) (s := id) rfl).choose_spec.1
  rw [input,Function.id_comp] at read
  refine ⟨s,?_⟩
  filter_upwards [common L] with a cmp hx
  let x := V.point (φ (s a))
  have hy : x ∈ (Stage.cut Z U' W' cut' 0).core.realDomain := V.admissible _
  have oldInside : x ∈ (Y 0).core.realDomain := (cut.choose 0).2.2.2 hx
  rw [read] at cmp
  have same := cmp oldInside
  refine ⟨fun i => same.1 i,?_⟩
  have left := (recutField_restriction U W (Y 0) (cut.choose 0) (cut.choose_spec.complex 0)).scale x hx
  have right := (recutField_restriction U' W' (Z 0) (cut'.choose 0) (cut'.choose_spec.complex 0)).scale x hy
  exact left.trans (same.2.trans right.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The literal old cut can be replayed whenever its very product
room is admitted by the new field. If only a smaller room is
admitted, the preceding comparison theorem applies to that cut. -/
theorem compared_narrow (H : StageHistory source Y B) (calculus : Packages.FormulaPacketClosure source)
    (U : Set (Space N)) (W : Set (Space K)) (cut : Stage.cuttable Y U W)
    (inside : ∀ a, B.point a ∈ productSet U W)
    (allowed : ∀ {Tag' : Type} {Z : Fin (d+1) → RealPacketField Tag' G N c}
      {B' : PacketRegimeWitness (Z 0).core}, Stage.CommonAlong Y Z →
        (∀ a, B'.point a ∈ productSet U W) → Inside (Z 0).core U W) :
    Endpoint.ComparedStep H.endpoint (H.narrow U W cut inside).endpoint (.narrow U W) := by
  intro h t Q W₀ read U' replay
  obtain ⟨Tag',Z,B',H',rfl,free,points,clock,common⟩ := replay
  let E := H.narrow U W cut inside
  have maps := (Endpoint.at_last_step (D := H.endpoint) (E := E.endpoint) (i := .narrow U W)
    (f := id) (s := id) rfl).choose_spec
  have pEq : B'.point = Q.point := by
    have eq : W₀.point = Q.point := by
      change W₀.point = H.endpoint.inputAt E.endpoint h ∘ Q.point at read
      rw [maps.1] at read
      exact read
    exact points.trans eq
  have inside' (a : ℕ) : B'.point a ∈ productSet U W := by rw [pEq]; exact Q.admissible a
  have adm' : Inside (Z 0).core U W := allowed common inside'
  have cut' := (calculus.1 H'.endpoint).2.2 U W adm' inside'
  let E' := H'.narrow U W cut' inside'
  let g := H'.narrow_earlier U W cut' inside'
  have maps' := (Endpoint.at_last_step (D := H'.endpoint) (E := E'.endpoint) (i := .narrow U W)
    (f := id) (s := id) rfl).choose_spec
  have ref : E.endpoint.ComparedFieldsAt E'.endpoint (Q.point ∘ id) (t ∘ id) := by
    refine ⟨Tag',Stage.cut Z U W cut',E'.endpoint.anchors,E',rfl,free,pEq,?_,?_⟩
    · exact Endpoint.selected_step_clock h g t id clock maps'.2
    · exact H.narrow_common_along H' common U W cut inside U W cut' inside'
  refine ⟨E'.endpoint,g,id,strictMono_id,ref,H'.narrow_instructions U W cut' inside',?_,maps'.2⟩
  rw [maps'.1,maps.1]

#print axioms narrow_common_along
#print axioms compared_narrow

end StageHistory
end Hilbert16.CleanRoom
