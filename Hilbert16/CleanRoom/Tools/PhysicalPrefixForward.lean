import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.PhysicalPrefixLayout
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # Forward estimates at the transported boundary points -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X X' I I' U U' : Endpoint source} {B : Segment X I U} {C : Segment X' I' U'}

set_option backward.isDefEq.respectTransparency false in
/-- At the corresponding transported points, the physical source
clock gives identical fixed inputs of the two literal layouts. The
forward estimate transfers on the actual independent source balls. -/
theorem forward_on_paired_fields (L : Layout B e r) (L' : Layout C e r)
    {u : ℕ → ℕ} (physical : X.SelectedFields X' u)
    {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ} (initial : I.FieldsAt I' x s)
    {y : ℕ → Space (U.n+U.k)} {v : ℕ → ℕ} (station : U.FieldsAt U' y v)
    (map : HEq C.atStart B.atStart) (position : HEq C.retention.position B.retention.position)
    (perm : HEq L'.perm L.perm) (records : HEq L'.records L.records)
    (t : ℕ → ℕ) (ht : StrictMono t) (time time' : ℕ → ℕ)
    (point : ℕ → Space (U.n+U.k)) (point' : ℕ → Space (U'.n+U'.k))
    (points : HEq point' (point ∘ t))
    (clock : ∀ a, u (C.index (time' a)) = B.index (time (t a)))
    {ρ ρ' : ℕ → ℝ} (width : ρ' = ρ ∘ t) {order : ℕ} {powers : Powers}
    (assemble : ∀ᶠ a in atTop, L.assemble (time a) (fun i => point a (L.perm (Fin.castAdd X.k i))) = point a)
    (forward : L.forwardAt time (fun a i => point a (L.perm (Fin.castAdd X.k i))) ρ order powers) :
    (∀ᶠ a in atTop, L'.assemble (time' a) (fun i => point' a (L'.perm (Fin.castAdd X'.k i))) = point' a) ∧
    L'.forwardAt time' (fun a i => point' a (L'.perm (Fin.castAdd X'.k i))) ρ' order powers := by
  obtain ⟨BX,HX,rfl,_,readX,_⟩ := physical
  obtain ⟨BI,HI,rfl,_,_,_⟩ := initial
  obtain ⟨BU,HU,rfl,_,_,_⟩ := station
  have sameMap := eq_of_heq map
  have samePosition := eq_of_heq position
  have samePerm := eq_of_heq perm
  have sameRec := eq_of_heq records
  have samePoints := eq_of_heq points
  have input : C.input = B.input := by
    funext z
    unfold Segment.input
    rw [sameMap,C.retention.project_eq,B.retention.project_eq,samePosition]
    rfl
  have assembly(a : ℕ) : L'.assemble (time' a) = L.assemble (time (t a)) := by
    funext z i
    unfold Layout.assemble
    rw [samePerm]
    change Fin.append z (X.field.freeInput (BX.point (C.index (time' a)))) (L.perm.symm i) = _
    rw [readX]
    change Fin.append z (X.field.freeInput (X.anchors.point (u (C.index (time' a))))) (L.perm.symm i) = _
    rw [clock]
  have square(a : ℕ) : L'.square (time' a) = L.square (time (t a)) := by
    funext z
    simp only [Layout.square,Layout.physical,assembly,input]
    rfl
  have output(a : ℕ) : L'.output (time' a) = L.output (time (t a)) := by
    funext z i
    simp only [Layout.output,Layout.record,assembly,sameMap,sameRec]
    rfl
  have domain(a : ℕ) : L'.domain (time' a) = L.domain (time (t a)) := by
    unfold Layout.domain
    rw [assembly]
    rfl
  constructor
  · filter_upwards [ht.tendsto_atTop.eventually assemble] with a ha
    rw [assembly,samePoints,samePerm]
    exact ha
  · obtain ⟨c,K,hc,hK,near⟩ := forward
    refine ⟨c,K,hc,hK,?_⟩
    filter_upwards [ht.tendsto_atTop.eventually near] with a ha
    dsimp only
    rw [samePoints,width,samePerm,domain,square,output]
    exact ha

#print axioms forward_on_paired_fields

end Hilbert16.CleanRoom.Layout
