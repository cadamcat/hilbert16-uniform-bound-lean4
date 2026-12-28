import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
/-! # A common product room for a cofinal narrow retest -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The preimage of the old narrow product intersects the current refined product
in a common room for the matched anchors. The ordinary center and all selected
refined free inputs stay in the actual chart.
Source: `04-calculus.tex:34–42,1107–1137`, `05-elimination.tex:35–48,254–269`. -/
theorem Retention.narrow_rooms {E D : Endpoint source} (p : Retention E D)
    {old new : ℕ → ℕ} (hit : ∀ a, p.project (D.anchors.point (new a)) = E.anchors.point (old a))
    {U : Set (Space E.n)} {W : Set (Space E.k)} (cut : Inside E.field.core U W)
    (oldAnchors : ∀ a, E.anchors.point a ∈ productSet U W) :
    ∃ (V : Set (Space D.n)) (W' : Set (Space D.k)),
      (∀ i, Inside (D.slots i).core V W') ∧
      MapsTo (fun v => v ∘ p.ordinary) V U ∧ MapsTo (fun w => w ∘ p.free) W' W ∧
      ∀ a, D.anchors.point (new a) ∈ productSet V W' := by
  let C := D.field.core
  let V := C.ordinaryDomain ∩ (fun v : Space D.n => v ∘ p.ordinary) ⁻¹' U
  let W' := C.freeDomain ∩ (fun w : Space D.k => w ∘ p.free) ⁻¹' W
  have contOrd : Continuous (fun v : Space D.n => v ∘ p.ordinary) :=
    continuous_pi fun i => continuous_apply (p.ordinary i)
  have contFree : Continuous (fun w : Space D.k => w ∘ p.free) :=
    continuous_pi fun i => continuous_apply (p.free i)
  refine ⟨V, W', ?_, fun _ hx => hx.2, fun _ hx => hx.2, ?_⟩
  · intro j
    refine ⟨C.ordinaryDomain_open.inter (cut.1.preimage contOrd), ?_,
      C.freeDomain_open.inter (cut.2.2.1.preimage contFree), ?_⟩
    · refine ⟨C.ordinary_contains, ?_⟩
      change D.b ∘ p.ordinary ∈ U
      rw [show D.b ∘ p.ordinary = E.b from funext p.base]
      exact cut.2.1
    · intro x hx
      rw [D.history.slot_domain j]
      exact (C.real_domain_product x).mpr ⟨hx.1.1, hx.2.1⟩
  · intro a
    let q := new a
    let x := D.anchors.point q
    have previous := oldAnchors (old a)
    rw [← hit a] at previous
    have original : (fun i => x (Fin.castAdd D.k i)) ∘ p.ordinary ∈ U ∧
        (fun i => x (Fin.natAdd D.n i)) ∘ p.free ∈ W := by
      simpa only [productSet, Set.mem_ofPred, Retention.project, Fin.append_left, Fin.append_right,
        Function.comp_def] using previous
    have present := (C.real_domain_product x).mp (D.anchors.admissible q)
    exact ⟨⟨present.1, original.1⟩, ⟨present.2, original.2⟩⟩

/-- Take a tail on which the projected anchors agree before making the common cut.
Source: `04-calculus.tex:34–42,1107–1137`, `05-elimination.tex:35–48,254–269`. -/
theorem Retention.cofinal_narrow_rooms {E D : Endpoint source} (p : Retention E D)
    {sub : ℕ → ℕ} (same : p.SameStage sub)
    {U : Set (Space E.n)} {W : Set (Space E.k)} (cut : Inside E.field.core U W)
    (oldAnchors : ∀ a, E.anchors.point a ∈ productSet U W) :
    ∃ (V : Set (Space D.n)) (W' : Set (Space D.k)) (N : ℕ),
      (∀ i, Inside (D.slots i).core V W') ∧
      MapsTo (fun v => v ∘ p.ordinary) V U ∧ MapsTo (fun w => w ∘ p.free) W' W ∧
      ∀ a, D.anchors.point (a + N) ∈ productSet V W' := by
  obtain ⟨N, late⟩ := eventually_atTop.mp same.2.1
  obtain ⟨V, W', inside, ordinary, free, anchors⟩ :=
    p.narrow_rooms (new := fun a => a + N) (old := fun a => sub (a + N))
      (fun a => late _ (Nat.le_add_left N a)) cut oldAnchors
  exact ⟨V, W', N, inside, ordinary, free, anchors⟩

#print axioms Retention.narrow_rooms
#print axioms Retention.cofinal_narrow_rooms

end Hilbert16.CleanRoom
