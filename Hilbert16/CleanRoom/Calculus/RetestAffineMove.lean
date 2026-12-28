import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestAffineChoice
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveRegime
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Retaining the actual sampled ordinary affine move -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}

namespace Endpoint

/-- The calculated affine move uses the actual inverse images of all the original samples.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269`. -/
def affineTo (E : Endpoint source) (c : Space E.n) (L : Space E.n ≃L[ℝ] Space E.n)
    (ok : ((Move.affine E.b c L).calculate E.slots).isSome) : Endpoint source :=
  (E.history.chain.move (Move.affine E.b c L) ok (Move.affine_samples E.anchors L ok)).endpoint

theorem affineTo_point (E : Endpoint source) (c : Space E.n) (L : Space E.n ≃L[ℝ] Space E.n)
    (ok : ((Move.affine E.b c L).calculate E.slots).isSome) (a : ℕ) :
    (E.affineTo c L ok).anchors.point a = affinePacketInput E.k c E.b L.symm (E.anchors.point a) :=
  congrFun (Move.affine_samples E.anchors L ok).choose_spec a

theorem first_affineTo (E : Endpoint source) (c : Space E.n) (L : Space E.n ≃L[ℝ] Space E.n)
    (ok : ((Move.affine E.b c L).calculate E.slots).isSome) : (E.affineTo c L ok).first = E.first := by
  have path : (E.affineTo c L ok).path =
      Position.append E E.path (.affine E.b c L) (affinePacketInput E.k E.b c L) id := by
    cases E
    rfl
  unfold Endpoint.first
  rw [path]
  cases E.path <;> rfl

end Endpoint

namespace Retention

variable {E D : Endpoint source} (p : Retention E D)
  {c : Space E.n} {c' : Space D.n} {L : Space E.n ≃L[ℝ] Space E.n} {L' : Space D.n ≃L[ℝ] Space D.n}

/-- The full independent inputs commute with the retained projection at an affine move.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269`. -/
theorem project_affine {b₁ : Space E.n} {b₂ : Space D.n}
    (h : RetainedAffine p.ordinary b₁ c L b₂ c' L') (x : Space (D.n + D.k)) :
    p.project (affinePacketInput D.k b₂ c' L' x) = affinePacketInput E.k b₁ c L (p.project x) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Retention.project, Fin.append_left, affinePacketInput_ordinary]
    exact congrFun (h.project (fun l => x (Fin.castAdd D.k l))) i
  · simp only [Retention.project, Fin.append_right, affinePacketInput_free]

variable (hold : RetainedAffine p.ordinary E.b c L D.b c' L')
  (old : ((Move.affine E.b c L).calculate E.slots).isSome)
  (new : ((Move.affine D.b c' L').calculate D.slots).isSome)

private theorem affine_field_scale_at {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (X : RealPacketField Tag F n b) {x : Space (n + k)} (inside : x ∈ X.core.realDomain) (i : Fin m) :
    X.scale x i = X.core.realScaleFunction x i := by
  unfold RealPacketField.scale
  rw [dif_pos inside]
  exact (X.core.realScale_identity x inside i).symm

/-- The actual new charts have the same inserted ordinary and free indices.
Source: `04-calculus.tex:1121–1133`. -/
def affineMoved : Retention (E.affineTo c L old) (D.affineTo c' L' new) where
  node := p.node
  free := p.free
  ordinary := p.ordinary
  slot := p.slot
  zero := p.zero
  base := fun i => (hold.1 i).2
  original := p.original
  oldFree := p.oldFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

theorem affineMoved_points {sub : ℕ → ℕ} {a : ℕ}
    (hit : p.project (D.anchors.point a) = E.anchors.point (sub a)) :
    (p.affineMoved hold old new).project ((D.affineTo c' L' new).anchors.point a) =
      (E.affineTo c L old).anchors.point (sub a) := by
  rw [Endpoint.affineTo_point, Endpoint.affineTo_point]
  change p.project (affinePacketInput D.k c' D.b L'.symm (D.anchors.point a)) = _
  rw [p.project_affine hold.inverse, hit]

private theorem affineMoved_arrays {i : Fin (E.d + 1)} (arrays : p.arrays i) :
    (p.affineMoved hold old new).arrays i := by
  let M := Move.affine E.b c L
  let N := Move.affine D.b c' L'
  have oldGerm := (((M.calculate E.slots).get old).property.2 i).2.2.2.2.2.2.2.2.2.1
  have newGerm := (((N.calculate D.slots).get new).property.2 (p.slot i)).2.2.2.2.2.2.2.2.2.1
  constructor
  · intro sign γ
    let ν := exponentOfCoordinates E.m γ
    let μ := exponentOfCoordinates D.m (extendScaleCoefficient p.node γ)
    let f : Germ (𝓝 E.b) ℂ := ((E.slots i).core.tree.array sign).coeff ν
    let g : Germ (𝓝 D.b) ℂ := ((D.slots (p.slot i)).core.tree.array sign).coeff μ
    let f' : Germ (𝓝 c) ℂ := ((M.slots E.slots old i).core.tree.array sign).coeff ν
    let g' : Germ (𝓝 c') ℂ := ((N.slots D.slots new (p.slot i)).core.tree.array sign).coeff μ
    let π : Space D.n → Space E.n := coordinateSelector p.ordinary
    have oldOrd : Tendsto (affineOrdinaryMap E.b c L) (𝓝 c) (𝓝 E.b) := by
      simpa only [affineOrdinaryMap_base] using
        (affineOrdinaryMap_analytic E.b c L c).continuousAt.tendsto
    have newOrd : Tendsto (affineOrdinaryMap D.b c' L') (𝓝 c') (𝓝 D.b) := by
      simpa only [affineOrdinaryMap_base] using
        (affineOrdinaryMap_analytic D.b c' L' c').continuousAt.tendsto
    have π' : Tendsto π (𝓝 c') (𝓝 c) := by
      have hc : π c' = c := funext fun j => (hold.1 j).2
      exact hc ▸ (coordinateSelector (𝕜 := ℝ) p.ordinary).continuous.continuousAt
    have hg : (Quotient.out g) =ᶠ[𝓝 D.b] (Quotient.out f ∘ π) :=
      Germ.coe_eq.mp ((Quotient.out_eq g).trans (arrays.1 sign γ))
    have hf' : (Quotient.out f') =ᶠ[𝓝 c] (Quotient.out f ∘ affineOrdinaryMap E.b c L) :=
      Germ.coe_eq.mp ((Quotient.out_eq f').trans (oldGerm sign ν))
    change g' = ((Quotient.out f' ∘ π : Space D.n → ℂ) : Germ (𝓝 c') ℂ)
    rw [show g' = ((Quotient.out g ∘ affineOrdinaryMap D.b c' L' : Space D.n → ℂ) : Germ (𝓝 c') ℂ)
      from newGerm sign μ]
    apply Germ.coe_eq.mpr
    filter_upwards [newOrd.eventually hg, π'.eventually hf'] with x hx hy
    simp only [Function.comp_apply] at hx hy ⊢
    exact hx.trans ((congrArg (Quotient.out f) (hold.project x)).trans hy.symm)
  · intro sign γ j inserted nonzero
    let μ := exponentOfCoordinates D.m γ
    let g : Germ (𝓝 D.b) ℂ := ((D.slots (p.slot i)).core.tree.array sign).coeff μ
    have zero : g = 0 := congrArg Subtype.val (arrays.2 sign γ j inserted nonzero)
    have near : Quotient.out g =ᶠ[𝓝 D.b] (0 : Space D.n → ℂ) :=
      Germ.coe_eq.mp ((Quotient.out_eq g).trans zero)
    have newOrd : Tendsto (affineOrdinaryMap D.b c' L') (𝓝 c') (𝓝 D.b) := by
      simpa only [affineOrdinaryMap_base] using
        (affineOrdinaryMap_analytic D.b c' L' c').continuousAt.tendsto
    apply Subtype.ext
    change (((N.slots D.slots new (p.slot i)).core.tree.array sign).coeff μ : Germ (𝓝 c') ℂ) = 0
    exact (newGerm sign μ).trans (Germ.coe_eq.mpr (newOrd.eventually near))

/-- The old ordinary ball pulls back to a fixed ball around the new base. Free inputs stay
fixed and both signed arrays are the ordinary pullbacks of the old ones.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269`. -/
theorem sameStage_affineMoved {sub : ℕ → ℕ} (same : p.SameStage sub) :
    (p.affineMoved hold old new).SameStage sub := by
  obtain ⟨clock, points, indices, room, arrays⟩ := same
  refine ⟨clock, points.mono fun _ => p.affineMoved_points hold old new, indices, ?_,
    fun _ => p.affineMoved_arrays hold old new (arrays _)⟩
  obtain ⟨r, hr, room⟩ := room
  have maps : Tendsto (affineOrdinaryMap D.b c' L') (𝓝 c') (𝓝 D.b) := by
    simpa only [affineOrdinaryMap_base] using
      (affineOrdinaryMap_analytic D.b c' L' c').continuousAt.tendsto
  obtain ⟨ρ, hρ, ball⟩ := Metric.mem_nhds_iff.mp (maps.eventually (ball_mem_nhds D.b hr))
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [room] with a localRoom
  obtain ⟨ε, hε, checked⟩ := localRoom
  refine ⟨ε, hε, ?_⟩
  intro x ordinary free
  let y := affinePacketInput D.k D.b c' L' x
  have yOrd : dist (D.field.ordinaryInput y) D.b < r := by
    have h := ball (mem_ball.mpr ordinary)
    change dist (affineOrdinaryMap D.b c' L' (packetOrdinaryInput x)) D.b < r at h
    have eq : D.field.ordinaryInput y = affineOrdinaryMap D.b c' L' (packetOrdinaryInput x) :=
      funext (affinePacketInput_ordinary D.b c' L' x)
    exact eq.symm ▸ h
  have yFree : dist (D.field.freeInput y) (D.field.freeInput (D.anchors.point a)) < ε := by
    have xFree : dist (D.field.freeInput x) (D.field.freeInput ((D.affineTo c' L' new).anchors.point a)) < ε := free
    rw [Endpoint.affineTo_point] at xFree
    have eq : D.field.freeInput y = D.field.freeInput x :=
      funext (affinePacketInput_free D.b c' L' x)
    have anchorEq : D.field.freeInput (affinePacketInput D.k c' D.b L'.symm (D.anchors.point a)) =
        D.field.freeInput (D.anchors.point a) := funext (affinePacketInput_free c' D.b L'.symm _)
    rw [eq]
    exact anchorEq ▸ xFree
  obtain ⟨insideD, insideE, input, scales, values⟩ := checked y yOrd yFree
  let M := Move.affine E.b c L
  let N := Move.affine D.b c' L'
  let E' := E.affineTo c L old
  let D' := D.affineTo c' L' new
  have commutes : p.project y = M.input E.k (p.project x) := p.project_affine hold x
  have newMem : x ∈ D'.field.core.realDomain :=
    ((((N.calculate D.slots).get new).property.2 0).2.1 x).mpr insideD
  have oldMem : p.project x ∈ E'.field.core.realDomain :=
    ((((M.calculate E.slots).get old).property.2 0).2.1 (p.project x)).mpr (commutes ▸ insideE)
  refine ⟨newMem, oldMem, ?_, ?_, ?_⟩
  · change D.input y = E.input (M.input E.k (p.project x))
    exact input.trans (congrArg E.input commutes)
  · intro j
    have ns : D'.field.core.realScaleFunction x = D.field.scale y :=
      ((((N.calculate D.slots).get new).property.2 0).2.2.1 x newMem).2
    have os : E'.field.core.realScaleFunction (p.project x) =
        E.field.scale (M.input E.k (p.project x)) :=
      ((((M.calculate E.slots).get old).property.2 0).2.2.1 (p.project x) oldMem).2
    calc
      D'.field.scale x (p.node j) = D'.field.core.realScaleFunction x (p.node j) :=
        affine_field_scale_at D'.field newMem _
      _ = D.field.scale y (p.node j) := congrFun ns _
      _ = E.field.scale (p.project y) j := scales j
      _ = E.field.scale (M.input E.k (p.project x)) j := congrArg (fun w => E.field.scale w j) commutes
      _ = E'.field.core.realScaleFunction (p.project x) j := (congrFun os j).symm
      _ = E'.field.scale (p.project x) j := (affine_field_scale_at E'.field oldMem _).symm
  · intro i
    have hm : p.project x ∈ (E'.slots i).core.realDomain :=
      (E'.history.slot_domain i).symm ▸ oldMem
    have hn : x ∈ (D'.slots (p.slot i)).core.realDomain :=
      (D'.history.slot_domain (p.slot i)).symm ▸ newMem
    change (N.slots D.slots new (p.slot i)).value x = (M.slots E.slots old i).value (p.project x)
    rw [(N.actual D.slots new (p.slot i) hn).2, (M.actual E.slots old i hm).2, ← commutes]
    exact values i

/-- The matched affine change appends the specified change to both histories. All earlier
input maps commute on the corresponding new germs, and the anchor clock is preserved.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269`. -/
theorem chronological_affineMoved {sub : ℕ → ℕ} (same : p.chronological sub) :
    (p.affineMoved hold old new).chronological sub := by
  have passive : (p.affineMoved hold old new).Passive := by
    refine ⟨same.2.1.1, ?_⟩
    intro j added
    exact ((hold.2.2 j added).1).symm.trans (same.2.1.2 j added)
  refine ⟨p.sameStage_affineMoved hold old new same.1, passive, ?_⟩
  obtain ⟨skip, bound, selected, matched⟩ := same.2.2
  let F := affinePacketInput E.k E.b c L
  let G := affinePacketInput D.k D.b c' L'
  let oldStep := fun x : Position source (E.n + E.k) =>
    (⟨x.before, x.instruction, x.input ∘ F, x.index ∘ id⟩ : Position source (E.n + E.k))
  let newStep := fun x : Position source (D.n + D.k) =>
    (⟨x.before, x.instruction, x.input ∘ G, x.index ∘ id⟩ : Position source (D.n + D.k))
  refine ⟨skip, bound, fun hs => Position.append_preserves_leading_selection (selected hs), ?_⟩
  change List.Forall₂ _ (E.path.map oldStep ++ [⟨E, .affine E.b c L, F, id⟩])
    ((Position.append D D.path (.affine D.b c' L') G id).drop skip)
  rw [Position.drop_leading_selection_append bound selected]
  apply List.rel_append
  · apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    apply List.Forall₂.imp _ matched
    intro I J h
    obtain ⟨g, seq, stage, insert, step, clock, maps⟩ := h
    refine ⟨g, seq, stage, insert, step, clock, ?_⟩
    change ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 ((D.affineTo c' L' new).anchors.point a),
      g.project (J.input (G x)) = I.input (F (p.project x))
    filter_upwards [maps] with a near
    let z := (D.affineTo c' L' new).anchors.point a
    have hit : G z = D.anchors.point a := by
      simp only [G, z, Endpoint.affineTo_point]
      exact Move.affine_hit D.b c' L' _
    have cont : Tendsto G (𝓝 z) (𝓝 (D.anchors.point a)) :=
      hit ▸ (affinePacketInput_analytic D.b c' L' z (mem_univ z)).continuousAt
    filter_upwards [cont.eventually near] with x hx
    exact hx.trans (congrArg I.input (p.project_affine hold x))
  · apply List.Forall₂.cons _ (List.Forall₂.nil)
    refine ⟨p, sub, same.1, ⟨HEq.rfl, HEq.rfl, same.2.1, rfl⟩, ?_, ?_, ?_⟩
    · exact Or.inr (Or.inl ⟨c, L, c', L', rfl, rfl, hold⟩)
    · exact Eventually.of_forall fun _ => rfl
    · exact Eventually.of_forall fun _ => Eventually.of_forall (p.project_affine hold)

#print axioms Retention.project_affine
#print axioms Retention.affineMoved_points
#print axioms Retention.sameStage_affineMoved
#print axioms Retention.chronological_affineMoved

end Retention

end Hilbert16.CleanRoom
