import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Tools.BoundedSquareComposition
import Hilbert16.CleanRoom.Tools.ComposedSquareInverse
import Hilbert16.CleanRoom.Tools.PlainLayoutReading
import Hilbert16.CleanRoom.Tools.PlainTerminalProfile
/-! # The inverse loss of the plain prefix followed by the lift

Read in the coordinates of the lift, the original physical output of the plain
prefix followed by the lift is, near the anchors, the square of the plain prefix
at the reading of the lift applied to the square of the lift: the lift reads its
whole physical input from its square and its fixed old free inputs, and the
plain prefix assembles exactly that input. So its inverse loss is the loss of
the lift; the plain prefix has a bounded inverse.
Source: `05-elimination.tex:184–201,750–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original physical output of the plain prefix followed by the lift, in
the coordinates of the lift, has the inverse loss of the lift. -/
theorem Layout.lift_chain_jacobian {X W' U D : Endpoint source} (C : Segment X X W') (plain : C.Plain)
    (hitsC : C.Hits) (dim : W'.n = X.n) (VV : Segment W' U D) (hitsV : VV.Hits) {q : ℕ} (M : Layout VV 0 q)
    {ρ : ℕ → ℝ} {ℓ : ℕ}
    (jacC : (C.plain_layout plain dim).JacobianBound id (C.plain_layout plain dim).anchor (fun _ => 1) 0)
    (jacM : M.JacobianBound id M.anchor ρ ℓ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ b in atTop,
      DifferentiableAt ℝ (fun w : Space (W'.n + 0) => X.field.ordinaryInput (C.input (VV.input (M.assemble b w))))
        (M.anchor b) ∧
      (fderiv ℝ (fun w : Space (W'.n + 0) => X.field.ordinaryInput (C.input (VV.input (M.assemble b w))))
        (M.anchor b)).IsInvertible ∧
      ‖(fderiv ℝ (fun w : Space (W'.n + 0) => X.field.ordinaryInput (C.input (VV.input (M.assemble b w))))
        (M.anchor b)).inverse‖ ≤ K * (ρ b ^ ℓ)⁻¹ := by
  rcases W' with ⟨TagW, MW, KW, NW, dW, FW, bW, YW, AW, HW⟩
  change NW = X.n at dim
  subst dim
  let Cl := C.plain_layout plain rfl
  obtain ⟨KC, hKC, boundC⟩ := jacC
  obtain ⟨KM, hKM, boundM⟩ := jacM
  refine ⟨KM * KC, mul_pos hKM hKC, ?_⟩
  filter_upwards [boundM, hitsV.strict.tendsto_atTop.eventually boundC] with b hM hC
  let W' : Endpoint source := ⟨TagW, MW, KW, X.n, dW, FW, bW, YW, AW, HW⟩
  have insideM : M.anchor b ∈ M.domain b := by
    change M.assemble b (M.anchor b) ∈ D.field.core.realDomain
    rw [M.assemble_anchor hitsV]
    exact D.anchors.admissible b
  -- the square of the lift at its anchor is the anchor of the plain prefix
  have center : M.square b (M.anchor b) = Cl.anchor (VV.index b) := by
    have full := M.square_full_input hitsV b (M.anchor b) insideM
    rw [M.assemble_anchor hitsV, hitsV.exact_hit] at full
    refine funext (fun i : Fin X.n => ?_)
    have e := congrFun full (Fin.castAdd W'.k i)
    rw [Fin.append_left] at e
    change M.square b (M.anchor b) i = W'.anchors.point (VV.index b) (Cl.perm (Fin.castAdd X.k i))
    rw [show Cl.perm (Fin.castAdd X.k i) = Fin.castAdd W'.k i from C.plain_layout_ordinary plain rfl i]
    exact e.symm
  have insideC : Cl.anchor (VV.index b) ∈ Cl.domain (VV.index b) := by
    change Cl.assemble (VV.index b) (Cl.anchor (VV.index b)) ∈ W'.field.core.realDomain
    rw [Cl.assemble_anchor hitsC]
    exact W'.anchors.admissible _
  -- near the anchor the chain is the plain square after the square of the lift
  have germ : (fun w : Space (X.n + 0) => X.field.ordinaryInput (C.input (VV.input (M.assemble b w)))) =ᶠ[𝓝 (M.anchor b)]
      Cl.square (VV.index b) ∘ M.square b := by
    filter_upwards [(M.domain_open b).mem_nhds insideM] with w hw
    have full := M.square_full_input hitsV b w hw
    show X.field.ordinaryInput (C.input (VV.input (M.assemble b w))) = Cl.square (VV.index b) (M.square b w)
    rw [C.plain_layout_square plain rfl, C.plain_layout_assemble plain rfl hitsC]
    congr 2
  have dM : DifferentiableAt ℝ (M.square b) (M.anchor b) := M.square_differentiable insideM
  have dC : DifferentiableAt ℝ (Cl.square (VV.index b)) (M.square b (M.anchor b)) := by
    rw [center]
    exact Cl.square_differentiable insideC
  have invC : (fderiv ℝ (Cl.square (VV.index b)) (M.square b (M.anchor b))).IsInvertible := by
    rw [center]
    exact hC.1
  obtain ⟨diff, inv, norm⟩ := inverse_of_local_composition_between _ (M.square b) (Cl.square (VV.index b))
    (M.anchor b) germ dM dC hM.1 invC
  refine ⟨diff, inv, norm.trans ?_⟩
  have nC : ‖(fderiv ℝ (Cl.square (VV.index b)) (M.square b (M.anchor b))).inverse‖ ≤ KC := by
    rw [center]
    simpa using hC.2
  calc ‖(fderiv ℝ (M.square b) (M.anchor b)).inverse‖ *
        ‖(fderiv ℝ (Cl.square (VV.index b)) (M.square b (M.anchor b))).inverse‖
        ≤ (KM * (ρ b ^ ℓ)⁻¹) * KC :=
          mul_le_mul hM.2 nC (norm_nonneg _) (le_trans (norm_nonneg _) hM.2)
    _ = KM * KC * (ρ b ^ ℓ)⁻¹ := by ring

#print axioms Layout.lift_chain_jacobian

end Hilbert16.CleanRoom
