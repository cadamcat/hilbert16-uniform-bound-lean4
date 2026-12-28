import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.Pending.MapMember
import Hilbert16.FrameMaps.Pending.NumericalCrossLossTransport
import Hilbert16.FramePolynomial.Pending.FrameEstimatesOverlay
import Hilbert16.FramePolynomial.Pending.FrameEstimatesTransport
import Hilbert16.FramePolynomial.Pending.OverlayMonoLeft
import Hilbert16.FramePolynomial.RequestBoundsRestriction
/-! # The map rule for joint frame estimates

Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:95–127,245–313,407–429.
-/

noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open RequestBoundsRestriction FrameEstimateRestriction

/-! ### Joint estimates with one further member -/

/-- The family of a tuple on the frame overlay of a request `S` refining the output `O`. -/
abbrev mjFam {κ : Type} {O : PacketRequest m n k b} (T₀ : ControlledPacketTests F b O κ)
    {S : PacketRequest m n k b} (h : S.Refines O) :
    ControlledPacketTests F b (S.frameOverlay O) κ :=
  T₀.weaken (PacketRequest.frameOverlay_refines_right h) rfl

/-- Raising the minimum side weight keeps the request refined by the original one. -/
theorem mjRefines_raise (R : PacketRequest m n k b) (W : ℝ) : R.Refines (R.raiseSideWeight W) :=
  ⟨Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h, le_max_left _ _, fun _ => le_rfl,
    fun _ h => h, Set.Subset.rfl, le_rfl, le_rfl, le_rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩

/-- The merged common threshold: the comparisons of both thresholds. -/
def mjThreshold (H H' : RateThreshold m) : RateThreshold m :=
  ⟨H.comparisons ++ H'.comparisons⟩

theorem mjThreshold_ready_left {H H' : RateThreshold m} {P : FreePath F} {u : ℝ}
    (h : (mjThreshold H H').Ready P u) : H.Ready P u :=
  fun e he => h e (List.mem_append_left _ he)

theorem mjThreshold_ready_right {H H' : RateThreshold m} {P : FreePath F} {u : ℝ}
    (h : (mjThreshold H H').Ready P u) : H'.Ready P u :=
  fun e he => h e (List.mem_append_right _ he)

/-- The base member of the tuple, read as an index of the pool (`0` is the new member). -/
def mjOld {u : ℕ} (c₀ : Fin u) : Fin (u + 1) → Fin u :=
  fun w => Fin.cases (motive := fun _ => Fin u) c₀ (fun x => x) w

/-- The members of the pool on the target family: the new member's evaluation first, then the old
members' evaluations (given by `Bev`) restricted to the target family. -/
def mjLift {C : PacketCore Tag F n b} {κ : Type} {O R R₁ : PacketRequest m n k b}
    (hR₁ : R₁.Refines O) (hSR : R.Refines R₁) (hR : R.Refines O)
    (T₀ : ControlledPacketTests F b O κ) {u : ℕ} (Z : Fin u → FrameAtom C) (Y : FrameAtom C)
    (E' : ∀ i, PacketEvaluation Y.core ((mjFam T₀ hR).test i))
    (Bev : ∀ (x : Fin u) (i : κ), PacketEvaluation (Z x).core ((mjFam T₀ hR₁).test i)) :
    ∀ (w : Fin (u + 1)) (i : κ),
      PacketEvaluation ((Fin.cons Y Z : Fin (u + 1) → FrameAtom C) w).core ((mjFam T₀ hR).test i) :=
  fun w => Fin.cases
    (motive := fun w => ∀ i : κ,
      PacketEvaluation ((Fin.cons Y Z : Fin (u + 1) → FrameAtom C) w).core ((mjFam T₀ hR).test i))
    (fun i => E' i)
    (fun x i => (Bev x i).weaken (PacketRequest.frameOverlay_mono_left O hSR)) w

/-- The restriction of the bounds of an old member to the target family. -/
def mjRB {C : PacketCore Tag F n b} {κ : Type} {O R R₁ : PacketRequest m n k b}
    (hR₁ : R₁.Refines O) (hSR : R.Refines R₁) (hR : R.Refines O)
    (T₀ : ControlledPacketTests F b O κ) {u : ℕ} {Z : Fin u → FrameAtom C}
    {seed : ∀ (x : Fin u) (i : κ), PacketEvaluation (Z x).core ((mjFam T₀ hR₁).test i)}
    (B : FrameEstimates (mjFam T₀ hR₁) u Z seed (fun _ _ _ _ => True)) (x : Fin u) :
    DifferentiatedPacketBounds (mjFam T₀ hR)
      (fun i => (B.evaluation x i).weaken (PacketRequest.frameOverlay_mono_left O hSR)) :=
  restrictBounds T₀ (PacketRequest.frameOverlay_refines_right hR)
    (PacketRequest.frameOverlay_mono_left O hSR) rfl rfl rfl rfl (B.bounds x)

/-- The cross clause of an old member at an old source: the restricted clause of the base. -/
theorem mjCross_oldOld {C : PacketCore Tag F n b} {κ : Type} {O R R₁ : PacketRequest m n k b}
    (hR₁ : R₁.Refines O) (hSR : R.Refines R₁) (hR : R.Refines O)
    (T₀ : ControlledPacketTests F b O κ) {u : ℕ} {Z : Fin u → FrameAtom C}
    {seed : ∀ (x : Fin u) (i : κ), PacketEvaluation (Z x).core ((mjFam T₀ hR₁).test i)}
    (B : FrameEstimates (mjFam T₀ hR₁) u Z seed (fun _ _ _ _ => True)) (x x' : Fin u):
    FixedCrossLossEvent (mjRB hR₁ hSR hR T₀ B x).toUniformPacketBounds
      (mjRB hR₁ hSR hR T₀ B x).fixedSourceLossData
      (mjRB hR₁ hSR hR T₀ B x').toUniformPacketBounds (B.crossJoinWeight x x') :=
  crossLossEvent_refines T₀ (PacketRequest.frameOverlay_refines_right hR)
    (PacketRequest.frameOverlay_mono_left O hSR) rfl rfl rfl rfl
    (B.bounds x) (B.bounds x') (B.crossJoinWeight x x') (B.cross_loss x x')

/-- The cross clause of the new member at an old source, through the factor transport of the
base member's bounds to the new member's bounds. -/
theorem mjCross_newOld {C : PacketCore Tag F n b} {κ : Type} {O R R₁ : PacketRequest m n k b}
    (hR₁ : R₁.Refines O) (hSR : R.Refines R₁) (hR : R.Refines O)
    (T₀ : ControlledPacketTests F b O κ) {u : ℕ} {Z : Fin u → FrameAtom C}
    {seed : ∀ (x : Fin u) (i : κ), PacketEvaluation (Z x).core ((mjFam T₀ hR₁).test i)}
    (B : FrameEstimates (mjFam T₀ hR₁) u Z seed (fun _ _ _ _ => True)) (c₀ x : Fin u)
    {Y : FrameAtom C} (E' : ∀ i, PacketEvaluation Y.core ((mjFam T₀ hR).test i))
    (Bn : DifferentiatedPacketBounds (mjFam T₀ hR) E')
    (hc : CrossFactorTransport (B.bounds c₀) Bn):
    FixedCrossLossEvent Bn.toUniformPacketBounds Bn.fixedSourceLossData
      (mjRB hR₁ hSR hR T₀ B x).toUniformPacketBounds (B.crossJoinWeight c₀ x) :=
  numericalCrossLossEvent_transport
    (B.bounds c₀).toUniformPacketBounds (B.bounds c₀).fixedSourceLossData
    (B.bounds x).toUniformPacketBounds (B.bounds x).fixedSourceLossData
    Bn.toUniformPacketBounds Bn.fixedSourceLossData
    (mjRB hR₁ hSR hR T₀ B x).toUniformPacketBounds (B.crossJoinWeight c₀ x)
    (fun _ => rfl) (fun e he => ⟨e, he, rfl⟩)
    (fun src hs => ⟨restrictIndex T₀ (PacketRequest.frameOverlay_refines_right hR)
        (PacketRequest.frameOverlay_mono_left O hSR) rfl rfl rfl rfl (B.bounds x) src, hs, rfl, rfl, rfl,
        restrictIndex_active T₀ (PacketRequest.frameOverlay_refines_right hR)
          (PacketRequest.frameOverlay_mono_left O hSR) rfl rfl rfl rfl (B.bounds x) src, fun _ _ => rfl⟩)
    (fun src j hj => ⟨restrictIndex T₀ (PacketRequest.frameOverlay_refines_right hR)
        (PacketRequest.frameOverlay_mono_left O hSR) rfl rfl rfl rfl (B.bounds x) src, hj, rfl, rfl, rfl,
        restrictIndex_active T₀ (PacketRequest.frameOverlay_refines_right hR)
          (PacketRequest.frameOverlay_mono_left O hSR) rfl rfl rfl rfl (B.bounds x) src⟩)
    hc (B.bounds x).sourceLossEvent (B.cross_loss c₀ x)

/-- The cross clause of the old member at a source of the new member: the factors of the base
member at the containing base source, transported to the new member's bounds. -/
theorem mjCross_oldNew {C : PacketCore Tag F n b} {κ : Type} {O R R₁ : PacketRequest m n k b}
    (hR₁ : R₁.Refines O) (hSR : R.Refines R₁) (hR : R.Refines O)
    (T₀ : ControlledPacketTests F b O κ) {u : ℕ} {Z : Fin u → FrameAtom C}
    {seed : ∀ (x : Fin u) (i : κ), PacketEvaluation (Z x).core ((mjFam T₀ hR₁).test i)}
    (B : FrameEstimates (mjFam T₀ hR₁) u Z seed (fun _ _ _ _ => True)) (c₀ x : Fin u)
    {Y : FrameAtom C} (E' : ∀ i, PacketEvaluation Y.core ((mjFam T₀ hR).test i))
    (Bn : DifferentiatedPacketBounds (mjFam T₀ hR) E')
    (hout : PreparedBoundsOutput (B.bounds c₀) Bn):
    FixedCrossLossEvent (mjRB hR₁ hSR hR T₀ B x).toUniformPacketBounds
      (mjRB hR₁ hSR hR T₀ B x).fixedSourceLossData Bn.toUniformPacketBounds
      (B.crossJoinWeight x c₀) :=
  numericalCrossLossEvent_transport
    (B.bounds x).toUniformPacketBounds (B.bounds x).fixedSourceLossData
    (B.bounds c₀).toUniformPacketBounds (B.bounds c₀).fixedSourceLossData
    (mjRB hR₁ hSR hR T₀ B x).toUniformPacketBounds (mjRB hR₁ hSR hR T₀ B x).fixedSourceLossData
    Bn.toUniformPacketBounds (B.crossJoinWeight x c₀)
    (fun _ => rfl) (fun e he => ⟨e, he, rfl⟩)
    hout.sources
    (fun src j hj => by
      obtain ⟨src0, hs, hm, hsign, hband, hactive, _⟩ := hout.joins src j hj
      exact ⟨src0, hs, hm, hsign, hband, hactive⟩)
    (restrictBounds_crossFactor T₀ (PacketRequest.frameOverlay_refines_right hR)
      (PacketRequest.frameOverlay_mono_left O hSR) rfl rfl rfl rfl (B.bounds x))
    (B.bounds c₀).sourceLossEvent (B.cross_loss x c₀)

/-- The cross clause of the new member at its own sources, through the factor transport of the
base member's bounds. -/
theorem mjCross_newNew {C : PacketCore Tag F n b} {κ : Type} {O R R₁ : PacketRequest m n k b}
    (hR₁ : R₁.Refines O) (hSR : R.Refines R₁) (hR : R.Refines O)
    (T₀ : ControlledPacketTests F b O κ) {u : ℕ} {Z : Fin u → FrameAtom C}
    {seed : ∀ (x : Fin u) (i : κ), PacketEvaluation (Z x).core ((mjFam T₀ hR₁).test i)}
    (B : FrameEstimates (mjFam T₀ hR₁) u Z seed (fun _ _ _ _ => True)) (c₀ : Fin u)
    {Y : FrameAtom C} (E' : ∀ i, PacketEvaluation Y.core ((mjFam T₀ hR).test i))
    (Bn : DifferentiatedPacketBounds (mjFam T₀ hR) E')
    (hout : PreparedBoundsOutput (B.bounds c₀) Bn)
    (hc : CrossFactorTransport (B.bounds c₀) Bn):
    FixedCrossLossEvent Bn.toUniformPacketBounds Bn.fixedSourceLossData Bn.toUniformPacketBounds
      (B.crossJoinWeight c₀ c₀) :=
  numericalCrossLossEvent_transport
    (B.bounds c₀).toUniformPacketBounds (B.bounds c₀).fixedSourceLossData
    (B.bounds c₀).toUniformPacketBounds (B.bounds c₀).fixedSourceLossData
    Bn.toUniformPacketBounds Bn.fixedSourceLossData
    Bn.toUniformPacketBounds (B.crossJoinWeight c₀ c₀)
    (fun _ => rfl) (fun e he => ⟨e, he, rfl⟩)
    hout.sources
    (fun src j hj => by
      obtain ⟨src0, hs, hm, hsign, hband, hactive, _⟩ := hout.joins src j hj
      exact ⟨src0, hs, hm, hsign, hband, hactive⟩)
    hc (B.bounds c₀).sourceLossEvent (B.cross_loss c₀ c₀)

/-- Join room of an old source of an old member. -/
theorem mjJoinRoom_oldOld {C : PacketCore Tag F n b} {κ : Type} {O R R₁ : PacketRequest m n k b}
    (hR₁ : R₁.Refines O) (hSR : R.Refines R₁) (hR : R.Refines O)
    (T₀ : ControlledPacketTests F b O κ) {u : ℕ} {Z : Fin u → FrameAtom C}
    {seed : ∀ (x : Fin u) (i : κ), PacketEvaluation (Z x).core ((mjFam T₀ hR₁).test i)}
    (B : FrameEstimates (mjFam T₀ hR₁) u Z seed (fun _ _ _ _ => True)) (x x' : Fin u)
    (src : PacketSourceIndex (mjRB hR₁ hSR hR T₀ B x').toUniformPacketBounds) (j : Fin m)
    (hj : src.term.mechanism.joinIndex = some j) :
    B.crossJoinWeight x x' * ((mjFam T₀ hR).test src.member).geometry.constant *
        ((mjFam T₀ hR).test src.member).geometry.epsilon j ≤
      (mjRB hR₁ hSR hR T₀ B x').joinReserve * (src.term.precision * src.term.costLower) :=
  B.cross_join_room x x' (restrictIndex T₀ (PacketRequest.frameOverlay_refines_right hR)
    (PacketRequest.frameOverlay_mono_left O hSR) rfl rfl rfl rfl (B.bounds x') src) j hj

/-- Join room of an old source of the new member's bounds, read through the base member. -/
theorem mjJoinRoom_newOld {C : PacketCore Tag F n b} {κ : Type} {O R R₁ : PacketRequest m n k b}
    (hR₁ : R₁.Refines O) (hSR : R.Refines R₁) (hR : R.Refines O)
    (T₀ : ControlledPacketTests F b O κ) {u : ℕ} {Z : Fin u → FrameAtom C}
    {seed : ∀ (x : Fin u) (i : κ), PacketEvaluation (Z x).core ((mjFam T₀ hR₁).test i)}
    (B : FrameEstimates (mjFam T₀ hR₁) u Z seed (fun _ _ _ _ => True)) (c₀ x' : Fin u)
    (src : PacketSourceIndex (mjRB hR₁ hSR hR T₀ B x').toUniformPacketBounds) (j : Fin m)
    (hj : src.term.mechanism.joinIndex = some j) :
    B.crossJoinWeight c₀ x' * ((mjFam T₀ hR).test src.member).geometry.constant *
        ((mjFam T₀ hR).test src.member).geometry.epsilon j ≤
      (mjRB hR₁ hSR hR T₀ B x').joinReserve * (src.term.precision * src.term.costLower) :=
  B.cross_join_room c₀ x' (restrictIndex T₀ (PacketRequest.frameOverlay_refines_right hR)
    (PacketRequest.frameOverlay_mono_left O hSR) rfl rfl rfl rfl (B.bounds x') src) j hj

/-- Join room of the old member at a join source of the new member. -/
theorem mjJoinRoom_oldNew {C : PacketCore Tag F n b} {κ : Type} {O R R₁ : PacketRequest m n k b}
    (hR₁ : R₁.Refines O) (hSR : R.Refines R₁) (hR : R.Refines O)
    (T₀ : ControlledPacketTests F b O κ) {u : ℕ} {Z : Fin u → FrameAtom C}
    {seed : ∀ (x : Fin u) (i : κ), PacketEvaluation (Z x).core ((mjFam T₀ hR₁).test i)}
    (B : FrameEstimates (mjFam T₀ hR₁) u Z seed (fun _ _ _ _ => True)) (c₀ x : Fin u)
    {Y : FrameAtom C} (E' : ∀ i, PacketEvaluation Y.core ((mjFam T₀ hR).test i))
    (Bn : DifferentiatedPacketBounds (mjFam T₀ hR) E')
    (hout : PreparedBoundsOutput (B.bounds c₀) Bn)
    (src : PacketSourceIndex Bn.toUniformPacketBounds) (j : Fin m)
    (hj : src.term.mechanism.joinIndex = some j) :
    B.crossJoinWeight x c₀ * ((mjFam T₀ hR).test src.member).geometry.constant *
        ((mjFam T₀ hR).test src.member).geometry.epsilon j ≤
      Bn.joinReserve * (src.term.precision * src.term.costLower) := by
  obtain ⟨s, hsj, hm, -, -, -, hres⟩ := hout.joins src j hj
  have h1 := B.cross_join_room x c₀ s j hsj
  have e1 : ((mjFam T₀ hR₁).test s.member).geometry.constant =
      ((mjFam T₀ hR).test src.member).geometry.constant := by rw [hm]; rfl
  have e2 : ((mjFam T₀ hR₁).test s.member).geometry.epsilon j =
      ((mjFam T₀ hR).test src.member).geometry.epsilon j := by rw [hm]; rfl
  rw [e1, e2] at h1
  exact h1.trans hres

/-- Join room of the new member at its own join sources. -/
theorem mjJoinRoom_newNew {C : PacketCore Tag F n b} {κ : Type} {O R R₁ : PacketRequest m n k b}
    (hR₁ : R₁.Refines O) (hSR : R.Refines R₁) (hR : R.Refines O)
    (T₀ : ControlledPacketTests F b O κ) {u : ℕ} {Z : Fin u → FrameAtom C}
    {seed : ∀ (x : Fin u) (i : κ), PacketEvaluation (Z x).core ((mjFam T₀ hR₁).test i)}
    (B : FrameEstimates (mjFam T₀ hR₁) u Z seed (fun _ _ _ _ => True)) (c₀ : Fin u)
    {Y : FrameAtom C} (E' : ∀ i, PacketEvaluation Y.core ((mjFam T₀ hR).test i))
    (Bn : DifferentiatedPacketBounds (mjFam T₀ hR) E')
    (hout : PreparedBoundsOutput (B.bounds c₀) Bn)
    (src : PacketSourceIndex Bn.toUniformPacketBounds) (j : Fin m)
    (hj : src.term.mechanism.joinIndex = some j) :
    B.crossJoinWeight c₀ c₀ * ((mjFam T₀ hR).test src.member).geometry.constant *
        ((mjFam T₀ hR).test src.member).geometry.epsilon j ≤
      Bn.joinReserve * (src.term.precision * src.term.costLower) := by
  obtain ⟨s, hsj, hm, -, -, -, hres⟩ := hout.joins src j hj
  have h1 := B.cross_join_room c₀ c₀ s j hsj
  have e1 : ((mjFam T₀ hR₁).test s.member).geometry.constant =
      ((mjFam T₀ hR).test src.member).geometry.constant := by rw [hm]; rfl
  have e2 : ((mjFam T₀ hR₁).test s.member).geometry.epsilon j =
      ((mjFam T₀ hR).test src.member).geometry.epsilon j := by rw [hm]; rfl
  rw [e1, e2] at h1
  exact h1.trans hres

/-- The restricted and merged common data of the pool: the bounds of the new member, then those of
the old members. -/
def mjBnd {C : PacketCore Tag F n b} {κ : Type} {O R R₁ : PacketRequest m n k b}
    (hR₁ : R₁.Refines O) (hSR : R.Refines R₁) (hR : R.Refines O)
    (T₀ : ControlledPacketTests F b O κ) {u : ℕ} {Z : Fin u → FrameAtom C} (Y : FrameAtom C)
    (E' : ∀ i, PacketEvaluation Y.core ((mjFam T₀ hR).test i))
    {seed : ∀ (x : Fin u) (i : κ), PacketEvaluation (Z x).core ((mjFam T₀ hR₁).test i)}
    (B : FrameEstimates (mjFam T₀ hR₁) u Z seed (fun _ _ _ _ => True))
    (Bn : DifferentiatedPacketBounds (mjFam T₀ hR) E') :
    ∀ w : Fin (u + 1), DifferentiatedPacketBounds (mjFam T₀ hR)
      (fun i => mjLift hR₁ hSR hR T₀ Z Y E' (fun x i => B.evaluation x i) w i) :=
  fun w => Fin.cases
    (motive := fun w => DifferentiatedPacketBounds (mjFam T₀ hR)
      (fun i => mjLift hR₁ hSR hR T₀ Z Y E' (fun x i => B.evaluation x i) w i))
    Bn (fun x => mjRB hR₁ hSR hR T₀ B x) w

/-- The growth constants of the pool: the new member's, then the old members'. -/
def mjGrowth {C : PacketCore Tag F n b} {κ : Type} {O R₁ : PacketRequest m n k b}
    {hR₁ : R₁.Refines O} {T₀ : ControlledPacketTests F b O κ} {u : ℕ}
    {Z : Fin u → FrameAtom C}
    {seed : ∀ (x : Fin u) (i : κ), PacketEvaluation (Z x).core ((mjFam T₀ hR₁).test i)}
    (B : FrameEstimates (mjFam T₀ hR₁) u Z seed (fun _ _ _ _ => True))
    (gN : PacketRequest m n k b → ℝ) : Fin (u + 1) → PacketRequest m n k b → ℝ :=
  fun w => Fin.cases (motive := fun _ => PacketRequest m n k b → ℝ) gN
    (fun x => B.growthBound x) w

/-- The joint estimates of the pool: the new member first, then the restricted old members, on the
target family. -/
noncomputable def mjPool {C : PacketCore Tag F n b} {κ : Type} {O R R₁ : PacketRequest m n k b}
    (hR₁ : R₁.Refines O) (hSR : R.Refines R₁) (hR : R.Refines O)
    (T₀ : ControlledPacketTests F b O κ) {u : ℕ} {Z : Fin u → FrameAtom C}
    {seed : ∀ (x : Fin u) (i : κ), PacketEvaluation (Z x).core ((mjFam T₀ hR₁).test i)}
    (B : FrameEstimates (mjFam T₀ hR₁) u Z seed (fun _ _ _ _ => True)) (c₀ : Fin u)
    {Y : FrameAtom C} (E' : ∀ i, PacketEvaluation Y.core ((mjFam T₀ hR).test i))
    (gN : PacketRequest m n k b → ℝ)
    (Bn : DifferentiatedPacketBounds (mjFam T₀ hR) E')
    (hgN : ∀ L : PacketRequest m n k b, L.Refines (R.frameOverlay O) →
      PacketLabelGrowth (mjFam T₀ hR) E' L (gN L))
    (hout : PreparedBoundsOutput (B.bounds c₀) Bn)
    (hc : CrossFactorTransport (B.bounds c₀) Bn) :
    FrameEstimates (mjFam T₀ hR) (u + 1) (Fin.cons Y Z : Fin (u + 1) → FrameAtom C)
      (mjLift hR₁ hSR hR T₀ Z Y E' seed) (fun _ _ _ _ => True) where
  evaluation := mjLift hR₁ hSR hR T₀ Z Y E' (fun x i => B.evaluation x i)
  same_lifts := by
    intro w i sign j
    cases w using Fin.cases with
    | zero => rfl
    | succ x => exact B.same_lifts x i sign j
  good_evaluation := fun _ _ => trivial
  growthBound := mjGrowth B gN
  growth := by
    intro w L hL
    cases w using Fin.cases with
    | zero => exact hgN L hL
    | succ x =>
      exact packetLabelGrowth_refines T₀ (PacketRequest.frameOverlay_refines_right hR)
        (PacketRequest.frameOverlay_mono_left O hSR) rfl rfl
        (B.growth x L (hL.trans (PacketRequest.frameOverlay_mono_left O hSR)))
  bounds := mjBnd hR₁ hSR hR T₀ Y E' B Bn
  commonThreshold := mjThreshold B.commonThreshold Bn.threshold
  common_threshold_expressions := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact B.common_threshold_expressions e h
    · exact Bn.threshold_expressions e h
  common_comparisons_diverge := by
    intro i e he
    rcases List.mem_append.mp he with h | h
    · exact B.common_comparisons_diverge i e h
    · exact Bn.comparisons_diverge i e h
  bounds_ready := by
    intro w i v hv
    cases w using Fin.cases with
    | zero => exact mjThreshold_ready_right hv
    | succ x => exact B.bounds_ready x i v (mjThreshold_ready_left hv)
  crossJoinWeight := fun w w' => B.crossJoinWeight (mjOld c₀ w) (mjOld c₀ w')
  crossJoinWeight_nonnegative := fun w w' => B.crossJoinWeight_nonnegative _ _
  cross_loss := by
    intro w w'
    cases w' using Fin.cases with
    | zero =>
      cases w using Fin.cases with
      | zero =>
        exact mjCross_newNew hR₁ hSR hR T₀ B c₀ E' Bn hout hc
      | succ x =>
        exact mjCross_oldNew hR₁ hSR hR T₀ B c₀ x E' Bn hout
    | succ x' =>
      cases w using Fin.cases with
      | zero =>
        exact mjCross_newOld hR₁ hSR hR T₀ B c₀ x' E' Bn hc
      | succ x =>
        exact mjCross_oldOld hR₁ hSR hR T₀ B x x'
  cross_join_room := by
    intro w w' src j hj
    cases w' using Fin.cases with
    | zero =>
      cases w using Fin.cases with
      | zero => exact mjJoinRoom_newNew hR₁ hSR hR T₀ B c₀ E' Bn hout src j hj
      | succ x => exact mjJoinRoom_oldNew hR₁ hSR hR T₀ B c₀ x E' Bn hout src j hj
    | succ x' =>
      cases w using Fin.cases with
      | zero => exact mjJoinRoom_newOld hR₁ hSR hR T₀ B c₀ x' src j hj
      | succ x => exact mjJoinRoom_oldOld hR₁ hSR hR T₀ B x x' src j hj
  common_join_room := by
    obtain ⟨v, hv, hdom, hroom⟩ := B.common_join_room
    refine ⟨v, hv, fun w w' => hdom (mjOld c₀ w) (mjOld c₀ w'), ?_⟩
    intro w' src j hj
    cases w' using Fin.cases with
    | zero =>
      obtain ⟨s, hsj, hm, -, -, -, hres⟩ := hout.joins src j hj
      have h1 := hroom c₀ s j hsj
      have e1 : ((mjFam T₀ hR₁).test s.member).geometry.constant =
          ((mjFam T₀ hR).test src.member).geometry.constant := by rw [hm]; rfl
      have e2 : ((mjFam T₀ hR₁).test s.member).geometry.epsilon j =
          ((mjFam T₀ hR).test src.member).geometry.epsilon j := by rw [hm]; rfl
      rw [e1, e2] at h1
      exact h1.trans hres
    | succ x' =>
      exact hroom x' (restrictIndex T₀ (PacketRequest.frameOverlay_refines_right hR)
        (PacketRequest.frameOverlay_mono_left O hSR) rfl rfl rfl rfl (B.bounds x') src) j hj
  common_safe_columns := by
    intro i a hstart hready
    obtain ⟨v, hv, hsafe⟩ := B.common_safe_columns i a hstart
      (fun v hu => mjThreshold_ready_left (hready v hu))
    refine ⟨v, hv, fun w => ?_⟩
    cases w using Fin.cases with
    | zero => exact hout.safe_columns i v (hsafe c₀)
    | succ x => exact safeColumn_refines (PacketRequest.frameOverlay_mono_left O hSR) rfl rfl (hsafe x)

/-- The pick of the pool's members: the new member is the pool's first, the picked member `x` the
pool's `Fin.succ x`. -/
def mjPick {u t : ℕ} (pick : Fin t → Option (Fin u)) : Fin t → Fin (u + 1) :=
  fun e => Option.elim (pick e) 0 Fin.succ

/- The map output is chosen once by mapOverlayMember_exists. Keep that output and
its fixed source maps and numerical factor transport. The four ordered cross pairs
are the events assembled in mjPool; the same current join weights and common join
room are retained. FrameEstimates.transport then selects the requested members,
preserving their growth and cutoff branches.
Source: 03-separation.tex:93–103,174–204; 04-calculus.tex:245–313,407–429. -/
/-- **The map rule for joint frame estimates.** Let `M` be a full map with the factor-transport sidecar from the core
of one member `c₀` of a jointly estimated tuple to a frame packet `Y`, with growth constant and preparation reading
only the shape of a request, and `G` the growth constant of `c₀`, of the same kind. Joint frame estimates of the tuple
on a family weakened to the overlay of the map's preparation of the raised request `M.raised G R` give joint frame
estimates on the family weakened to `R.frameOverlay O` of every tuple whose members are members of the old tuple or `Y`,
from seeds with the corresponding lifts, with the old growth constants and `M.growthTransport L (G (M.prepare L))`
for `Y`, the picked members keeping their re-evaluations' cutoff branches. Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:95–127,245–313,407–429. -/
theorem frameMapJoint_exists {C P : PacketCore Tag F n b} (Y : FrameAtom C)
    (M : PreparedPacketEvaluationMap P Y.core) (hM : PreparedScaleLossTransport M)
    (hMinv : M.GrowthControlInvariant) (G : PacketRequest m n k b → ℝ)
    (hG : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' → G L = G L')
    (R O : PacketRequest m n k b) (hR₁ : (M.prepare (M.raised G R)).Refines O)
    (hR : R.Refines O) {κ : Type} (T₀ : ControlledPacketTests F b O κ) {u : ℕ}
    (Z : Fin u → FrameAtom C)
    (seed : ∀ x i, PacketEvaluation (Z x).core
      ((T₀.weaken (PacketRequest.frameOverlay_refines_right hR₁) rfl).test i))
    (B : FrameEstimates (T₀.weaken (PacketRequest.frameOverlay_refines_right hR₁) rfl) u Z seed
      (fun _ _ _ _ => True))
    (c₀ : Fin u) (hc₀ : (Z c₀).core = P) (hGc : B.growthBound c₀ = G)
    {t : ℕ} (Yt : Fin t → FrameAtom C) (pick : Fin t → Option (Fin u))
    (seed' : ∀ e i, PacketEvaluation (Yt e).core
      ((T₀.weaken (PacketRequest.frameOverlay_refines_right hR) rfl).test i))
    (hpick : ∀ e x, pick e = some x → Yt e = Z x) (hnew : ∀ e, pick e = none → Yt e = Y)
    (hlift : ∀ e i sign j, (seed' e i).lift sign j =
      (seed (Option.elim (pick e) c₀ id) i).lift sign j) :
    ∃ B' : FrameEstimates (T₀.weaken (PacketRequest.frameOverlay_refines_right hR) rfl) t Yt seed'
        (fun _ _ _ _ => True),
      (∀ e x, pick e = some x → B'.growthBound e = B.growthBound x) ∧
        (∀ e, pick e = none → B'.growthBound e = fun L => M.growthTransport L (G (M.prepare L))) ∧
        ∀ e x, pick e = some x → ∀ i, HEq (fun c => ((B'.evaluation e i).cutoff c).lift)
          (fun c => ((B.evaluation x i).cutoff c).lift) := by
  subst hc₀
  have hRR : R.Refines (M.prepare (M.raised G R)) :=
    (mjRefines_raise R _).trans (M.refines _)
  obtain ⟨E', Bn, hlifts, hgN, hout, hc⟩ := mapOverlayMember_exists M hM hMinv G hG R O hR₁ hR T₀
    (fun i => B.evaluation c₀ i) (B.bounds c₀)
    (fun L hL => by
      have h := B.growth c₀ L hL
      rw [congrFun hGc L] at h
      exact h)
  have hY : ∀ e, Yt e = (Fin.cons Y Z : Fin (u + 1) → FrameAtom C) (mjPick pick e) := by
    intro e
    unfold mjPick
    cases h : pick e with
    | none => exact hnew e h
    | some x => exact hpick e x h
  have hlift' : ∀ e i sign j, (seed' e i).lift sign j =
      (mjLift hR₁ hRR hR T₀ Z Y E' seed (mjPick pick e) i).lift sign j := by
    intro e i sign j
    have e1 := hlift e i sign j
    unfold mjPick
    cases h : pick e with
    | none =>
      rw [h] at e1
      show (seed' e i).lift sign j = (E' i).lift sign j
      rw [hlifts i sign j, B.same_lifts c₀ i sign j]
      exact e1
    | some x =>
      rw [h] at e1
      exact e1
  obtain ⟨B', hB'⟩ := FrameEstimates.transport
    (mjPool hR₁ hRR hR T₀ B c₀ E' (fun L => M.growthTransport L (G (M.prepare L))) Bn hgN hout hc)
    Yt (mjPick pick) hY seed' hlift'
  refine ⟨B', ?_, ?_, ?_⟩
  · intro e x hx
    rw [hB'.1 e]
    unfold mjPick
    rw [hx]
    rfl
  · intro e hx
    rw [hB'.1 e]
    unfold mjPick
    rw [hx]
    rfl
  · -- the picked members keep their cutoff branches
    intro e x hx i
    have hmap : mjPick pick e = Fin.succ x := by
      unfold mjPick
      rw [hx]
      rfl
    have h := hB'.2 e i
    rw [hmap] at h
    exact h

end Hilbert16.FrameMaps
