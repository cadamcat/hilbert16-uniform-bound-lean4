import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawAppendRecut
import Hilbert16.CleanRoom.Tools.JointLawGrowth
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.OrdinaryPacketPackages.Restriction.UniformBounds
/-! # Joint frame estimates on a smaller product room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {ι : Type} {T : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (T.test i)} {E' : ∀ i, PacketEvaluation K (T.test i)}

/-- Restricting either core leaves the fixed factors and the active source
of the ordered pair on the same complex tests. -/
private theorem recut_cross_at (D : ProductRoom C) (D' : ProductRoom K)
    (B : DifferentiatedPacketBounds T E) (B' : DifferentiatedPacketBounds T E')
    (src : PacketSourceIndex (D'.toDifferentiatedBounds B').toUniformPacketBounds)
    {H : RateThreshold m} {η c w : ℝ}
    (loss : NumericalCrossLossAt B.toUniformPacketBounds B.fixedSourceLossData (D'.ofIndex src) H η c w) :
    NumericalCrossLossAt (D.toDifferentiatedBounds B).toUniformPacketBounds
      (D.toDifferentiatedBounds B).fixedSourceLossData src H η c w := by
  have act (z : ℂ) (hz : z ∈ src.active) : z ∈ (D'.ofIndex src).active := by
    rwa [← D'.ofIndex_active src]
  have join := (D'.ofIndex_joinIndex src).symm
  have normJet (r : NormalizationRequest m) (hr : r ∈ R.normalizations) :
      ((D.toDifferentiatedBounds B).normalization src.member src.sign r hr).jet =
        (B.normalization src.member src.sign r hr).jet := ProductRoom.castFormulaEvaluation_jet _ _
  refine ⟨?_, ?_⟩
  · intro hn z hz ready
    obtain ⟨raw, backgroundRaw, background, normal⟩ := loss.1 (join.trans hn) z (act z hz) ready
    refine ⟨raw, backgroundRaw, background, ?_⟩
    intro r hr band word hw
    rw [normJet]
    exact normal r hr band word hw
  · intro j hj z hz ready
    obtain ⟨normal, later, factors⟩ := loss.2 j (join.trans hj) z (act z hz) ready
    refine ⟨?_, ?_, factors⟩
    · intro r hr band word hw collar
      rw [normJet]
      exact normal r hr band word hw collar
    · intro r hr band word hw dom
      rw [normJet]
      exact later r hr band word hw dom

private theorem recut_cross_event (D : ProductRoom C) (D' : ProductRoom K)
    (B : DifferentiatedPacketBounds T E) (B' : DifferentiatedPacketBounds T E') {w : ℝ}
    (loss : FixedCrossLossEvent B.toUniformPacketBounds B.fixedSourceLossData B'.toUniformPacketBounds w) :
    FixedCrossLossEvent (D.toDifferentiatedBounds B).toUniformPacketBounds
      (D.toDifferentiatedBounds B).fixedSourceLossData (D'.toDifferentiatedBounds B').toUniformPacketBounds w := by
  intro η positive
  obtain ⟨c, H, exists_cmp, event⟩ := loss η positive
  refine ⟨c, H, exists_cmp, ?_⟩
  intro c' H' hc hH
  obtain ⟨nonnegative, cross⟩ := event c' H' hc hH
  exact ⟨nonnegative, fun h₁ h₂ src =>
    recut_cross_at D D' B B' src (cross h₁ h₂ (D'.ofIndex src))⟩

/-- All members restricted to the same free room are on the restricted context's frame. -/
def productAtom (X : FrameAtom C) (D : ProductRoom C) (D' : ProductRoom X.core)
    (free : D'.free = D.free) : FrameAtom D.core where
  core := D'.core
  backgroundAtlas_frame := X.backgroundAtlas_frame
  background_frame := X.background_frame
  logarithm_frame := X.logarithm_frame
  realLift_frame := X.realLift_frame
  freeDomain_frame := free

/-- Cutting the real product rooms preserves the joint frame, including every
ordered pair's weight and the already paid common join reserve. -/
def product_frame {Y : Fin s → FrameAtom C}
    {seed : ∀ e i, PacketEvaluation (Y e).core (T.test i)}
    (B : FrameEstimates T s Y seed (fun _ _ _ _ => True))
    (D : ProductRoom C) (room : ∀ e, ProductRoom (Y e).core)
    (free : ∀ e, (room e).free = D.free) :
    FrameEstimates T s (fun e => productAtom (Y e) D (room e) (free e))
      (fun e i => (room e).toEval (seed e i)) (fun _ _ _ _ => True) where
  evaluation := fun e i => (room e).toEval (B.evaluation e i)
  same_lifts := B.same_lifts
  good_evaluation := fun _ _ => trivial
  growthBound := B.growthBound
  growth := fun e L le => (room e).toLabelGrowth (B.growth e L le)
  bounds := fun e => (room e).toDifferentiatedBounds (B.bounds e)
  commonThreshold := B.commonThreshold
  common_threshold_expressions := B.common_threshold_expressions
  common_comparisons_diverge := B.common_comparisons_diverge
  bounds_ready := B.bounds_ready
  crossJoinWeight := B.crossJoinWeight
  crossJoinWeight_nonnegative := B.crossJoinWeight_nonnegative
  cross_loss := fun e e' =>
    recut_cross_event (room e) (room e') (B.bounds e) (B.bounds e') (B.cross_loss e e')
  cross_join_room := fun e e' src j hj =>
    B.cross_join_room e e' ((room e').ofIndex src) j (((room e').ofIndex_joinIndex src).symm.trans hj)
  common_join_room := by
    obtain ⟨w, hw, dominates, paid⟩ := B.common_join_room
    exact ⟨w, hw, dominates, fun e src j hj =>
      paid e ((room e).ofIndex src) j (((room e).ofIndex_joinIndex src).symm.trans hj)⟩
  common_safe_columns := by
    intro i a start ready
    obtain ⟨u, hu, safe⟩ := B.common_safe_columns i a start ready
    exact ⟨u, hu, fun e => ⟨(safe e).growth, (safe e).entering,
      (safe e).background_growth, (safe e).background_entering⟩⟩

private def productOfInside {U : Set (Space n)} {V : Set (Space k)} (inside : Inside C U V)
    (nonempty : V.Nonempty) : ProductRoom C := by
  classical
  have covers (y : Space n) (v : Space k) (hy : y ∈ U) (hv : v ∈ V) :
      y ∈ C.ordinaryDomain ∧ v ∈ C.freeDomain := by
    have mem : Fin.append y v ∈ productSet U V := by simp [productSet, hy, hv]
    simpa only [Fin.append_left, Fin.append_right] using
      (C.real_domain_product _).mp (inside.2.2.2 mem)
  exact ⟨U, inside.1, inside.2.1, fun y hy => (covers y _ hy nonempty.choose_spec).1,
    V, inside.2.2.1, fun v hv => (covers b v inside.2.1 hv).2⟩

/-- The frame atom of the actual recut core inherits the restricted context's frame. -/
def recutAtom (X : FrameAtom C) {U : Set (Space n)} {V : Set (Space k)}
    (context : Inside C U V) (inside : Inside X.core U V) : FrameAtom (recut C U V context) where
  core := recut X.core U V inside
  backgroundAtlas_frame := X.backgroundAtlas_frame
  background_frame := X.background_frame
  logarithm_frame := X.logarithm_frame
  realLift_frame := X.realLift_frame
  freeDomain_frame := rfl

/-- Recut the entire list on the same tests and keep its growth constants and pair weights. -/
theorem recut_frame {Y : Fin s → FrameAtom C}
    {seed : ∀ e i, PacketEvaluation (Y e).core (T.test i)}
    (B : FrameEstimates T s Y seed (fun _ _ _ _ => True))
    {U : Set (Space n)} {V : Set (Space k)}
    (context : Inside C U V) (inside : ∀ e, Inside (Y e).core U V) (nonempty : V.Nonempty) :
    let Z := fun e => recutAtom (Y e) context (inside e)
    ∃ (seed' : ∀ e i, PacketEvaluation (Z e).core (T.test i))
      (B' : FrameEstimates T s Z seed' (fun _ _ _ _ => True)),
      B'.growthBound = B.growthBound ∧ B'.crossJoinWeight = B.crossJoinWeight := by
  intro Z
  let room := fun e => productOfInside (inside e) nonempty
  let D := productOfInside context nonempty
  exact ⟨_, product_frame B D room (fun _ => rfl), rfl, rfl⟩

#print axioms recut_frame

end Hilbert16.CleanRoom.JointGrowth
