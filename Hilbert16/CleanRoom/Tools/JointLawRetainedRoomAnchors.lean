import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawRetainedRoomEvaluation
/-! # Selected anchors on smaller rooms at the same working cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Set
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTargets C R} {names : List (RateExpression m)}

/-- A subroom test keeps the same free path, ordinary profile, anchor,
and determination functions, along with every owner's region inclusion.
Source: 03-separation.tex:91–112,142–147,1335–1392. -/
structure AnchorSubroomReadback (A B : PacketTest F n b R) : Prop where
  path : B.path = A.path
  ordinary : B.ordinary = A.ordinary
  anchor : B.workingAnchor = A.workingAnchor
  domains : ∀ sign j, (B.geometry.room sign j).domain ⊆ (A.geometry.room sign j).domain
  owner : ∀ sign j r, B.ownerRegion sign j r ⊆ A.ownerRegion sign j r
  background : ∀ sign j l z,
    (A.geometry.determination sign j).background z l = (B.geometry.determination sign j).background z l
  logarithm : ∀ sign j l z,
    (A.geometry.determination sign j).logarithm l z = (B.geometry.determination sign j).logarithm l z

theorem AnchorSubroomReadback.input {A B : PacketTest F n b R} (h : AnchorSubroomReadback A B) :
    A.input = B.input := by
  apply funext
  intro z
  apply PacketTest.SameInputs.input_eq
  unfold PacketTest.SameInputs
  rw [h.path, h.ordinary]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The selected tail of independent anchors retains its actual
evaluations and coverage after restricting its rooms at the same cut.
Source: 03-separation.tex:91–112,132–147,1335–1392;
04-calculus.tex:46–77,95–109. -/
def IndependentAnchorTests.onSameCutSubrooms (I : IndependentAnchorTests T names) (N : ℕ)
    (B : ControlledPacketTests F b R ℕ)
    (read : ∀ q, AnchorSubroomReadback (I.family.test (q + N)) (B.test q))
    (threshold : B.threshold = I.family.threshold) :
    IndependentAnchorTests T names := by
  let eval (q : ℕ) := Hilbert16.CleanRoom.PacketEvaluation.onRetainedSubrooms (I.evaluation (q + N))
    (read q).input (read q).path.symm (read q).anchor.ge (read q).domains (read q).owner
    (read q).background (read q).logarithm
  have far : Tendsto (fun q : ℕ => q + N) atTop atTop :=
    tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b, fun q h => h.trans (Nat.le_add_right q N)⟩
  refine {
    subsequence := fun q => I.subsequence (q + N)
    strictMono := fun _ _ h => I.strictMono (Nat.add_lt_add_right h N)
    family := B
    evaluation := eval
    comparisons := ?_
    coverage := ?_
    anchor_input := fun q => by rw [← (read q).input, (read q).anchor]; exact I.anchor_input (q + N)
    anchor_room := fun q sign => (B.test q).root_ray_of_cut_lt T.firstBand T.firstBand_zero sign
      (sub_lt_self _ R.backstep_positive)
    anchor_lift := fun q sign => I.anchor_lift (q + N) sign
    anchors_far := ?_
    threshold_clockFree := fun e he => I.threshold_clockFree e (threshold ▸ he) }
  · simpa only [ControlledPacketTests.Covers, threshold] using I.comparisons
  · obtain ⟨H, keys, covers⟩ := I.coverage
    refine ⟨H, fun e he => threshold.symm ▸ keys e he, fun q z hz => ?_⟩
    have window : (I.family.test (q + N)).InWindow H z.re := by
      simpa only [PacketTest.InWindow, (read q).path, (read q).anchor] using hz
    exact PacketTest.coverAt_mono (read q).owner (covers (q + N) z window)
  · intro e he
    have h := (I.anchors_far e (threshold ▸ he)).comp far
    simpa only [Function.comp_def, (read _).path, (read _).anchor] using h

/-- The scalar profiles and their Taylor controls restrict along the
same tail and subrooms, with exactly the original working anchors.
Source: 03-separation.tex:91–112,1335–1392; 04-calculus.tex:717–785. -/
def OrdinaryAnchorProfileData.onSameCutSubrooms (I : IndependentAnchorTests T names)
    (N : ℕ) (B : ControlledPacketTests F b R ℕ)
    (read : ∀ q, AnchorSubroomReadback (I.family.test (q + N)) (B.test q))
    (threshold : B.threshold = I.family.threshold)
    (profile : OrdinaryAnchorProfileData I) :
    OrdinaryAnchorProfileData (IndependentAnchorTests.onSameCutSubrooms I N B read threshold) := by
  let J := IndependentAnchorTests.onSameCutSubrooms I N B read threshold
  have cut q : (J.family.test q).workingAnchor - R.backstep = (I.family.test (q + N)).workingAnchor - R.backstep :=
    congrArg (· - R.backstep) (read q).anchor
  refine {
    scalar := fun q => profile.scalar (q + N)
    domain := fun q sign j => ((read q).domains sign j).trans (profile.domain (q + N) sign j)
    start := fun q => (profile.start (q + N)).trans_eq (cut q).symm
    anchor := fun q => by rw [show (J.family.test q).workingAnchor = _ from (read q).anchor]; exact profile.anchor (q + N)
    range := fun q sign j z hz => profile.range (q + N) sign j z ((read q).domains sign j hz)
    values := fun q z i => by
      change (B.test q).ordinary.value z i = _
      rw [(read q).ordinary]
      exact profile.values (q + N) z i
    control := {
      constant := profile.control.constant
      constant_positive := profile.control.constant_positive
      smallJets := profile.control.smallJets
      real_jet_bound := fun q j a ha u hu hf => profile.control.real_jet_bound (q + N) j a ha u hu (cut q ▸ hf)
      positive_jet_small := fun L q j a pos ha u hu hf close => profile.control.positive_jet_small L (q + N) j a pos ha
        u hu (cut q ▸ hf) ((read q).anchor ▸ close)
      comparison := fun q sign j l u v hu hf => profile.control.comparison (q + N) sign j l u v
        ((read q).domains sign j hu) (cut q ▸ hf) }
    scalar_taylor := fun M => (profile.scalar_taylor M).restrict (fun q => q + N) (fun _ => rfl) (fun _ => rfl)
      (fun q => (read q).domains) le_rfl
    scalar_deriv := ?_
    scalar_complex_jets := ?_ }
  · obtain ⟨D, bound⟩ := profile.scalar_deriv
    exact ⟨D, fun q sign j z hz hf => bound (q + N) sign j z ((read q).domains sign j hz) (cut q ▸ hf)⟩
  · obtain ⟨D, positive, bound⟩ := profile.scalar_complex_jets
    exact ⟨D, positive, fun a ha q sign j z hz hf =>
      bound a ha (q + N) sign j z ((read q).domains sign j hz) (cut q ▸ hf)⟩

theorem IndependentAnchorTests.onSameCutSubrooms_forward (I : IndependentAnchorTests T names) (N : ℕ)
    (B : ControlledPacketTests F b R ℕ)
    (read : ∀ q, AnchorSubroomReadback (I.family.test (q + N)) (B.test q))
    (threshold : B.threshold = I.family.threshold)
    (forward : I.family.UniformForwardThresholds) :
    B.UniformForwardThresholds := by
  intro H names step bound
  obtain ⟨K, h⟩ := forward H (fun e he => threshold ▸ names e he) step bound
  refine ⟨K, fun q late u after => ?_⟩
  rw [(read q).path]
  apply h (q + N) (late.trans (Nat.le_add_right q N)) u
  simpa only [(read q).anchor] using after

#print axioms IndependentAnchorTests.onSameCutSubrooms
#print axioms OrdinaryAnchorProfileData.onSameCutSubrooms
#print axioms IndependentAnchorTests.onSameCutSubrooms_forward

end Hilbert16.CleanRoom.JointGrowth
