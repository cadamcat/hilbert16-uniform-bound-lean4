import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.ScheduledFreeCeilings
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessSelection
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledNativeRegistration
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourceExtension
import Hilbert16.CleanRoom.Calculus.ScheduledSourceLayer
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
/-! # Registration of joinless strips below the working ceilings

A bound on the two orders leaves only finitely many possible
working orders. Intersect their ordinary neighborhoods. At the
actual order the old answer already has sufficiently small free
angles, even if the new operation lowers them further.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,223–241,494–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} (S : PreparedListAnswerData V L G)
  (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
  (inside : ∀ e, (L e).core.realDomain ⊆ C.realDomain)

/-- A joinless strip at the selected answer has a source without
an additional ceiling test on that answer. -/
def FreeSources (ctx : PacketData C) : Prop :=
  ∀ i bound, ∃ U : Set (ComplexSpace n), IsOpen U ∧ Blueprint.complexify b ∈ U ∧
    ∀ area ⊆ U, let P := S.memberScalar shape inside i
      ∀ a : P.Answer, (P.working a).retainedJoins = ∅ →
        (P.working a).ordinary.larger ⊆ area →
        (P.working a).jetOrder ≤ bound → (P.working a).taylorOrder ≤ bound →
        ∀ Q : ScheduledWindowCohort P area a ctx.uniform_forward_anchors.rateConstant, Q.HasSource ctx

theorem freeSources_of_joinless {ctx : PacketData C}
    (sources : ∀ i, (S.memberScalar shape inside i).JoinlessSources ctx) :
    ∃ ceiling : Fin v → ℕ → Fin m → ℝ, (∀ i t j, 0 < ceiling i t j) ∧
      (S.belowFree ceiling).FreeSources shape inside ctx := by
  choose bounds register using fun i t => sources i t
  let ceiling := fun i t => (bounds i t).ceiling
  refine ⟨ceiling, fun i t => (bounds i t).positive, ?_⟩
  intro i bound
  let U := fun t : Fin (bound + 1) => (bounds i t.val).area
  refine ⟨⋂ t, U t, isOpen_iInter_of_finite (fun t => (bounds i t.val).opened),
    mem_iInter.mpr (fun t => (bounds i t.val).contains), ?_⟩
  intro area sub P a joins within jet taylor Q
  let B := S.memberScalar shape inside i
  let x : B.Answer := (⟨a.1.val, a.1.property.1.1, a.1.property.2⟩, a.2)
  let t := max (P.working a).jetOrder (P.working a).taylorOrder
  have room : area ⊆ (bounds i t).area :=
    sub.trans (iInter_subset U ⟨t, Nat.lt_succ_of_le (max_le jet taylor)⟩)
  have low (j) : (B.working x).maximumJoinEpsilon j ≤ (bounds i t).ceiling j :=
    a.1.property.1.2 i rfl j (show j ∉ (P.working a).retainedJoins by rw [joins]; simp)
  have frame : SameFrame (L i).core (L i).core := ⟨rfl, rfl, rfl, rfl⟩
  have paid : ScheduledWindowCohort.FitsSource P a B x :=
    ⟨⟨le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl⟩, subset_rfl, le_rfl, fun _ _ => le_rfl, rfl⟩
  exact Q.hasSource_of_earlier frame rfl rfl le_rfl subset_rfl paid
    (register i t area room x joins within (le_max_left _ _) (le_max_right _ _) low)

theorem localSources_belowFree (ceiling : Fin v → ℕ → Fin m → ℝ) (i : Fin v)
    (sources : S.LocalSources shape i (inside i)) :
    (S.belowFree ceiling).LocalSources shape i (inside i) := by
  obtain ⟨bounds, make⟩ := sources
  refine ⟨bounds, fun cap pos low => ?_⟩
  obtain ⟨ctx, frame, rate, carried, domains, register⟩ := make cap pos low
  refine ⟨ctx, frame, rate, carried, domains, fun area sub => ?_⟩
  let P := (S.belowFree ceiling).cappedMember shape i (inside i) cap pos
  let B := S.cappedMember shape i (inside i) cap pos
  intro a within Q
  let x : B.Answer := ⟨a.val, a.property.1.1, a.property.2⟩
  have same : SameFrame (L i).core (L i).core := ⟨rfl, rfl, rfl, rfl⟩
  have paid : ScheduledWindowCohort.FitsSource P a B x :=
    ⟨⟨le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl⟩, subset_rfl, le_rfl, fun _ _ => le_rfl, rfl⟩
  exact Q.hasSource_of_earlier same rfl rfl le_rfl subset_rfl paid (register area sub x within)

#print axioms freeSources_of_joinless
#print axioms localSources_belowFree

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
