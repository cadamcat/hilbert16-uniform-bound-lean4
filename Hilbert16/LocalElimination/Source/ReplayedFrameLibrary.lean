import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FramePackage.BaseFrameLibrary
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.NumericalColumn.ChartFrameLibraryJoinLiteral
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.LocalElimination.Source.PassiveFixedCohort
import Hilbert16.RawPackets.JointCohortFramePacket
import Hilbert16.Blueprint.Pending.ChartFrameLibrarySeeds
/-! # The joint frame library of the selected primitive replay

One joint context supplies the histories and estimates of the selected
primitive packets. The joined preparation uses their actual member
data and preserves the original ordinary and free chart coordinates.
Source: `03-separation.tex:91–112,149–204`, `04-calculus.tex:90–158,1107–1136`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.OneRateLayers Hilbert16.RawPackets Hilbert16.LocalElimination
open Refinement

/-- Put the exact primitive packets of a finite nonempty cohort on the
joint context of their retained dispersals.
Source: `04-calculus.tex:90–158,1107–1129`, `11-counting.tex:864–894`. -/
theorem exists_replayedCohortFrameLibrary
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {E : FlagChartExtension D} {V : Set (Space k)}
    {I : Type} [Finite I]
    {arity : I → ℕ} {kernel : ∀ i, ScalarKernel (arity i)}
    {model : ∀ i, PrimitiveCertificate (kernel i)}
    {input : ∀ i, PrimitiveFlagMap (model i) D} {word : ∀ i, List (Fin (arity i))}
    {array : I → PairedArray m n b} {original : I → FlagChartExtension D}
    {X : ∀ i, ChartDispersal (input i) (word i) (array i) (original i)}
    (Q : ∀ i, ChartFramePacket (input i) (word i) E V)
    (trace : ∀ i, ChartFrameCohortPlanTrace (X i) (Q i)) (base : I) :
    ∃ (R : ChartFramePacket (input base) (word base) E V)
      (Y : I → FrameAtom R.core),
      (letI := Fintype.ofFinite I; R.core = jointFrameCore (Q base).core fun i => (Q i).core) ∧
      (∀ i, (Y i).core = (Q i).core) ∧
      (∀ K : PacketRequest m n k b,
        OrdinaryRoomFits R.core (PacketRequest.empty (R.data.plan K).working.ordinary)
          { (R.data.plan K).working with ordinaryDomainRequirements := [] }) ∧
      JointFramePlanProvenance (Q base) (fun i => (Q i).core) R ∧
      JointFramePlanRoomProvenance (Q base) (fun i => (Q i).core) R ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions R.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains R.data.uniform_forward_anchors ∧
      (∀ (h : R.data.availability.History) (K : PacketRequest m n k b),
        K.Refines (R.data.availability.state h).request →
        PacketLabelGrowth (R.data.availability.state h).family
          (R.data.availability.state h).evaluation K (R.data.uniform_forward_anchors.growthBound K)) ∧
      (∀ h : R.data.availability.History,
        ∃ R₀, (R.data.availability.state h).request = (R.data.plan R₀).working) ∧
      ∃ (M : ∀ o : Option I, ChartFrameMember E R.regular
          (Option.elim o (FrameAtom.context R.core) Y).core)
        (l : List (Option I))
        (prepare : PacketRequest m n k b → PacketRequest m n k b)
        (refines : ∀ K : PacketRequest m n k b, K.Refines (prepare K)),
        HEq (M none).data R.data ∧ (∀ i, HEq (M (some i)).data (Q i).data) ∧
        (∀ K, prepare K = l.foldr
          (fun o acc => Hilbert16.OwningSymbols.unionReq ((M o).data.plan K).working acc) K) ∧
        (∀ o K, ((M o).data.plan K).working.Refines (prepare K)) ∧
      BaseFrameLibrary R.data
          (fun o : Option I => chartFrameSource E R.regular
            (Option.elim o (FrameAtom.context R.core) Y)) prepare refines := by
  classical
  let members : I → FrameAtom (Q base).core := fun i =>
    { core := (Q i).core
      backgroundAtlas_frame := (Q i).backgroundAtlas_frame.trans (Q base).backgroundAtlas_frame.symm
      background_frame := by
        funext sign j l
        rw [(Q i).core.background_raw_identity,(Q base).core.background_raw_identity,
          (Q i).backgroundAtlas_frame,(Q base).backgroundAtlas_frame]
      logarithm_frame := (Q i).logarithm_frame.trans (Q base).logarithm_frame.symm
      realLift_frame := (Q i).realLift_frame.trans (Q base).realLift_frame.symm
      freeDomain_frame := (Q i).freeDomain_frame.trans (Q base).freeDomain_frame.symm }
  have realized (i : I) : ChartFrameRealized E V (members i).core := by
    refine ⟨_,_,_,input i,word i,Q i,rfl,(Q i).comparisons,?_⟩
    change (∀ t, (Q i).core.transitionDomains t = []) ∧
      (∀ x, (Q i).core.labelDomains x = []) ∧ (∀ u, (Q i).core.useDomains u = [])
    rw [(trace i).core]
    exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨R,own,starts,rebase,growth,core,comparisons,states,read,plan,rooms,Y,member,_,response⟩ :=
    jointChartFramePacket_of_cohortSource_with_sourceRetention_and_ownRoomFits_and_historyGrowth
      (Q base) (trace base).source (Q base).comparisons (Q base).states members realized
      (fun i => (trace i).source.rawSource)
  have readMembers (h : R.data.availability.History) (i : I) :
      ∃ Ev : PacketEvaluation (Y i).core ((R.data.availability.state h).family.test ()),
        Ev.lift = ((R.data.availability.state h).evaluation ()).lift ∧
          ChartFrameBackgroundEvaluation E R.regular Ev := by
    rw [member i]
    exact read h i
  have realizeMembers (i : I) : ChartFrameRealized E V (Y i).core := by
    rw [member i]
    exact realized i
  have planned := chartFrameLibrary_plannedSeeds R comparisons Y realizeMembers
    response.context (fun i => response.reindex fun _ : Unit => i)
  let frameMember (i : I) : ChartFrameMember E R.regular (Y i).core :=
    (member i).symm ▸ (Q i).toMember (Q i).comparisons R.regular
  have memberData (i : I) : HEq (frameMember i).data (Q i).data := by
    have hc : (Q i).core = (Y i).core := (member i).symm
    change HEq (hc ▸ (Q i).toMember (Q i).comparisons R.regular).data _
    generalize (Y i).core = target at hc ⊢
    subst target
    exact HEq.rfl
  let M : ∀ o : Option I, ChartFrameMember E R.regular
      (Option.elim o (FrameAtom.context R.core) Y).core
    | none => R.toMember comparisons R.regular
    | some i => frameMember i
  obtain ⟨l,prepare,refines,_,literal,prepares,keeps⟩ := exists_chartFrameLibrary_join_literal M
  obtain ⟨seeds,context⟩ := chartFrameLibrary_seeds R states Y readMembers prepare refines
  let Src : Option I → SeededFrameAtom R.core :=
    fun o => chartFrameSource E R.regular (Option.elim o (FrameAtom.context R.core) Y)
  let L : FrameLibraryData R.data Src prepare refines (fun o => (Src o).toFrameAtom) :=
    { recipe := fun o => SeedRecipe.base Src prepare refines o
      context_cutoff_values := R.cutoff_values
      cutoff_values := fun o => (M o).cutoff_values
      growthBound := fun o => (M o).growthBound
      seeds := seeds
      contextSource := none
      contextSource_core := rfl
      contextGrowthBound := (M none).growthBound
      growthBound_sameShape := fun o => (M o).growthBound_sameShape
      contextGrowthBound_sameShape := (M none).growthBound_sameShape
      contextSeeds := context
      plannedSeeds := planned
      prepare_joinControls := keeps
      prepare_held := chartFrameLibrary_join_held R.core M l literal
      estimates := chartFrameLibrary_estimates R Y M prepare refines prepares }
  exact ⟨R,Y,core,member,own,plan,rooms,starts,rebase,growth,fun h => (states h).2.2,
    M,l,prepare,refines,HEq.rfl,memberData,literal,prepares,L,fun _ => rfl⟩

section Carrier

variable {a m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b} {E : FlagChartExtension D} {V : Set (Space k)}
  {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {input : PrimitiveFlagMap model D} {word : List (Fin a)}

end Carrier

end Hilbert16.CleanRoom
