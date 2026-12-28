import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorGerms
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.GraphListSeed
import Hilbert16.CleanRoom.Calculus.GraphPacketSamples
import Hilbert16.CleanRoom.Calculus.GraphSampleGerms
import Hilbert16.CleanRoom.Calculus.GraphSeedCutoff
import Hilbert16.CleanRoom.Calculus.GraphSeedJointResponse
import Hilbert16.CleanRoom.Calculus.GraphTailSlot
import Hilbert16.CleanRoom.Calculus.RealPathInput
import Hilbert16.CleanRoom.Calculus.ReferenceGapWitness
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.EliminationCharts.ImplicitGraphScales
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Reference backgrounds in a graph response -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι}

private theorem controlled_background_at_real {N : ℕ} (B : ControlledBackground N) (t : ℝ)
    (inside : (t : ℂ) ∈ B.domain) : B.value t = B.reference t := by
  have taylor : realTaylor N B.reference t 0 = B.reference t := by
    rw [realTaylor, Finset.sum_eq_single 0]
    · simp [realJet]
    · intro j _ hj
      simp [zero_pow hj]
    · simp
  have bound : ‖B.value t - B.reference t‖ ≤ 0 := by
    simpa [realJet, taylor, pow_succ] using B.comparison 0 (Nat.zero_le N) t 0 (by simpa using inside)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))

/-- At a real column of a band the Taylor background reads the reference background.
Source: `02-flags.tex:352–364`; `04-calculus.tex:95–109,141–158`. -/
theorem seed_referenceBackground_eq_jet (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (i : ι) (sign : Bool) (j l : Fin m) (t : ℝ)
    (inRoom : (t : ℂ) ∈ ((A.test i).geometry.room sign j).domain) :
    ((A.test i).path.referenceBackground t l : ℂ) = ((seed i).background sign j l).jet [] t := by
  let B := A.backgroundControl i sign j l
  have dom : (t : ℂ) ∈ B.domain := A.background_domain i sign j l
    ⟨inRoom, (A.test i).cut_le_re_of_mem_room inRoom⟩
  calc
    _ = B.reference t := (A.background_reference i sign j l t).symm
    _ = B.value t := (controlled_background_at_real B t dom).symm
    _ = ((A.test i).geometry.determination sign j).background t l := A.background_value i sign j l inRoom
    _ = _ := ((seed i).background_identity sign j l t inRoom).symm

/-- On a strict forward real column in the packet room, the real seed mark forces
the reference background of the test to be the packet's actual real background.
Source: `02-flags.tex:352–364`; `04-calculus.tex:95–109,675–687,795–811`. -/
theorem seed_referenceBackground_of_real_mark
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)) {i : ι} {t : ℝ}
    (past : (A.test i).workingAnchor - W.backstep < t)
    (inside : packetRealSourcePath (A.test i) t ∈ C.realDomain)
    (mark : (seed i).lift true C.firstBand = C.realLift (packetRealSourcePath (A.test i) t)) :
    (A.test i).path.referenceBackground t = C.realBackgroundFunction (packetRealSourcePath (A.test i) t) := by
  let T := A.test i
  have inRoom := T.root_ray_of_cut_lt C.firstBand C.firstBand_zero true past
  have input := realPathInput_eq_of_domains T (T.room_ordinary_range inRoom).1
    (T.path_backstep.trans_lt past)
  funext l
  let y := packetRealSourcePath T t
  let r := C.realBackground y inside l
  let hit : RepresentativeAt (C.background true C.firstBand l)
      ((seed i).background true C.firstBand l).lift (T.input t) :=
    ⟨r.representative, input.symm ▸ r.contains,
      r.same_lift.trans (((seed i).background_lift true C.firstBand l).trans mark).symm⟩
  apply Complex.ofReal_injective
  calc
    _ = ((seed i).background true C.firstBand l).jet [] t :=
      seed_referenceBackground_eq_jet seed i true C.firstBand l t inRoom
    _ = (C.background true C.firstBand l).value r.representative (T.input t) :=
      Hilbert16.PacketCalculus.evaluation_jet_at_representative _ inRoom hit []
    _ = r.value := congrArg _ input
    _ = _ := C.realBackground_identity y inside l

section GraphSlot

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}
  {graph : LiftedImplicitGraph S room branch} {tails : AmbientCoefficientTails S}
  {basis : OldImplicitTailBasis S} {library : OldImplicitTailLibrary S tails basis}
  {atlas : ImplicitTailAtlases library graph} {packet : ImplicitGraphPacketAtlases atlas}
  {Q : RealPacketField Tag F (n + q) (Fin.append b u)} {Z : PacketCore graph.Lift F n b}

/-- A seed at a real branch anchor gives the actual old reference background at that
column, with its own graph lift and its erased old real mark.
Source: `04-calculus.tex:95–109,675–687,795–811,998–1004,1068–1087`. -/
theorem Stage.graphSlot.seed_referenceBackground_at_branch (slot : Stage.graphSlot packet Q Z)
    (seed : ∀ i, PacketFlagEvaluation Z (A.test i)) {i : ι} {t : ℝ}
    (past : (A.test i).workingAnchor - W.backstep < t)
    (source : packetRealSourcePath (A.test i) t ∈ room.problem.sourceDomain)
    (anchor : VectorRepresentativeAt (graph.atDepth true S.context.firstBand.castSucc)
      ((seed i).lift true S.context.firstBand) ((A.test i).input t))
    (erased : graph.erase ((seed i).lift true S.context.firstBand) = S.context.realLift
      (realOrdinaryGraphInput (packetRealSourcePath (A.test i) t)
        (branch.value (packetRealSourcePath (A.test i) t))))
    (actual : anchor.value = fun j => (branch.value (packetRealSourcePath (A.test i) t) j : ℂ)) :
    (A.test i).path.referenceBackground t = S.context.realBackgroundFunction
      (realOrdinaryGraphInput (packetRealSourcePath (A.test i) t) (branch.value (packetRealSourcePath (A.test i) t))) := by
  let T := A.test i
  let y := packetRealSourcePath T t
  let x := realOrdinaryGraphInput y (branch.value y)
  let j := S.context.firstBand
  have inRoom := T.root_ray_of_cut_lt j S.context.firstBand_zero true past
  have realInput := realPathInput_eq_of_domains T (T.room_ordinary_range inRoom).1 (T.path_backstep.trans_lt past)
  have oldRoom : x ∈ S.context.realDomain := room.context_room y source (branch.value y) (room.root_room branch source)
  obtain ⟨rep, background, _⟩ := slot.seed_germs (seed i) true j inRoom
  have point : rep.value = anchor.value := (graph.atDepth true j.castSucc).overlap
    rep.representative anchor.representative (rep.same_lift.trans anchor.same_lift.symm)
    ⟨rep.contains, anchor.contains⟩
  have oldInput : ordinaryGraphInput (T.input t) rep.value = fun l => (x l : ℂ) := by
    exact (congrArg₂ ordinaryGraphInput realInput (point.trans actual)).trans
      (Hilbert16.EliminationCharts.ordinaryGraphInput_ofReal y (branch.value y))
  funext l
  obtain ⟨new, ⟨old, germ⟩, jets⟩ := background l
  let real := S.context.realBackground x oldRoom l
  have present : (fun a => (x a : ℂ)) ∈ (S.context.background true j l).domain old.representative :=
    oldInput ▸ old.contains
  have read : (S.context.background true j l).value old.representative (fun a => (x a : ℂ)) = real.value :=
    (S.context.background true j l).overlap old.representative real.representative
      (old.same_lift.trans (erased.trans real.same_lift.symm)) ⟨present, real.contains⟩
  apply Complex.ofReal_injective
  calc
    _ = ((seed i).background true j l).jet [] t := seed_referenceBackground_eq_jet seed i true j l t inRoom
    _ = (Z.background true j l).value new.representative (T.input t) := jets []
    _ = (S.context.background true j l).value old.representative (ordinaryGraphInput (T.input t) rep.value) :=
      germ.eq_of_nhds
    _ = real.value := (congrArg ((S.context.background true j l).value old.representative) oldInput).trans read
    _ = _ := S.context.realBackground_identity x oldRoom l

end GraphSlot

/-- A difference between the reference backgrounds of a comparison and its input
family prevents that exact comparison from being a flag-packet response.
Source: `04-calculus.tex:46–77,795–811`. -/
theorem no_graph_response_of_reference_gap {oldSource : Set (Space (n + k))}
    {oldFree : Set (Space k)} {far : RateThreshold m}
    (family : GraphEvaluationFamily oldSource oldFree A far)
    {i : ι} {t : ℝ} (gap : (A.test i).path.referenceBackground t ≠
      (family.actual.test i).path.referenceBackground t) :
    ¬ JointGrowth.HasGraphResponseGeometry family C := by
  rintro ⟨seed, answer, same, _⟩
  have ref := congrFun (answer.same_inputs i).2.2.1 t
  rw [same] at ref
  exact gap ref

/-- Even with a context seed, a reference-compatible comparison family may change
its background before the cut and fail the literal same-inputs requirement.
Source: `04-calculus.tex:40–77,95–109,795–811`. -/
theorem comparison_reference_gap_with_seed {b : Space 0} {W : PacketRequest 1 0 1 b}
    {K : PacketCore Tag singleFreeSignature 0 b} (A : ControlledPacketTests singleFreeSignature b W Unit)
    (seed : ∀ i, PacketFlagEvaluation K (A.test i))
    (zero : ∀ t l, (A.test ()).path.referenceBackground t l = 0)
    (oldSource : Set (Space (0 + 1))) (oldFree : Set (Space 1)) (far : RateThreshold 1) :
    ∃ family : GraphEvaluationFamily oldSource oldFree A far,
      Nonempty (∀ i, PacketFlagEvaluation K (A.test i)) ∧ ¬ JointGrowth.HasGraphResponseGeometry family K := by
  obtain ⟨family, t, _, gap⟩ := Acceptance.reference_gap_before_cut A zero oldSource oldFree far
  exact ⟨family, ⟨seed⟩, no_graph_response_of_reference_gap family (i := ()) (t := t) gap⟩

/-- A zero-background atlas cannot supply a seed for a positive reference background
at a forward real column. Source: `02-flags.tex:352–364`; `04-calculus.tex:95–109,795–811`. -/
theorem no_seed_of_positive_reference_at_zero_background (i : ι) (l : Fin m) (t : ℝ)
    (late : (A.test i).workingAnchor - W.backstep ≤ t)
    (positive : 0 < (A.test i).path.referenceBackground t l)
    (zero : ∀ r x, x ∈ (C.background true C.firstBand l).domain r →
      (C.background true C.firstBand l).value r x = 0) :
    ¬ Nonempty (∀ i, PacketFlagEvaluation C (A.test i)) := by
  rintro ⟨seed⟩
  let T := A.test i
  have continuous : Continuous (fun t => T.path.referenceBackground t l) :=
    (continuous_apply l).comp T.path.referenceBackground_smooth.continuous
  have nearby : ∀ᶠ v in 𝓝 t, 0 < T.path.referenceBackground v l :=
    continuous.continuousAt.eventually (Ioi_mem_nhds positive)
  have pastNeighborhood : ∀ᶠ v in 𝓝[Ioi t] t, t < v := self_mem_nhdsWithin
  obtain ⟨v, later, stillPositive⟩ :=
    (pastNeighborhood.and (nearby.filter_mono nhdsWithin_le_nhds)).exists
  have inRoom := T.root_ray_of_cut_lt C.firstBand C.firstBand_zero true (late.trans_lt later)
  obtain ⟨r, jets⟩ := ((seed i).background true C.firstBand l).sample_representative inRoom
  have vanishes : (T.path.referenceBackground v l : ℂ) = 0 :=
    (seed_referenceBackground_eq_jet seed i true C.firstBand l v inRoom).trans
      ((jets []).trans (zero r.representative _ r.contains))
  exact stillPositive.ne' (Complex.ofReal_injective vanishes)

/-- Old-source gaps can occur on an admitted reference ray. For the zero-background
chart, a comparison on the bumped reference has no response geometry at its exact
selected family. Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,795–811`. -/
theorem comparison_reference_gap_without_response {q : ℕ} {b : Space 0} {u : Space q}
    {P : OrdinaryImplicitProblem Tag singleFreeSignature 0 q b u} {S : RealSquarePacketSystem P}
    {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph S room branch)
    {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
    {library : OldImplicitTailLibrary S tails basis} {atlas : ImplicitTailAtlases library graph}
    (packet : ImplicitGraphPacketAtlases atlas) {broadOrder identify : ℕ}
    (mark : ComparisonMarking singleFreeSignature b graph.Lift)
    (compare : ComparisonPacketRequests graph broadOrder identify mark packet)
    (box : OrdinaryRoom 0 b) (accuracy d : ℕ)
    (realZero : ∀ y ∈ S.context.realDomain, S.context.realBackgroundFunction y = 0)
    (liftedZero : ∀ sign j l rep y, y ∈ (S.context.background sign j l).domain rep →
      (S.context.background sign j l).value rep y = 0)
    (windows : ∀ r : ℝ, (fun _ : Fin 1 => r) ∈ packetFreeInput (n := 0) '' room.problem.sourceDomain →
      ∃ j : ℕ, 3 ≤ j ∧ r ∈ Metric.ball (j : ℝ) (1 / 4))
    (old : ∀ t : ℝ, (fun _ : Fin 1 => Real.exp (Real.exp t)) ∈ S.context.freeDomain) :
    ∃ (W : PacketRequest 1 0 1 b) (A : ControlledPacketTests singleFreeSignature b W Unit)
      (far : RateThreshold 1) (samples : GraphPacketSamples graph packet A far
        (fun i => mark.band (A.test i)) (fun i => mark.terminal (A.test i))),
      AdmittedFamily branch A ∧ ¬ JointGrowth.HasGraphResponseGeometry samples.family packet.context := by
  obtain ⟨W, A, far, samples, t, admitted, _, _, positive, zero⟩ :=
    Acceptance.reference_bumps_in_source_gaps graph packet mark compare box accuracy d
      realZero liftedZero windows old
  refine ⟨W, A, far, samples, admitted,
    no_graph_response_of_reference_gap samples.family (i := ()) (t := t) ?_⟩
  intro same
  have first := congrFun same 0
  rw [first, zero] at positive
  exact (lt_irrefl 0) positive

/-- The gapped zero-background reference example has no flag-packet seed on the
context. Source: `02-flags.tex:352–364`; `04-calculus.tex:95–109,795–811`. -/
theorem comparison_reference_gap_without_seed {q : ℕ} {b : Space 0} {u : Space q}
    {P : OrdinaryImplicitProblem Tag singleFreeSignature 0 q b u} {S : RealSquarePacketSystem P}
    {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph S room branch)
    {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
    {library : OldImplicitTailLibrary S tails basis} {atlas : ImplicitTailAtlases library graph}
    (packet : ImplicitGraphPacketAtlases atlas) {broadOrder identify : ℕ}
    (mark : ComparisonMarking singleFreeSignature b graph.Lift)
    (compare : ComparisonPacketRequests graph broadOrder identify mark packet)
    (box : OrdinaryRoom 0 b) (accuracy d : ℕ)
    (realZero : ∀ y ∈ S.context.realDomain, S.context.realBackgroundFunction y = 0)
    (liftedZero : ∀ sign j l rep y, y ∈ (S.context.background sign j l).domain rep →
      (S.context.background sign j l).value rep y = 0)
    (windows : ∀ r : ℝ, (fun _ : Fin 1 => r) ∈ packetFreeInput (n := 0) '' room.problem.sourceDomain →
      ∃ j : ℕ, 3 ≤ j ∧ r ∈ Metric.ball (j : ℝ) (1 / 4))
    (old : ∀ t : ℝ, (fun _ : Fin 1 => Real.exp (Real.exp t)) ∈ S.context.freeDomain) :
    ∃ (W : PacketRequest 1 0 1 b) (A : ControlledPacketTests singleFreeSignature b W Unit),
      AdmittedFamily branch A ∧ ¬ Nonempty (∀ i, PacketFlagEvaluation packet.context (A.test i)) := by
  obtain ⟨W, A, _, samples, t, admitted, ready, _, positive, _⟩ :=
    Acceptance.reference_bumps_in_source_gaps graph packet mark compare box accuracy d
      realZero liftedZero windows old
  have late : (A.test ()).workingAnchor - W.backstep ≤ t :=
    (sub_le_sub_right (samples.family.anchor_le ()) W.backstep).trans
      (by simpa only [Complex.ofReal_re] using ready.1.1)
  refine ⟨W, A, admitted, no_seed_of_positive_reference_at_zero_background () 0 t late positive ?_⟩
  intro r y inside
  obtain ⟨U, s, _, hit, _, domain, _, eq⟩ :=
    (packet.background_to true packet.context.firstBand 0).represented r y inside
  exact (eq hit).trans (liftedZero true packet.context.firstBand 0 s.scalar _ (domain hit).2)

#print axioms seed_referenceBackground_eq_jet
#print axioms seed_referenceBackground_of_real_mark
#print axioms Stage.graphSlot.seed_referenceBackground_at_branch
#print axioms no_graph_response_of_reference_gap
#print axioms comparison_reference_gap_with_seed
#print axioms no_seed_of_positive_reference_at_zero_background
#print axioms comparison_reference_gap_without_response
#print axioms comparison_reference_gap_without_seed

end Hilbert16.CleanRoom
