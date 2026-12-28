import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.GraphTailSlot
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RetestAlongFormal
import Hilbert16.CleanRoom.Tools.RetestAlongInputRules
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestImplicitBackgroundInputRules
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestImplicitOldRules
import Hilbert16.CleanRoom.Tools.RetestImplicitTransition
import Hilbert16.CleanRoom.Tools.RetestOrdinaryGraph
import Hilbert16.CleanRoom.Tools.RetestSelectedImplicitCompare
import Hilbert16.CleanRoom.Tools.RetestSelectedImplicitReads
import Hilbert16.CleanRoom.Tools.RetestSolvedStage
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The selected regular graph and its finite formal library -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}


/-- The selected graph and its actual scalar outputs admit one finite
coefficient grammar with the full formal independent array identities.
The graph, scalar outputs and lateral determinations are the original
selected ones. Source: 04-calculus.tex:1068–1105,1110–1117. -/
def SelectedRegularGraphFormalLibraries (source : RootCertificate P A) : Prop :=
  ∀ {T : Type} {M K l d q : ℕ} {G : FlagSignature M K} {c : Space l} {r : Space q}
    {Y : Fin (d+1) → RealPacketField T G (l+q) (Fin.append c r)}
    {W : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y W)
    (idx : Fin q → Fin (d+1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y W idx H.ready reg).isSome),
    let J := (Stage.solveWithRaws Y W idx H.ready reg).get ok
    ∃ (tails : AmbientCoefficientTails (Stage.system Y idx H.ready reg))
      (basis : OldImplicitTailBasis (Stage.system Y idx H.ready reg))
      (L : OldImplicitTailLibrary (Stage.system Y idx H.ready reg) tails basis)
      (T : ImplicitTailAtlases L J.2.2.1) (K : ImplicitGraphPacketAtlases T),
      L.SelectedImplicitFormalLibrary ∧ ∀ i, Stage.graphSlot K (Y i) (J.2.2.2.val i)

open private same_solves move_not_solves from Hilbert16.CleanRoom.Tools.RetestAlongInputRules

variable {TU TW : Type} {MU KU NU MW KW NW dU dW q : ℕ}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU+1) → RealPacketField TU GU (NU+q) (Fin.append bU u)}
  {YW : Fin (dW+1) → RealPacketField TW GW (NW+q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- Apply the independent coefficient rules to the actual selected
library of a matched regular square. The existing input series identify
each equation and old basis entry, and the same ordinary limiting graph
pullbacks compare every terminal coefficient. -/
theorem Retention.solved_series_of_selectedFormalLibraries (libraries : SelectedRegularGraphFormalLibraries source)
    {HU : StageHistory source YU BU} {HW : StageHistory source YW BW}
    (p : Retention HU.endpoint HW.endpoint) {sub : ℕ → ℕ} (same : p.SameStage sub) (pass : p.Passive)
    (idx : Fin q → Fin (dU+1)) (regU : Stage.Regular YU idx)
    (regW : Stage.Regular YW (p.slot ∘ idx))
    (okU : (Stage.solveWithRaws YU BU idx HU.ready regU).isSome)
    (okW : (Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).isSome)
    (sU sW : ℕ → ℕ) (strictU : StrictMono sU) (strictW : StrictMono sW)
    (alongU : RegimeAt (((Stage.solveWithRaws YU BU idx HU.ready regU).get okU).scalar 0).core
      (fun a => eraseGraphState (BU.point (sU a))))
    (alongW : RegimeAt (((Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).get okW).scalar 0).core
      (fun a => eraseGraphState (BW.point (sW a))))
    (out : Retention (HU.implicit idx regU okU sU strictU alongU).endpoint
      (HW.implicit (p.slot ∘ idx) regW okW sW strictW alongW).endpoint)
    (insertion : p.sameInsertion out) (bg : p.BackgroundSeries) (count : dU = dW) :
    (∀ i, out.arrays i) ∧ out.BackgroundSeries := by
  obtain ⟨sigma,ord,_,first⟩ := p.split_unknowns (HU := HU) (HW := HW) pass
  have sigmaEq : sigma = out.ordinary := by
    ext i
    exact (first i).trans (insertion.2.2.1.1 i).symm
  subst sigma
  have selectOrd (t : Space NW) (x : Space q) :
      coordinateSelector (𝕜 := ℝ) p.ordinary (Fin.append t x) = Fin.append (t ∘ out.ordinary) x := by
    funext j
    induction j using Fin.addCases with
    | left i => simp [coordinateSelector_apply,ord,passiveSigma,Fin.append_left] <;> rfl
    | right i =>
      simp only [coordinateSelector_apply,ord,passiveSigma,Fin.addCases_right,Fin.append_right]
      exact (Fin.append_right (fun l : Fin NU => t (out.ordinary l)) x i).symm
  let JU := (Stage.solveWithRaws YU BU idx HU.ready regU).get okU
  let JW := (Stage.solveWithRaws YW BW (p.slot ∘ idx) HW.ready regW).get okW
  let π := coordinateSelector (𝕜 := ℝ) p.ordinary
  have base : π (Fin.append bW u) = Fin.append bU u := funext p.base
  have node : out.node = p.node := eq_of_heq insertion.1
  have slots : out.slot = p.slot := RelEmbedding.ext fun i =>
    (out.slot_eq_cast count i).trans (p.slot_eq_cast count i).symm
  have commute := p.limitingGraph_commutes same idx regU regW JU JW out.ordinary selectOrd
  have inputArrays (X : PacketTree MU (NU+q) (Fin.append bU u))
      (Y : PacketTree MW (NW+q) (Fin.append bW u))
      (series : ∀ sign, (Y.array sign).toHahnSeries = p.reindexSeries ((X.array sign).toHahnSeries)) :
      out.IndependentArrays π base X Y := by
    constructor
    · intro sign ν
      change (Y.array sign).coeff (raiseExponent out.node ν) = p.coefficientPullback ((X.array sign).coeff ν)
      rw [node]
      exact (congrArg (fun z => z.coeff (raiseExponent p.node ν)) (series sign)).trans
        (p.reindexSeries_retained ((X.array sign).toHahnSeries) ν)
    · intro sign ν outside
      rw [node] at outside
      exact (congrArg (fun z => z.coeff ν) (series sign)).trans
        (p.reindexSeries_new ((X.array sign).toHahnSeries) outside)
  have selectedScalar (i : Fin (dU+1)) : out.IndependentArrays π base (YU i).core.tree
      (YW (p.slot i)).core.tree := by
    apply inputArrays
    intro sign
    exact Retention.arrays.reindexSeries p (same.2.2.2.2 i) sign
  have scalar (i : Fin (dU+1)) : out.IndependentArrays π base (YU i).core.tree
      (YW (out.slot i)).core.tree := by
    rw [slots]
    exact selectedScalar i
  obtain ⟨tailsU,basisU,LU,old,packetU,formalU,slotsU⟩ := libraries HU idx regU okU
  obtain ⟨tailsW,basisW,LW,new,packetW,formalW,slotsW⟩ := libraries HW (p.slot ∘ idx) regW okW
  have backgroundU (l : Fin MU) : ((JU.2.2.2.val 0).backgroundAtlas l).tree = (packetU.context.backgroundAtlas l).tree := by
    rw [(slotsU 0).2.2.1]
  have backgroundW (l : Fin MW) : ((JW.2.2.2.val 0).backgroundAtlas l).tree = (packetW.context.backgroundAtlas l).tree := by
    rw [(slotsW 0).2.2.1]
  have backgroundArrays (l : Fin MU) (dep : l ∉ range GU.freeNode) :
      out.IndependentArrays π base ((YU 0).core.backgroundAtlas l).tree ((YW 0).core.backgroundAtlas (out.node l)).tree := by
    rw [node]
    exact inputArrays _ _ (bg l dep)
  obtain ⟨retained,inserted,zero⟩ := retainedImplicitInputRulesForSelectedLibraries_proof out π base selectOrd (fun i => by
    change out.IndependentArrays π base (YU (idx i)).core.tree (YW (p.slot (idx i))).core.tree
    exact selectedScalar (idx i)) (fun l dep => by
    change out.IndependentArrays π base ((YU 0).core.backgroundAtlas l).tree ((YW 0).core.backgroundAtlas (out.node l)).tree
    exact backgroundArrays l dep) LU LW formalU formalW
  exact out.implicitSeries_of_old_rules π base packetU packetW YU YW JU.2.2.2.val JW.2.2.2.val
    (fun _ => rfl) (fun _ => rfl) backgroundU backgroundW slotsU slotsW commute retained inserted zero scalar backgroundArrays

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual matched square transition follows from the original
independent-input finite coefficient rules, including the complete
background and scalar arrays. -/
theorem SelectedRegularGraphFormalLibraries.transition (libraries : SelectedRegularGraphFormalLibraries source) :
    RetainedImplicitTransition source := by
  intro U V U' V' i j p out sub same pass ins left right step solved bg count
  have solved' := (same_solves p step).mp solved
  cases left <;> cases right
  all_goals try (simp only [Instruction.solves] at solved solved')
  all_goals try (exact (move_not_solves _ solved).elim)
  all_goals try (exact (move_not_solves _ solved').elim)
  case solve.solve =>
    rename_i TE ME KE lE qE dE GE cE uE YE BE HE idxE regE okE sE strictE alongE
      TD MD KD lD qD dD GD cD uD YD BD HD idxD regD okD sD strictD alongD
    simp [Retention.step] at step
    obtain ⟨l,l',q,c,c',r,idx,⟨hl,hq,_,hc,hr,hi⟩,⟨hl',hq',_,hc',hr',hi'⟩,_⟩ := step
    subst q
    subst qD
    have uEq : uD = uE := eq_of_heq (hr'.trans hr.symm)
    subst uD
    have idxEq : idx = idxE := eq_of_heq hi.symm
    subst idx
    have eq : idxD = p.slot ∘ idxE := eq_of_heq hi'
    subst idxD
    exact p.solved_series_of_selectedFormalLibraries libraries same pass idxE regE regD okE okD sE sD
      strictE strictD alongE alongD out ins bg count

/-- The complete finite retest is a consequence of the finite original
coefficient rules and the packet calculus for the reached charts. -/
theorem retestAlong_of_selectedFormalLibraries (calculus : Packages.FormulaPacketClosure source)
    (libraries : SelectedRegularGraphFormalLibraries source) (E J : Endpoint source) (g : Retention E.first J) :
    RetestAlong E J g := retestAlong_of_implicitTransition calculus libraries.transition E J g

#print axioms Retention.solved_series_of_selectedFormalLibraries
#print axioms SelectedRegularGraphFormalLibraries.transition
#print axioms retestAlong_of_selectedFormalLibraries

end Hilbert16.CleanRoom
