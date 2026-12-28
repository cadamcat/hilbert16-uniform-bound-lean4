import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.RetestStoredSeries
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphArrays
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
import Hilbert16.CleanRoom.Tools.RetestAlongSelectedFormalLibraries
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestFormalTailReads
import Hilbert16.CleanRoom.Tools.RetestImplicitBackgroundInputRules
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestImplicitTransition
import Hilbert16.CleanRoom.Tools.RetestIndependentOwningSymbols
import Hilbert16.CleanRoom.Tools.RetestOrdinaryGraph
import Hilbert16.CleanRoom.Tools.RetestPureGraphCompare
import Hilbert16.CleanRoom.Tools.RetestSolvedStage
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Pure formal arrays of chosen regular graph substitutions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open scoped Topology
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}


/-- The selected regular graph outputs carry the signed coefficient arrays
of their finite ordinary implicit substitution. The pure candidate is
computed from the actual original independent scalar and background
arrays. Source: 04-calculus.tex:1012–1105. -/
def PureSelectedGraphArrays (source : RootCertificate P A) : Prop :=
  ∀ {T : Type} {M K l d q : ℕ} {G : FlagSignature M K} {c : Space l} {r : Space q}
    {Y : Fin (d+1) → RealPacketField T G (l+q) (Fin.append c r)}
    {W : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y W)
    (idx : Fin q → Fin (d+1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y W idx H.ready reg).isSome),
    let S := Stage.system Y idx H.ready reg
    let J := (Stage.solveWithRaws Y W idx H.ready reg).get ok
    let symbols := retainedSymbols S.context S.contextData
    (∀ i, (J.2.2.2.val i).tree.array =
      (pureGraphArray symbols J.2.2.1.ordinary (Y i).core.tree 0).array) ∧
    ∀ l ∉ range G.freeNode, ((J.2.2.2.val 0).backgroundAtlas l).tree.array =
      (pureGraphArray symbols J.2.2.1.ordinary (S.context.backgroundAtlas l).tree 0).array

open private same_solves move_not_solves from Hilbert16.CleanRoom.Tools.RetestAlongInputRules

variable {TU TW : Type} {MU KU NU MW KW NW dU dW q : ℕ}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU+1) → RealPacketField TU GU (NU+q) (Fin.append bU u)}
  {YW : Fin (dW+1) → RealPacketField TW GW (NW+q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- Pure formal substitution preserves retained signed arrays of both
scalar and dependent background outputs of a matched regular square. -/
theorem Retention.solved_series_of_pureSelectedGraphArrays_names (libraries : PureSelectedGraphArrays source)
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
    (insertion : p.sameInsertion out) (bg : p.BackgroundSeries) (slots : out.slot = p.slot) :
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
  obtain ⟨slotsU,bgU⟩ := libraries HU idx regU okU
  obtain ⟨slotsW,bgW⟩ := libraries HW (p.slot ∘ idx) regW okW
  have backgroundArrays (l : Fin MU) (dep : l ∉ range GU.freeNode) :
      out.IndependentArrays π base ((YU 0).core.backgroundAtlas l).tree ((YW 0).core.backgroundAtlas (out.node l)).tree := by
    rw [node]
    exact inputArrays _ _ (bg l dep)
  let SU := Stage.system YU idx HU.ready regU
  let SW := Stage.system YW (p.slot ∘ idx) HW.ready regW
  let symbolsU := retainedSymbols SU.context SU.contextData
  let symbolsW := retainedSymbols SW.context SW.contextData
  have eqs (i : Fin q) : out.IndependentArrays π base (YU (idx i)).core.tree (YW (p.slot (idx i))).core.tree := by
    exact selectedScalar (idx i)
  have independentBg : out.IndependentBackgroundArrays SU SW π base := backgroundArrays
  have symbols := out.independentOwningSymbols_of_backgrounds π base selectOrd independentBg
  have compare (X : PacketTree MU (NU+q) (Fin.append bU u))
      (Y : PacketTree MW (NW+q) (Fin.append bW u))
      (pair : out.IndependentArrays π base X Y) (sign : Bool) :
      ((pureGraphArray symbolsW JW.2.2.1.ordinary Y 0).array sign).toHahnSeries =
        out.reindexSeries ((pureGraphArray symbolsU JU.2.2.1.ordinary X 0).array sign).toHahnSeries := by
    apply out.pureGraphArray_compare π base symbolsU symbolsW JU.2.2.1.ordinary JW.2.2.1.ordinary
      selectOrd eqs symbols commute X Y 0 0
    · intro l
      simp
    · intro sg ν hn l hl
      exact (Nat.not_lt_zero _ hl).elim
    · exact pair
  constructor
  · intro i
    apply out.arrays_of_reindexSeries
    intro sign
    change ((JW.2.2.2.val (out.slot i)).tree.array sign).toHahnSeries =
      out.reindexSeries ((JU.2.2.2.val i).tree.array sign).toHahnSeries
    have readU : (JU.2.2.2.val i).tree.array =
        (pureGraphArray symbolsU JU.2.2.1.ordinary (YU i).core.tree 0).array := slotsU i
    have readW : (JW.2.2.2.val (out.slot i)).tree.array =
        (pureGraphArray symbolsW JW.2.2.1.ordinary (YW (out.slot i)).core.tree 0).array := slotsW (out.slot i)
    have hU := congrArg (fun A : PairedArray MU NU bU => (A sign).toHahnSeries) readU
    have hW := congrArg (fun A : PairedArray MW NW bW => (A sign).toHahnSeries) readW
    have h := compare (YU i).core.tree (YW (out.slot i)).core.tree (scalar i) sign
    exact hW.trans (h.trans (congrArg out.reindexSeries hU.symm))
  · intro l dep sign
    change (((JW.2.2.2.val 0).backgroundAtlas (out.node l)).tree.array sign).toHahnSeries =
      out.reindexSeries (((JU.2.2.2.val 0).backgroundAtlas l).tree.array sign).toHahnSeries
    have readU : ((JU.2.2.2.val 0).backgroundAtlas l).tree.array =
        (pureGraphArray symbolsU JU.2.2.1.ordinary ((YU 0).core.backgroundAtlas l).tree 0).array := bgU l dep
    have readW : ((JW.2.2.2.val 0).backgroundAtlas (out.node l)).tree.array =
        (pureGraphArray symbolsW JW.2.2.1.ordinary ((YW 0).core.backgroundAtlas (out.node l)).tree 0).array :=
      bgW (out.node l) (out.dependent l dep)
    have hU := congrArg (fun A : PairedArray MU NU bU => (A sign).toHahnSeries) readU
    have hW := congrArg (fun A : PairedArray MW NW bW => (A sign).toHahnSeries) readW
    have h := compare ((YU 0).core.backgroundAtlas l).tree ((YW 0).core.backgroundAtlas (out.node l)).tree
      (backgroundArrays l dep) sign
    exact hW.trans (h.trans (congrArg out.reindexSeries hU.symm))

/-- Equal actual counts give the literal special case of the ordered comparison. -/
theorem Retention.solved_series_of_pureSelectedGraphArrays (libraries : PureSelectedGraphArrays source)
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
    (∀ i, out.arrays i) ∧ out.BackgroundSeries :=
  p.solved_series_of_pureSelectedGraphArrays_names libraries same pass idx regU regW okU okW sU sW
    strictU strictW alongU alongW out insertion bg (RelEmbedding.ext fun i =>
      (out.slot_eq_cast count i).trans (p.slot_eq_cast count i).symm)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual matched square transition follows from the original
independent-input finite coefficient rules, including the complete
background and scalar arrays. -/
theorem PureSelectedGraphArrays.transition (libraries : PureSelectedGraphArrays source) :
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
    exact p.solved_series_of_pureSelectedGraphArrays libraries same pass idxE regE regD okE okD sE sD
      strictE strictD alongE alongD out ins bg count

/-- The complete finite retest is a consequence of the finite original
coefficient rules and the packet calculus for the reached charts. -/
theorem retestAlong_of_pureSelectedGraphArrays (calculus : Packages.FormulaPacketClosure source)
    (libraries : PureSelectedGraphArrays source) (E J : Endpoint source) (g : Retention E.first J) :
    RetestAlong E J g := retestAlong_of_implicitTransition calculus libraries.transition E J g

#print axioms Retention.solved_series_of_pureSelectedGraphArrays_names
#print axioms Retention.solved_series_of_pureSelectedGraphArrays
#print axioms PureSelectedGraphArrays.transition
#print axioms retestAlong_of_pureSelectedGraphArrays

end Hilbert16.CleanRoom
