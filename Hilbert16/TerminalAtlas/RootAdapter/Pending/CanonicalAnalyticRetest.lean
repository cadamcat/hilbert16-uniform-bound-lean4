import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticCore
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticLeaf
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticRule
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticTransition
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveMonomialTerminal
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeList
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedRawFamily
/-! # Retesting an analytic function of the ordinary coordinates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.OrdinaryAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {n N : ℕ} {b : Space n} {b' : Space N}

/-- The ordinary analytic datum contains the germ point. -/
theorem Datum.center_mem (L : Datum n b) : complexify b ∈ L.domain :=
  L.ball (Metric.mem_closedBall_self (mul_pos two_pos L.radius_pos).le)

/-- Pull back the real function, its holomorphic representative and its
domain along the retained ordinary coordinates.
Source: `04-calculus.tex:1121–1133`. -/
def Datum.pullbackCoordinates (L : Datum n b) (p : Fin n ↪ Fin N)
    (base : (fun i => b' (p i)) = b) : Datum N b' := by
  let r : Space N →L[ℝ] Space n := coordinateSelector p
  let c : ComplexSpace N →L[ℂ] ComplexSpace n := coordinateSelector p
  have realBase : r b' = b := base
  have complexBase : c (complexify b') = complexify b :=
    funext fun i => congrArg Complex.ofReal (congrFun base i)
  have real : AnalyticAt ℝ (L.real ∘ r) b' := by
    apply AnalyticAt.comp _ (r.analyticAt b')
    rw [realBase]
    exact L.real_analytic
  have center : complexify b' ∈ c ⁻¹' L.domain := by
    change c (complexify b') ∈ L.domain
    rw [complexBase]
    exact L.center_mem
  have hol : AnalyticOnNhd ℂ (L.value ∘ c) (c ⁻¹' L.domain) :=
    L.analytic.comp (c.analyticOnNhd _) (fun _ hx => hx)
  have tend : Tendsto r (𝓝 b') (𝓝 b) := by
    simpa only [realBase] using r.continuous.tendsto b'
  have agree : ∀ᶠ t in 𝓝 b', (L.value ∘ c) (complexify t) = ((L.real ∘ r) t : ℂ) :=
    tend.eventually L.germ
  exact ofLeaf (L.real ∘ r) (L.value ∘ c) (c ⁻¹' L.domain) real
    (L.domain_open.preimage c.continuous) center hol agree

private theorem Datum.core_ordinary {Tag : Type} {m k : ℕ} {F : FlagSignature m k}
    (L : Datum n b) (K : PacketCore Tag F n b)
    (inside : ∀ x ∈ K.realDomain, realOrdinaryMap n k x ∈ L.domain) :
    RootExpression.ordinary L.real L.value L.real_analytic (L.core K inside) := by
  refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
  · intro sign
    change (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) L.ordinaryGerm).coeff
      (0 : Retest.FlagExponent m) = _
    rw [Retest.CoefficientArray.coeff_constantHom, ite_eq_left rfl]
    rfl
  · intro sign ν ne
    change (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) L.ordinaryGerm).coeff ν = 0
    rw [Retest.CoefficientArray.coeff_constantHom, ite_eq_right ne]

open Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

private theorem Datum.core_unusedFamily {Tag : Type} {m k : ℕ} {F : FlagSignature m k}
    (L : Datum n b) (K : PacketCore Tag F n b)
    (inside : ∀ x ∈ K.realDomain, realOrdinaryMap n k x ∈ L.domain) (j : Fin m) :
    UnusedFamily (L.core K inside).coefficientFamily L.domain j := by
  refine UnusedFamily.of_core (L.core K inside) (fun _ _ absent => (absent rfl).elim) ?_ ?_ ?_
  · intro _ sign α c known r s x _ _ _
    have zero : c = 0 := known
    subst c
    change L.leafValue k (PacketLabel.child j α 0) x =
      if (0 : ℝ) = 0 then L.leafValue k ⟨j.castSucc, α⟩ x else 0
    rw [ite_eq_left rfl]
    exact (L.leafValue_zero_child j α x).symm
  · intro _ sign α _
    refine ⟨L.coefficient sign (zeroExtension j α), subset_rfl, ?_⟩
    intro r x _ _
    have zero : zeroExtension j α = 0 ↔ α = 0 := by
      constructor
      · intro same
        have before := congrArg (fun ν => PacketLabel.takePrefix ν j) same
        rw [takePrefix_zeroExtension] at before
        exact before
      · rintro rfl
        funext i
        simp [zeroExtension]
    change (if α = 0 then L.value (ordinaryProjection x) else 0) =
      if zeroExtension j α = 0 then L.value (ordinaryProjection x) else 0
    simp only [zero]
  · intro _ sign ν nonzero
    apply (L.core K inside).tree.absent_leaf sign ν j
    change ν j ∉ ({0} : Set ℝ)
    exact fun h => nonzero (Set.mem_singleton_iff.mp h)

end Hilbert16.CleanRoom.OrdinaryAnalytic

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.PacketCalculus
open OrdinaryAnalytic

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}

/-- Retesting the analytic leaf uses the actual ordinary analytic core on
each frame. At a last inserted band the terminal representative is
available on the pulled-back ordinary domain.
Source: `04-calculus.tex:185–209,1107–1136`. -/
theorem rebuild_ordinaryAnalytic
    (K : PacketCore (FlagLift F) F n b)
    (K' : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (erase : Fin (m + 1) → FlagLift S.signature → FlagLift F)
    (L : Datum n b) (base : ordinary S S.flag.ordinaryLimit = b)
    (inside : ∀ x ∈ K.realDomain, realOrdinaryMap n k x ∈ L.domain)
    (inside' : ∀ x ∈ K'.realDomain,
      (realOrdinaryMap S.ordinaryCount S.freeCount x ∘ S.retainedOrdinary) ∈ L.domain) :
    let L' := L.pullbackCoordinates S.retainedOrdinary base
    let X := L.core K inside
    let Y := L'.core K' inside'
    Joint.rebuild (C := C) D S.oldNode free S.retainedOrdinary (project S free) (project S free) erase
        (.analytic L.real L.value L.domain L.real_analytic L.domain_open L.center_mem L.analytic L.germ)
        X (ULift.up ()) Y
        ⟨.analytic L'.real L'.value L'.domain L'.real_analytic L'.domain_open L'.center_mem L'.analytic L'.germ,
          ULift.up ()⟩ ∧
      Terminal S X.toPacketAtlas Y.toPacketAtlas ∧
      (∀ x ∈ Y.realDomain, project S free x ∈ X.realDomain →
        Y.realFunction x = X.realFunction (project S free x)) ∧
      (∀ (j : Fin S.scaleCount), j ∉ range S.oldNode → ∀ sign α,
        reachableRawPrefix Y.tree sign j.isLt.le α → Y.tree.children sign j α = {0}) ∧
      RawUnused S.oldNode Y.coefficientFamily L'.domain := by
  intro L' X Y
  have before := L.core_ordinary K inside
  have after := L'.core_ordinary K' inside'
  have terminal : Terminal S X.toPacketAtlas Y.toPacketAtlas :=
    terminal_of_ordinary_pullback base before after
  refine ⟨?_, terminal, ?_, fun _ _ _ _ _ => rfl, fun j _ => L'.core_unusedFamily K' inside' j⟩
  · refine ⟨⟨rfl, rfl, rfl⟩, L'.real_analytic, after, ?_⟩
    intro r x hx
    exact hx.2
  · intro x _ _
    change L.value (fun i => (x (Fin.castAdd S.freeCount (S.retainedOrdinary i)) : ℂ)) =
      L.value (fun i => (project (𝕜 := ℝ) S free x (Fin.castAdd k i) : ℂ))
    congr 1
    funext i
    rw [project, Fin.append_left]

#print axioms rebuild_ordinaryAnalytic

end Hilbert16.CleanRoom.Refinement

namespace Hilbert16.CleanRoom.Refinement

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.EliminationCharts Hilbert16.PacketCalculus
open Joint JointGrowth OrdinaryAnalytic
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {L : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {O : Set (ComplexSpace S.ordinaryCount)}

/-- An ordinary analytic occurrence appends its pulled-back germ to the
given list. The projected old real room supplies its domain on real inputs.
Source: `04-calculus.tex:185–209,223–241,1121–1133`. -/
theorem memberExtension_ordinaryAnalytic (eligible : FloorPlan.eligible S free)
    (g : Space n → ℝ) (G : ComplexSpace n → ℂ) (U : Set (ComplexSpace n))
    (hg : AnalyticAt ℝ g b) (op : IsOpen U) (center : complexify b ∈ U)
    (hol : AnalyticOnNhd ℂ G U)
    (germ : ∀ᶠ t in 𝓝 b, G (complexify t) = (g t : ℂ))
    (roomU : O ⊆ (fun z : ComplexSpace S.ordinaryCount => z ∘ S.retainedOrdinary) ⁻¹' U) :
    MemberExtension (D := D) (free := free) (L := L) (O := O)
      (.analytic g G U hg op center hol germ : RootExpression C) := by
  intro old w realized value projected v T list room
  have before : RootExpression.ordinary g G hg old ∧
      ∀ r x, x ∈ old.central.domain r → (fun i => x (Fin.castAdd k i)) ∈ U := realized
  let base := (retest_chart_projection S free eligible).1
  let datum := ofLeaf g G U hg op center hol germ
  let datum' := datum.pullbackCoordinates S.retainedOrdinary base
  have ordinaryInput (x : Space (S.ordinaryCount + S.freeCount)) :
      (fun i => (x (Fin.castAdd S.freeCount (S.retainedOrdinary i)) : ℂ)) =
        realOrdinaryMap n k (project S free x) := by
    funext i
    change (x (Fin.castAdd S.freeCount (S.retainedOrdinary i)) : ℂ) =
      ((project S free x (Fin.castAdd k i) : ℝ) : ℂ)
    rw [project, Fin.append_left]
  have inside (x) (hx : x ∈ L.realDomain) :
      realOrdinaryMap S.ordinaryCount S.freeCount x ∈ datum'.domain := by
    change (fun i => (x (Fin.castAdd S.freeCount (S.retainedOrdinary i)) : ℂ)) ∈ U
    rw [ordinaryInput]
    exact before.2 (old.realCentral _ (projected hx)).representative _
      (old.realCentral _ (projected hx)).contains
  let Z := datum'.atom L inside
  let T' := Fin.snoc (α := fun _ => FrameAtom L) T Z
  let f' : RootExpression D :=
    .analytic datum'.real datum'.value datum'.domain datum'.real_analytic
      datum'.domain_open datum'.center_mem datum'.analytic datum'.germ
  have enlarged : ListedLaw L T' := by
    obtain ⟨V, near, order, law, one, regime, c₀, isContext⟩ := list
    refine ⟨V, near, order, datum'.finiteListLaw law c₀ isContext inside, one, regime, c₀.castSucc, ?_⟩
    rwa [show T' c₀.castSucc = T c₀ from Fin.snoc_castSucc _ _ _]
  have sameRoom (j : Fin (v + 1)) : (T' j).core.realDomain = L.realDomain := by
    induction j using Fin.lastCases with
    | last => rw [show T' (Fin.last v) = Z from Fin.snoc_last _ _]; rfl
    | cast j => simpa only [T', Fin.snoc_castSucc] using room j
  have after := datum'.core_ordinary L inside
  have oldValue (x) (hx : x ∈ Z.core.realDomain) :
      Z.core.realFunction x = old.realFunction (project S free x) := by
    change G (fun i => (x (Fin.castAdd S.freeCount (S.retainedOrdinary i)) : ℂ)) =
      old.realFunction (project S free x)
    rw [ordinaryInput]
    exact (before.1.1 (old.realCentral _ (projected hx)).representative _
      (old.realCentral _ (projected hx)).contains).symm.trans
      (old.realFunction_identity _ (projected hx))
  have newValue (x) (hx : x ∈ Z.core.realDomain) :
      Z.core.realFunction x = (f'.eval x : ℂ) := by
    rw [oldValue x hx, value _ (projected hx)]
    change (g (fun i => project S free x (Fin.castAdd k i)) : ℂ) =
      (g (fun i => x (Fin.castAdd S.freeCount (S.retainedOrdinary i))) : ℂ)
    simp only [project, Fin.append_left]
  have terminal : Terminal S old.toPacketAtlas Z.core.toPacketAtlas :=
    terminal_of_ordinary_pullback base before.1 after
  refine ⟨v + 1, T', Fin.last v, CanonicalList.Extends.snoc T Z, enlarged, sameRoom, ?_⟩
  rw [show T' (Fin.last v) = Z from Fin.snoc_last _ _]
  refine ⟨⟨f', ULift.up ()⟩, ?_, ⟨after, fun _ _ h => h.2⟩, terminal, ?_, newValue, oldValue, rfl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, datum'.real_analytic, after, fun _ _ h => h.2⟩
  · exact RawUnused.mono (fun j _ => datum'.core_unusedFamily L inside j) roomU

#print axioms memberExtension_ordinaryAnalytic

end Hilbert16.CleanRoom.Refinement
