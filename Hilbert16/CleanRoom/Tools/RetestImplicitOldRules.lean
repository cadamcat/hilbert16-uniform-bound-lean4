import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ChildIndex
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ChildIndexStart
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestImplicitGrafts
import Hilbert16.CleanRoom.Tools.RetestImplicitSelected
import Hilbert16.CleanRoom.Tools.RetestImplicitTailInduction
import Hilbert16.CleanRoom.Tools.RetestImplicitTerminal
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Independent-input coefficient rules before graph substitution -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {G : LiftedImplicitGraph S R B} {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
  {L : OldImplicitTailLibrary S tails basis}

/-- The signed arrays of an independent-input library entry are zero. -/
def OldImplicitTailLibrary.Zero (L : OldImplicitTailLibrary S tails basis) (i : L.Index) : Prop :=
  ∀ sign ν, ((L.atlas i).tree.array sign).coeff ν = 0

/-- The finite coefficient construction on independent inputs preserves
a zero tail. This is a local rule on the original library entries. -/
def OldImplicitTailLibrary.ZeroRule (L : OldImplicitTailLibrary S tails basis) : Prop :=
  ∀ i j (start : L.start i = j.castSucc) a, L.Zero i → L.Zero (L.childIndex i j start a)

/-- If the finite independent-input coefficient rule preserves zero,
the selected actual graph substitution preserves all zero tails. -/
theorem ImplicitTailAtlases.zero_of_old_rule (A : ImplicitTailAtlases L G) (rule : L.ZeroRule) :
    ∀ i, L.Zero i → ∀ sign ν, ((A.atlas i).tree.array sign).coeff ν = 0 := by
  intro i
  induction h : m-(L.start i).val using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    intro zero sign ν
    by_cases last : L.start i = Fin.last m
    · by_cases eq : ν = 0
      · subst ν
        rw [A.terminal_coefficient i last sign,zero sign 0,OrdinaryImplicitLimit.pullback_zero]
      · by_contra hn
        exact eq ((A.atlas i).terminal_support (congrArg Fin.val last) sign ν hn)
    · have lt : (L.start i).val < m := by
        have le := (L.start i).isLt
        by_contra hn
        apply last
        apply Fin.ext
        change (L.start i).val = m
        omega
      let j : Fin m := ⟨(L.start i).val,lt⟩
      have start : L.start i = j.castSucc := Fin.ext rfl
      rw [A.graft_reset i j start sign ν]
      split_ifs with prefixZero
      · let child := L.childIndex i j start (exponentCoordinates m ν j)
        have read : (L.start child).val = j.val+1 := by rw [L.childIndex_start]; rfl
        have smaller : m-(L.start child).val < d := by
          rw [read,← h]
          change m-((L.start i).val+1) < m-(L.start i).val
          omega
        exact ih (m-(L.start child).val) smaller child rfl (rule i j start _ zero) sign _
      · rfl

#print axioms ImplicitTailAtlases.zero_of_old_rule

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.Retention
open Set Filter Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D)
  {TU TW : Type} {q : ℕ} {u : Space q}
  {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u}
  {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
  {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}
  {RU : PacketRealImplicitRoom SU} {RW : PacketRealImplicitRoom SW}
  {BU : RealOrdinaryBranch RU.problem} {BW : RealOrdinaryBranch RW.problem}
  {GU : LiftedImplicitGraph SU RU BU} {GW : LiftedImplicitGraph SW RW BW}
  {tailsU : AmbientCoefficientTails SU} {tailsW : AmbientCoefficientTails SW}
  {basisU : OldImplicitTailBasis SU} {basisW : OldImplicitTailBasis SW}
  (LU : OldImplicitTailLibrary SU tailsU basisU) (LW : OldImplicitTailLibrary SW tailsW basisW)
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)

/-- Exact ordinary pullback and zero insertion of two original library
arrays, while the unknown variables are still independent inputs. -/
def OldTailArrays (i : LU.Index) (i' : LW.Index) : Prop :=
  (∀ sign ν, ((LW.atlas i').tree.array sign).coeff (raiseExponent p.node ν) =
    ComplexOrdinaryGerm.pullback π (π.analyticAt _) base (((LU.atlas i).tree.array sign).coeff ν)) ∧
  ∀ sign ν, ν ∉ range (raiseExponent p.node) → ((LW.atlas i').tree.array sign).coeff ν = 0

/-- Already extracted prefixes contain exactly the same retained bands. -/
def OldTailAligned (i : LU.Index) (i' : LW.Index) : Prop :=
  ∀ j : Fin E.m, j.val < (LU.start i).val ↔ (p.node j).val < (LW.start i').val

/-- The two original finite tail expressions have aligned prefixes and
retained signed coefficient arrays. -/
def OldTailPaired (i : LU.Index) (i' : LW.Index) : Prop :=
  p.OldTailAligned LU LW i i' ∧ p.OldTailArrays LU LW π base i i'

/-- The finite raw coefficient formulas preserve the independent arrays
when the two owning bands are retained. -/
def OldTailRetainedRule : Prop :=
  ∀ i i', p.OldTailPaired LU LW π base i i' → ∀ (j : Fin E.m)
    (oldStart : LU.start i = j.castSucc) (newStart : LW.start i' = (p.node j).castSucc) a,
    p.OldTailArrays LU LW π base (LU.childIndex i j oldStart a) (LW.childIndex i' (p.node j) newStart a)

/-- An unused inserted band leaves the original zero child intact and
has zero independent-input coefficient tails at every nonzero exponent. -/
def OldTailInsertedRule : Prop :=
  ∀ i i', p.OldTailPaired LU LW π base i i' → ∀ (j : Fin D.m), j ∉ range p.node →
    ∀ (newStart : LW.start i' = j.castSucc),
    p.OldTailArrays LU LW π base i (LW.childIndex i' j newStart 0) ∧
    ∀ a ≠ 0, LW.Zero (LW.childIndex i' j newStart a)

/-- These independent-input coefficient rules supply all the local
rules of the actual selected implicit tail grafts. The only other
input is the comparison of the two analytic limiting graphs. -/
theorem implicitTailRule_of_old_rules (old : ImplicitTailAtlases LU GU) (new : ImplicitTailAtlases LW GW)
    (commute : π ∘ GW.ordinary.realInput =ᶠ[𝓝 D.b]
      GU.ordinary.realInput ∘ coordinateSelector (𝕜 := ℝ) p.ordinary)
    (retained : p.OldTailRetainedRule LU LW π base) (inserted : p.OldTailInsertedRule LU LW π base)
    (zero : LW.ZeroRule) : ∀ i i', p.OldTailPaired LU LW π base i i' →
    p.ImplicitTailRule old new (p.OldTailPaired LU LW π base) i i' := by
  intro i i' pair
  have aligned := pair.1
  by_cases last : LW.start i' = Fin.last D.m
  · have oldLast : LU.start i = Fin.last E.m := by
      apply Fin.ext
      change (LU.start i).val = E.m
      have le := (LU.start i).isLt
      by_contra hn
      let j : Fin E.m := ⟨(LU.start i).val,by omega⟩
      have h := (aligned j).mpr (by rw [last]; exact (p.node j).isLt)
      exact (Nat.lt_irrefl _) h
    apply ImplicitTailRule.terminal oldLast last
    intro sign
    have read := pair.2.1 sign 0
    rw [show raiseExponent p.node 0 = 0 from (raiseExponentAdd p.node).map_zero] at read
    exact ImplicitTailAtlases.terminal_coefficient_compare old new i i' oldLast last π base
      (coordinateSelector (𝕜 := ℝ) p.ordinary) (funext p.base) commute sign read
  · have lt : (LW.start i').val < D.m := by
      have le := (LW.start i').isLt
      by_contra hn
      apply last
      apply Fin.ext
      change (LW.start i').val = D.m
      omega
    let j : Fin D.m := ⟨(LW.start i').val,lt⟩
    have start : LW.start i' = j.castSucc := Fin.ext rfl
    by_cases kept : j ∈ range p.node
    · obtain ⟨l,hl⟩ := kept
      have newStart : LW.start i' = (p.node l).castSucc := by rw [hl]; exact start
      have oldStart : LU.start i = l.castSucc := by
        apply Fin.ext
        change (LU.start i).val = l.val
        have notLt : ¬ l.val < (LU.start i).val := by
          rw [aligned l,newStart]
          exact Nat.lt_irrefl _
        have le : l.val ≤ (LU.start i).val := by
          by_contra hn
          let r : Fin E.m := ⟨(LU.start i).val,by omega⟩
          have before : r < l := by change (LU.start i).val < l.val; omega
          have contradiction := (aligned r).mpr (by rw [newStart]; exact p.node.strictMono before)
          exact (Nat.lt_irrefl _) contradiction
        omega
      apply ImplicitTailRule.retained l oldStart newStart
      intro a
      refine ⟨?_,retained i i' pair l oldStart newStart a⟩
      intro r
      rw [LU.childIndex_start,LW.childIndex_start]
      change r.val < l.val+1 ↔ (p.node r).val < (p.node l).val+1
      rw [Nat.lt_succ_iff,Nat.lt_succ_iff]
      exact p.node.le_iff_le.symm
    · have step := inserted i i' pair j kept start
      apply ImplicitTailRule.inserted j kept start
      · refine ⟨?_,step.1⟩
        intro r
        rw [LW.childIndex_start]
        change r.val < (LU.start i).val ↔ (p.node r).val < j.val+1
        rw [aligned r,start]
        have ne : (p.node r).val ≠ j.val := fun eq => kept ⟨r,Fin.ext eq⟩
        change (p.node r).val < j.val ↔ (p.node r).val < j.val+1
        omega
      · intro sign a ne ν
        exact new.zero_of_old_rule zero _ (step.2 a ne) sign ν

#print axioms implicitTailRule_of_old_rules

end Hilbert16.CleanRoom.Retention
