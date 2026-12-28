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
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.RetestStoredSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestImplicitGrafts
import Hilbert16.CleanRoom.Tools.RetestImplicitTerminal
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Finite induction through retained and inserted implicit tail bands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {G : LiftedImplicitGraph S R B} {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
  {L : OldImplicitTailLibrary S tails basis}

/-- A band whose every nonzero extracted coefficient vanishes is
transparent to the actual grafted formal array. -/
theorem ImplicitTailAtlases.graft_zero_child (A : ImplicitTailAtlases L G) (i : L.Index)
    (j : Fin m) (start : L.start i = j.castSucc) (sign : Bool)
    (zero : ∀ a ≠ 0, ∀ ν, ((A.atlas (L.childIndex i j start a)).tree.array sign).coeff ν = 0) :
    ((A.atlas i).tree.array sign).toHahnSeries =
      ((A.atlas (L.childIndex i j start 0)).tree.array sign).toHahnSeries := by
  classical
  apply HahnSeries.ext
  funext ν
  change ((A.atlas i).tree.array sign).coeff ν =
    ((A.atlas (L.childIndex i j start 0)).tree.array sign).coeff ν
  rw [A.graft_reset i j start sign ν]
  have earlier : ∀ l : Fin m, l.val < j.val+1 → exponentCoordinates m ν l ≠ 0 →
      ((A.atlas (L.childIndex i j start 0)).tree.array sign).coeff ν = 0 := by
    intro l hl hn
    by_contra coeff
    apply hn
    apply (A.atlas (L.childIndex i j start 0)).earlier_zero sign ν coeff l
    rw [L.childIndex_start]
    exact hl
  split_ifs with prefixZero
  · by_cases eq : exponentCoordinates m ν j = 0
    · have reset : resetOwningExponent j ν = ν := by
        unfold resetOwningExponent
        have same : Function.update (exponentCoordinates m ν) j 0 = exponentCoordinates m ν := by
          funext l
          by_cases h : l = j <;> simp [h,eq]
        rw [same,exponentOfCoordinates_coordinates]
      rw [eq,reset]
    · rw [zero _ eq,earlier j (by omega) eq]
  · push_neg at prefixZero
    obtain ⟨l,hl,hn⟩ := prefixZero
    exact (earlier l (by omega) hn).symm

#print axioms ImplicitTailAtlases.graft_zero_child

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.Retention
open Set Filter Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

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
  {LU : OldImplicitTailLibrary SU tailsU basisU} {LW : OldImplicitTailLibrary SW tailsW basisW}
  (old : ImplicitTailAtlases LU GU) (new : ImplicitTailAtlases LW GW)

/-- A matched pair of actual tail expressions can finish at the two
ordinary levels, extract one retained band on both sides, or pass through
an inserted zero band. The relation specifies the actual old-tail recipes. -/
inductive ImplicitTailRule (paired : LU.Index → LW.Index → Prop)
    (i : LU.Index) (i' : LW.Index) : Prop
  | terminal (oldLast : LU.start i = Fin.last E.m) (newLast : LW.start i' = Fin.last D.m)
      (germs : ∀ sign, ((new.atlas i').tree.array sign).coeff 0 =
        p.coefficientPullback (((old.atlas i).tree.array sign).coeff 0))
  | retained (j : Fin E.m) (oldStart : LU.start i = j.castSucc)
      (newStart : LW.start i' = (p.node j).castSucc)
      (children : ∀ a : ℝ, paired (LU.childIndex i j oldStart a)
        (LW.childIndex i' (p.node j) newStart a))
  | inserted (j : Fin D.m) (fresh : j ∉ range p.node) (newStart : LW.start i' = j.castSucc)
      (child : paired i (LW.childIndex i' j newStart 0))
      (zero : ∀ sign a, a ≠ 0 → ∀ ν,
        ((new.atlas (LW.childIndex i' j newStart a)).tree.array sign).coeff ν = 0)

/-- The complete actual implicit output arrays agree once the finite
old-tail recipes have these local rules. Induction is on the number of
unextracted new bands, not on the support of an infinite Hahn series. -/
theorem implicitTailSeries_of_rules (paired : LU.Index → LW.Index → Prop)
    (rules : ∀ i i', paired i i' → ImplicitTailRule p old new paired i i') :
    ∀ i i', paired i i' → ∀ sign,
      ((new.atlas i').tree.array sign).toHahnSeries =
        p.reindexSeries ((old.atlas i).tree.array sign).toHahnSeries := by
  intro i i'
  induction h : D.m-(LW.start i').val using Nat.strong_induction_on generalizing i i' with
  | _ d ih =>
    intro pair sign
    cases rules i i' pair with
    | terminal oldLast newLast germs =>
      rw [(new.atlas i').terminal_series (congrArg Fin.val newLast) sign,
        (old.atlas i).terminal_series (congrArg Fin.val oldLast) sign,p.reindexSeries_single,
        show raiseExponent p.node 0 = 0 from (raiseExponentAdd p.node).map_zero,germs]
    | retained j so sn children =>
      apply p.graftedResetSeries_of_children j _ _
        (fun a => (old.atlas (LU.childIndex i j so a)).tree.array sign)
        (fun a => (new.atlas (LW.childIndex i' (p.node j) sn a)).tree.array sign)
      · exact old.graft_reset i j so sign
      · exact new.graft_reset i' (p.node j) sn sign
      · intro a
        let l := LW.childIndex i' (p.node j) sn a
        have childStart : (LW.start l).val = (p.node j).val+1 := by
          rw [LW.childIndex_start]
          rfl
        have smaller : D.m-(LW.start l).val < d := by
          rw [childStart,← h,sn]
          have := (p.node j).isLt
          change D.m-((p.node j).val+1) < D.m-(p.node j).val
          omega
        exact ih (D.m-(LW.start l).val) smaller (LU.childIndex i j so a) l rfl (children a) sign
    | inserted j fresh sn child zero =>
      rw [new.graft_zero_child i' j sn sign (zero sign)]
      let l := LW.childIndex i' j sn 0
      have childStart : (LW.start l).val = j.val+1 := by
        rw [LW.childIndex_start]
        rfl
      have smaller : D.m-(LW.start l).val < d := by
        rw [childStart,← h,sn]
        have := j.isLt
        change D.m-(j.val+1) < D.m-j.val
        omega
      exact ih (D.m-(LW.start l).val) smaller i l rfl child sign

/-- The selected graph's scalar slot has precisely the array of its
actual basis entry. The finite tail induction supplies both terminal
germ clauses required by the retained slot. -/
theorem arrays_of_implicitTailRules (slot : Fin (E.d+1))
    (i : LU.Index) (i' : LW.Index)
    (oldTree : (E.slots slot).core.tree = (old.atlas i).tree)
    (newTree : (D.slots (p.slot slot)).core.tree = (new.atlas i').tree)
    (paired : LU.Index → LW.Index → Prop) (matchEntry : paired i i')
    (rules : ∀ i i', paired i i' → ImplicitTailRule p old new paired i i') : p.arrays slot := by
  apply p.arrays_of_reindexSeries
  intro sign
  rw [oldTree,newTree]
  exact p.implicitTailSeries_of_rules old new paired rules i i' matchEntry sign

#print axioms implicitTailSeries_of_rules
#print axioms arrays_of_implicitTailRules

end Hilbert16.CleanRoom.Retention
