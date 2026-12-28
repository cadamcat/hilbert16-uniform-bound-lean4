import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.GraphArrays
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestFormalTailReads
import Hilbert16.CleanRoom.Tools.RetestImplicitGrafts
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestImplicitTerminal
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestPullbackSquare
import Hilbert16.CleanRoom.Tools.RetestPureGraphArray
import Hilbert16.CleanRoom.Tools.RetestPureInsertedRaw
import Hilbert16.CleanRoom.Tools.RetestPureRawCompare
import Hilbert16.CleanRoom.Tools.RetestPureRawTaylorArray
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # Exact retained compatibility of pure formal graph substitution -/

set_option autoImplicit false
set_option quotPrecheck false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.Retest

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (limit : OrdinaryImplicitLimit P)
  (T : PacketTree m (n+q) (Fin.append b u)) (j : Fin m) (sign : Bool)

local notation "child" => (fun (a : ℝ) => (pureGraphArray symbols limit (pureRawTaylorTree symbols T j a) (owningTailStart j)).array sign)

/-- The pure graph graft has the same normalized coefficient formula
at every exponent, including zero outside the erased earlier prefix. -/
theorem pureGraphArray_graft_reset (ν : FlagExponent m) :
    ((pureGraphArray symbols limit T j.castSucc).array sign).coeff ν =
      if ∀ l : Fin m, l.val < j.val → exponentCoordinates m ν l = 0 then
        (child (exponentCoordinates m ν j)).coeff (resetOwningExponent j ν) else 0 := by
  classical
  split_ifs with prefixZero
  · have h := pureGraphArray_graft symbols limit T j sign (exponentCoordinates m ν)
    rw [exponentOfCoordinates_coordinates] at h
    exact h
  · by_contra hn
    apply prefixZero
    exact (pureGraphArray symbols limit T j.castSucc).before sign ν hn

/-- A pure graft supported on the zero child of its owning band
is simply that entire normalized child array. -/
theorem pureGraphArray_graft_zero_child
    (zero : ∀ a ≠ 0, (pureRawTaylorTree symbols T j a).array sign = 0) :
    ((pureGraphArray symbols limit T j.castSucc).array sign).toHahnSeries =
      (child 0).toHahnSeries := by
  apply HahnSeries.ext
  funext ν
  change ((pureGraphArray symbols limit T j.castSucc).array sign).coeff ν = (child 0).coeff ν
  rw [pureGraphArray_graft_reset]
  have earlier (l : Fin m) (hl : l.val < j.val+1) (hn : exponentCoordinates m ν l ≠ 0) :
      (child 0).coeff ν = 0 := by
    by_contra coeff
    exact hn ((pureGraphArray symbols limit (pureRawTaylorTree symbols T j 0)
      (owningTailStart j)).before sign ν coeff l hl)
  split_ifs with prefixZero
  · by_cases eq : exponentCoordinates m ν j = 0
    · have reset : resetOwningExponent j ν = ν := by
        unfold resetOwningExponent
        rw [← eq,Function.update_eq_self,exponentOfCoordinates_coordinates]
      rw [eq,reset]
    · have childZero := (pureGraphArray symbols limit (pureRawTaylorTree symbols T j (exponentCoordinates m ν j))
        (owningTailStart j)).zero sign (zero _ eq)
      change ((pureGraphArray symbols limit (pureRawTaylorTree symbols T j (exponentCoordinates m ν j))
        (owningTailStart j)).array sign).coeff (resetOwningExponent j ν) = _
      rw [childZero,earlier j (by omega) eq]
      rfl
  · push_neg at prefixZero
    obtain ⟨l,hl,hn⟩ := prefixZero
    exact (earlier l (by omega) hn).symm

/-- The complete terminal pure array is a single ordinary coefficient. -/
theorem pureGraphArray_terminal_series :
    ((pureGraphArray symbols limit T (Fin.last m)).array sign).toHahnSeries =
      HahnSeries.single 0 (limit.pullback ((T.array sign).coeff 0)) := by
  rw [pureGraphArray_terminal]
  apply HahnSeries.ext
  funext ν
  rw [HahnSeries.coeff_single]
  change (Hilbert16.Retest.CoefficientArray.constantHom m _ (limit.pullback ((T.array sign).coeff 0))).coeff ν = _
  rw [Hilbert16.Retest.CoefficientArray.coeff_constantHom]
  split_ifs <;> rfl

#print axioms pureGraphArray_graft_reset
#print axioms pureGraphArray_graft_zero_child
#print axioms pureGraphArray_terminal_series

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.Retention
open Set Filter Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {q : ℕ} {u : Space q}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {TU TW : Type}
  {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
  {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}
  (symbolsU : OwningDerivativeSymbols SU.context) (symbolsW : OwningDerivativeSymbols SW.context)
  (limitU : OrdinaryImplicitLimit PU) (limitW : OrdinaryImplicitLimit PW)

set_option maxHeartbeats 6000000 in
/-- Induction over the owning depths compares both entire pure graph
arrays. At a retained band the finite independent Taylor coefficients
commute with refinement. A fresh band only has its zero child.
The final ordinary pullback commutes by the ordinary graph square. -/
theorem pureGraphArray_compare
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (symbols : p.IndependentOwningSymbols π base symbolsU symbolsW)
    (commute : π ∘ limitW.realInput =ᶠ[𝓝 D.b] limitU.realInput ∘ coordinateSelector (𝕜 := ℝ) p.ordinary)
    (U : PacketTree E.m (E.n+q) (Fin.append E.b u)) (V : PacketTree D.m (D.n+q) (Fin.append D.b u))
    (startU : Fin (E.m+1)) (startV : Fin (D.m+1))
    (aligned : ∀ l : Fin E.m, l.val < startU.val ↔ (p.node l).val < startV.val)
    (before : ∀ sign ν, (U.array sign).coeff ν ≠ 0 → ∀ l : Fin E.m, l.val < startU.val → exponentCoordinates E.m ν l = 0)
    (arrays : p.IndependentArrays π base U V) (sign : Bool) :
    ((pureGraphArray symbolsW limitW V startV).array sign).toHahnSeries =
      p.reindexSeries ((pureGraphArray symbolsU limitU U startU).array sign).toHahnSeries := by
  induction h : D.m-startV.val using Nat.strong_induction_on generalizing U V startU startV with
  | _ d ih =>
    by_cases last : startV = Fin.last D.m
    · have oldLast : startU = Fin.last E.m := by
        apply Fin.ext
        change startU.val = E.m
        have le := startU.isLt
        by_contra hn
        let j : Fin E.m := ⟨startU.val,by omega⟩
        have h := (aligned j).mpr (by rw [last]; exact (p.node j).isLt)
        exact (Nat.lt_irrefl _) h
      rw [oldLast,last,pureGraphArray_terminal_series,pureGraphArray_terminal_series,p.reindexSeries_single,
        show raiseExponent p.node 0 = 0 from (raiseExponentAdd p.node).map_zero]
      have read := arrays.1 sign 0
      rw [show raiseExponent p.node 0 = 0 from (raiseExponentAdd p.node).map_zero] at read
      rw [read]
      congr 1
      exact ComplexOrdinaryGerm.pullback_square π limitW.realInput limitU.realInput
        (coordinateSelector (𝕜 := ℝ) p.ordinary) (π.analyticAt _) limitW.real_analytic limitU.real_analytic
        ((coordinateSelector (𝕜 := ℝ) p.ordinary).analyticAt _) base limitW.real_base limitU.real_base
        (funext p.base) commute _
    · have lt : startV.val < D.m := by
        have le := startV.isLt
        by_contra hn
        apply last
        apply Fin.ext
        change startV.val = D.m
        omega
      let j : Fin D.m := ⟨startV.val,lt⟩
      have start : startV = j.castSucc := Fin.ext rfl
      have smaller : D.m-(owningTailStart j).val < d := by
        rw [← h,start]
        change D.m-(j.val+1) < D.m-j.val
        omega
      by_cases kept : j ∈ range p.node
      · obtain ⟨l,hl⟩ := kept
        have newStart : startV = (p.node l).castSucc := by rw [hl]; exact start
        have oldStart : startU = l.castSucc := by
          apply Fin.ext
          change startU.val = l.val
          have notLt : ¬ l.val < startU.val := by
            rw [aligned l,newStart]
            exact Nat.lt_irrefl _
          have le : l.val ≤ startU.val := by
            by_contra hn
            let r : Fin E.m := ⟨startU.val,by omega⟩
            have before : r < l := by change startU.val < l.val; omega
            have contra := (aligned r).mpr (by rw [newStart]; exact p.node.strictMono before)
            exact (Nat.lt_irrefl _) contra
          omega
        rw [oldStart,newStart]
        apply p.graftedResetSeries_of_children l _ _
          (fun a => (pureGraphArray symbolsU limitU (pureRawTaylorTree symbolsU U l a) (owningTailStart l)).array sign)
          (fun a => (pureGraphArray symbolsW limitW (pureRawTaylorTree symbolsW V (p.node l) a) (owningTailStart (p.node l))).array sign)
        · exact pureGraphArray_graft_reset symbolsU limitU U l sign
        · exact pureGraphArray_graft_reset symbolsW limitW V (p.node l) sign
        · intro a
          have pair : p.IndependentArrays π base (pureRawTaylorTree symbolsU U l a)
              (pureRawTaylorTree symbolsW V (p.node l) a) := by
            apply (p.independentArrays_iff_series π base _ _).mpr
            intro sign
            exact p.pureRawTaylorArray_compare π base U V l sign symbolsU symbolsW select eqs arrays symbols a
          have smaller' : D.m-(owningTailStart (p.node l)).val < d := by simpa only [hl] using smaller
          refine ih _ smaller' _ _ _ _ ?_ ?_ pair rfl
          · intro r
            change r.val < l.val+1 ↔ (p.node r).val < (p.node l).val+1
            rw [Nat.lt_succ_iff,Nat.lt_succ_iff]
            exact p.node.le_iff_le.symm
          · intro sg ν hn r hr
            exact (zeroBeforeArray_iff _ _).mp (pureRawTaylorArray_zeroBefore symbolsU U l sg a) ν hn r hr
      · have zerobefore (sg : Bool) (ν : FlagExponent E.m) (hn : (U.array sg).coeff ν ≠ 0)
            (l : Fin E.m) (earlier : (p.node l).val < j.val) : exponentCoordinates E.m ν l = 0 := by
          apply before sg ν hn l
          apply (aligned l).mpr
          rw [start]
          exact earlier
        have pair := p.pureRawTaylorArray_inserted_zero π base symbolsW U V eqs arrays j kept zerobefore
        rw [start,pureGraphArray_graft_zero_child symbolsW limitW V j sign
          (fun a ne => p.pureRawTaylorArray_inserted_nonzero π base symbolsW U V eqs arrays j kept a ne sign)]
        refine ih _ smaller U _ startU _ ?_ before pair rfl
        · intro l
          rw [aligned l,start]
          have ne : (p.node l).val ≠ j.val := fun eq => kept ⟨l,Fin.ext eq⟩
          change (p.node l).val < j.val ↔ (p.node l).val < j.val+1
          omega

#print axioms pureGraphArray_compare

end Hilbert16.CleanRoom.Retention
