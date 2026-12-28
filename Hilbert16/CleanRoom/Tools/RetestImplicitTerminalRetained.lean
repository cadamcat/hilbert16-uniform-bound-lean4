import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ChildIndex
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.RawTaylorCoefficientTails.RawTaylorCoefficientTail
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestImplicitOldRules
import Hilbert16.CleanRoom.Tools.RetestImplicitTerminalRules
import Hilbert16.CleanRoom.Tools.RetestTerminalEquationCompare
import Hilbert16.CleanRoom.Tools.RetestTerminalRawCompare
import Hilbert16.CleanRoom.Tools.RetestTerminalRawFormula
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained final band of the actual independent tail library -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {q : ℕ} {u : Space q}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {TU TW : Type}
  {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
  {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}

/-- The selected original final raw Taylor coefficients have the same
ordinary germ under independent coordinate retention. -/
theorem terminalRawCoefficient_compare
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    {s : Fin (E.m+1)} {s' : Fin (D.m+1)}
    {U : LaterTailAtlas TU E.F (E.n+q) (Fin.append E.b u) s}
    {V : LaterTailAtlas TW D.F (D.n+q) (Fin.append D.b u) s'}
    (arrays : p.IndependentArrays π base U.tree V.tree)
    (j : Fin E.m) (oldLast : owningTailStart j = Fin.last E.m)
    (newLast : owningTailStart (p.node j) = Fin.last D.m)
    (oldStart : s = j.castSucc) (newStart : s' = (p.node j).castSucc) (a : ℝ)
    (old : RawTaylorCoefficientTail SU U j 0 a) (new : RawTaylorCoefficientTail SW V (p.node j) 0 a)
    (tailsU : AmbientCoefficientTails SU) (tailsW : AmbientCoefficientTails SW)
    (requestU : PacketRequest E.m (E.n+q) E.k (Fin.append E.b u))
    (requestW : PacketRequest D.m (D.n+q) D.k (Fin.append D.b u)) (sign : Bool) :
    (new.atlas.tree.array sign).coeff 0 = ComplexOrdinaryGerm.pullback π (π.analyticAt _) base
      ((old.atlas.tree.array sign).coeff 0) := by
  apply Subtype.ext
  change ((new.atlas.tree.array sign).coeff 0).val = ((old.atlas.tree.array sign).coeff 0).val.compTendsto π
    (base ▸ π.continuous.continuousAt)
  rw [old.terminal_formula_full U j oldLast a sign tailsU oldStart requestU,
    new.terminal_formula_full V (p.node j) newLast a sign tailsW newStart requestW,Germ.coe_compTendsto]
  apply Germ.coe_eq.mpr
  have cont : Continuous (fun t : Space (D.n+q) => fun l => (t l : ℂ)) :=
    continuous_pi fun l => Complex.continuous_ofReal.comp (continuous_apply l)
  have near := (p.terminalRawFormula_compare π base U V j oldLast newLast sign tailsU tailsW requestU requestW
    select eqs arrays a).comp_tendsto (cont.continuousAt (x := Fin.append D.b u))
  filter_upwards [near] with t ht
  simpa only [Function.comp_apply,p.independentComplexSelector_real π select] using ht

variable {tailsU : AmbientCoefficientTails SU} {tailsW : AmbientCoefficientTails SW}
  {basisU : OldImplicitTailBasis SU} {basisW : OldImplicitTailBasis SW}
  {LU : OldImplicitTailLibrary SU tailsU basisU} {LW : OldImplicitTailLibrary SW tailsW basisW}

/-- The retained local library rule is valid at the final owning bands.
Every coefficient of the selected actual later tails is compared,
including those outside the retained flag insertion image. -/
theorem oldTailRetainedRule_last
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (i : LU.Index) (i' : LW.Index) (pair : p.OldTailPaired LU LW π base i i')
    (j : Fin E.m) (oldStart : LU.start i = j.castSucc) (newStart : LW.start i' = (p.node j).castSucc)
    (oldLast : owningTailStart j = Fin.last E.m) (newLast : owningTailStart (p.node j) = Fin.last D.m)
    (a : ℝ) (requestU : PacketRequest E.m (E.n+q) E.k (Fin.append E.b u))
    (requestW : PacketRequest D.m (D.n+q) D.k (Fin.append D.b u)) :
    p.OldTailArrays LU LW π base (LU.childIndex i j oldStart a) (LW.childIndex i' (p.node j) newStart a) := by
  have validU : IsLaterTailLabel (LU.start i) ⟨j.castSucc,0⟩ := ⟨by rw [oldStart],fun _ _ => rfl⟩
  have validW : IsLaterTailLabel (LW.start i') ⟨(p.node j).castSucc,0⟩ := ⟨by rw [newStart],fun _ _ => rfl⟩
  let KU := LU.coefficient i j 0 validU a
  let KW := LW.coefficient i' (p.node j) 0 validW a
  have treeU : (LU.atlas (LU.childIndex i j oldStart a)).tree = KU.atlas.tree :=
    LaterTailAtlas.tree_of_heq (LU.coefficient_start i j 0 validU a) (LU.coefficient_atlas i j 0 validU a)
  have treeW : (LW.atlas (LW.childIndex i' (p.node j) newStart a)).tree = KW.atlas.tree :=
    LaterTailAtlas.tree_of_heq (LW.coefficient_start i' (p.node j) 0 validW a) (LW.coefficient_atlas i' (p.node j) 0 validW a)
  have zeroRead (sign : Bool) := p.terminalRawCoefficient_compare π base select eqs pair.2 j oldLast newLast oldStart newStart a
    KU KW tailsU tailsW requestU requestW sign
  have oldZero (sign : Bool) (ν : Retest.FlagExponent E.m) (ne : ν ≠ 0) :
      (KU.atlas.tree.array sign).coeff ν = 0 := by
    by_contra hn
    exact ne (KU.atlas.terminal_support (congrArg Fin.val oldLast) sign ν hn)
  have newZero (sign : Bool) (ν : Retest.FlagExponent D.m) (ne : ν ≠ 0) :
      (KW.atlas.tree.array sign).coeff ν = 0 := by
    by_contra hn
    exact ne (KW.atlas.terminal_support (congrArg Fin.val newLast) sign ν hn)
  have raiseZero : raiseExponent p.node 0 = 0 := (raiseExponentAdd p.node).map_zero
  constructor
  · intro sign ν
    rw [treeU,treeW]
    by_cases zero : ν = 0
    · subst ν
      rw [raiseZero]
      exact zeroRead sign
    · have ne : raiseExponent p.node ν ≠ 0 := fun h => zero ((raiseExponent_strictMono p.node).injective (h.trans raiseZero.symm))
      rw [oldZero sign ν zero,newZero sign _ ne,map_zero]
  · intro sign ν outside
    rw [treeW]
    exact newZero sign ν (fun eq => outside ⟨0,raiseZero.trans eq.symm⟩)

#print axioms terminalRawCoefficient_compare
#print axioms oldTailRetainedRule_last

end Hilbert16.CleanRoom.Retention
