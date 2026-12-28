import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ChildIndex
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ChildIndexStart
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
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestImplicitActualRules
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestImplicitOldRules
import Hilbert16.CleanRoom.Tools.RetestTerminalIdentityTaylor
import Hilbert16.CleanRoom.Tools.RetestTerminalZeroTaylor
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The independent-input coefficient rules at a final owning band -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}

/-- The selected original library's final child preserves a zero parent
array, with every unknown derivative and actual correction retained. -/
theorem OldImplicitTailLibrary.terminal_child_zero (L : OldImplicitTailLibrary S tails basis)
    (i : L.Index) (j : Fin m) (start : L.start i = j.castSucc) (last : owningTailStart j = Fin.last m)
    (a : ℝ) (request : PacketRequest m (n+q) k (Fin.append b u)) (zero : L.Zero i) :
    L.Zero (L.childIndex i j start a) := by
  have valid : IsLaterTailLabel (L.start i) ⟨j.castSucc,0⟩ := ⟨by rw [start],fun _ _ => rfl⟩
  let K := L.coefficient i j 0 valid a
  have tree : (L.atlas (L.childIndex i j start a)).tree = K.atlas.tree :=
    LaterTailAtlas.tree_of_heq (L.coefficient_start i j 0 valid a) (L.coefficient_atlas i j 0 valid a)
  intro sign ν
  rw [tree]
  exact K.terminal_zero_of_parent_zero last start request sign (zero sign) ν

/-- At the final band with no positive equation tensors, the actual
selected coefficient tail is exactly the original ordinary child. -/
theorem OldImplicitTailLibrary.terminal_child_identity (L : OldImplicitTailLibrary S tails basis)
    (i : L.Index) (j : Fin m) (start : L.start i = j.castSucc) (last : owningTailStart j = Fin.last m)
    (a : ℝ) (request : PacketRequest m (n+q) k (Fin.append b u)) (sign : Bool)
    (zero : ∀ v ∈ fullOwningSeedValues P sign j, ∀ i,
      ((P.equation i).tree.array sign).coeff (exponentOfCoordinates m
        ((PacketLabel.child j 0 v).terminalExponent last)) = 0) :
    ((L.atlas (L.childIndex i j start a)).tree.array sign).coeff 0 =
      ((L.atlas i).tree.array sign).coeff (exponentOfCoordinates m (Function.update 0 j a)) := by
  have valid : IsLaterTailLabel (L.start i) ⟨j.castSucc,0⟩ := ⟨by rw [start],fun _ _ => rfl⟩
  let K := L.coefficient i j 0 valid a
  have tree : (L.atlas (L.childIndex i j start a)).tree = K.atlas.tree :=
    LaterTailAtlas.tree_of_heq (L.coefficient_start i j 0 valid a) (L.coefficient_atlas i j 0 valid a)
  rw [tree,← terminalExponent_zeroPrefix last]
  exact K.terminal_identity_of_zeroSeeds last start request sign zero

#print axioms OldImplicitTailLibrary.terminal_child_zero
#print axioms OldImplicitTailLibrary.terminal_child_identity

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.Retention
open Set Filter Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D)
  {TU TW : Type} {q : ℕ} {u : Space q}
  {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u}
  {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
  {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}
  {tailsU : AmbientCoefficientTails SU} {tailsW : AmbientCoefficientTails SW}
  {basisU : OldImplicitTailBasis SU} {basisW : OldImplicitTailBasis SW}
  {LU : OldImplicitTailLibrary SU tailsU basisU} {LW : OldImplicitTailLibrary SW tailsW basisW}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)

/-- A nonzero exponent supported at an unused node is outside the
retained flag insertion image. -/
theorem updateZero_outside (j : Fin D.m) (fresh : j ∉ range p.node) (a : ℝ) (nonzero : a ≠ 0) :
    exponentOfCoordinates D.m (Function.update 0 j a) ∉ range (raiseExponent p.node) := by
  rintro ⟨ν,read⟩
  have h := congrArg (fun e => exponentCoordinates D.m e j) read
  rw [raiseExponent,exponentCoordinates_ofCoordinates,exponentCoordinates_ofCoordinates,
    extendScaleCoefficient_new _ _ _ fresh,Function.update_self] at h
  exact nonzero h.symm

/-- The actual independent arrays obey the inserted-band rule when the
inserted band is last. All syntactic positive equation children have
zero terminal germ, so their finite corrections vanish. -/
theorem oldTailInsertedRule_last
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (i : LU.Index) (i' : LW.Index) (pair : p.OldTailPaired LU LW π base i i')
    (j : Fin D.m) (fresh : j ∉ range p.node) (start : LW.start i' = j.castSucc)
    (last : owningTailStart j = Fin.last D.m) (request : PacketRequest D.m (D.n+q) D.k (Fin.append D.b u)) :
    p.OldTailArrays LU LW π base i (LW.childIndex i' j start 0) ∧
      ∀ a ≠ 0, LW.Zero (LW.childIndex i' j start a) := by
  have equationZero (sign : Bool) (v : ℝ) (hv : v ∈ fullOwningSeedValues PW sign j) (l : Fin q) :
      ((PW.equation l).tree.array sign).coeff (exponentOfCoordinates D.m
        ((PacketLabel.child j 0 v).terminalExponent last)) = 0 := by
    rw [terminalExponent_zeroPrefix last]
    exact (eqs l).2 sign _ (p.updateZero_outside j fresh v hv.1.ne')
  have zeroChild sign : ((LW.atlas (LW.childIndex i' j start 0)).tree.array sign).coeff 0 =
      ((LW.atlas i').tree.array sign).coeff 0 := by
    rw [LW.terminal_child_identity i' j start last 0 request sign (equationZero sign)]
    simp [exponentOfCoordinates_zero]
  have oldLast : (LU.start i).val = E.m := by
    have bound := (LU.start i).isLt
    have size := congrArg Fin.val last
    change j.val+1 = D.m at size
    by_contra hn
    let l : Fin E.m := ⟨(LU.start i).val,by omega⟩
    have ne : (p.node l).val ≠ j.val := fun eq => fresh ⟨l,Fin.ext eq⟩
    have before : (p.node l).val < j.val := by have h := (p.node l).isLt; omega
    have h := (pair.1 l).mpr (by rw [start]; exact before)
    exact (Nat.lt_irrefl _) h
  have newLast (a : ℝ) : (LW.start (LW.childIndex i' j start a)).val = D.m := by
    rw [LW.childIndex_start,last]
    rfl
  have newZero (a : ℝ) (ν : Retest.FlagExponent D.m) (nonzero : ν ≠ 0) (sign : Bool) :
      ((LW.atlas (LW.childIndex i' j start a)).tree.array sign).coeff ν = 0 := by
    by_contra hn
    exact nonzero ((LW.atlas (LW.childIndex i' j start a)).terminal_support (newLast a) sign ν hn)
  have raiseZero : raiseExponent p.node 0 = 0 := (raiseExponentAdd p.node).map_zero
  constructor
  · constructor
    · intro sign ν
      by_cases eq : ν = 0
      · subst ν
        rw [raiseZero,zeroChild]
        simpa only [raiseZero] using pair.2.1 sign 0
      · have oldZero : ((LU.atlas i).tree.array sign).coeff ν = 0 := by
          by_contra hn
          exact eq ((LU.atlas i).terminal_support oldLast sign ν hn)
        have ne : raiseExponent p.node ν ≠ 0 := fun h => eq ((raiseExponent_strictMono p.node).injective (h.trans raiseZero.symm))
        rw [newZero 0 _ ne sign,oldZero,map_zero]
    · intro sign ν out
      exact newZero 0 ν (fun eq => out ⟨0,raiseZero.trans eq.symm⟩) sign
  · intro a nonzero sign ν
    by_cases eq : ν = 0
    · subst ν
      rw [LW.terminal_child_identity i' j start last a request sign (equationZero sign)]
      exact pair.2.2 sign _ (p.updateZero_outside j fresh a nonzero)
    · exact newZero a ν eq sign

#print axioms oldTailInsertedRule_last

end Hilbert16.CleanRoom.Retention
