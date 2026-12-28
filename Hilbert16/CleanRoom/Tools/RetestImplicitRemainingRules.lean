import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ChildIndex
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestImplicitActualRules
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestImplicitOldRules
import Hilbert16.CleanRoom.Tools.RetestImplicitTerminalRetained
import Hilbert16.CleanRoom.Tools.RetestImplicitTerminalRules
import Hilbert16.CleanRoom.Tools.RetestImplicitZeroSlices
import Hilbert16.EliminationCharts.FinitePacketRequestProof
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The nonterminal independent coefficient obligations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}

/-- The nonnegative zero-child receipt also preserves a zero parent at
any owning depth. -/
theorem OldImplicitTailLibrary.zero_child_zero_nonnegative (L : OldImplicitTailLibrary S tails basis)
    (i : L.Index) (j : Fin m) (start : L.start i = j.castSucc)
    (nonnegative : ∀ sign a, a ∈ (L.atlas i).tree.children sign j 0 → 0 ≤ a) (zero : L.Zero i) :
    L.Zero (L.childIndex i j start 0) := by
  intro sign ν
  have read := congrArg (fun X : HahnSeries (Retest.FlagExponent m) (ComplexOrdinaryGerm (Fin.append b u)) =>
    X.coeff ν) (L.zero_child_slice i j start sign (nonnegative sign))
  rw [owningSlice_coeff] at read
  change ((L.atlas (L.childIndex i j start 0)).tree.array sign).coeff ν = _ at read
  rw [read]
  split_ifs
  · exact zero sign _
  · rfl

#print axioms OldImplicitTailLibrary.zero_child_zero_nonnegative

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom
open Set Filter Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}

/-- The remaining coefficient comparisons concern nonterminal owning
bands, excluding exact nonnegative zero-exponent extractions. -/
def RetainedImplicitNonterminalRules (source : RootCertificate P B) : Prop :=
  ∀ {E D : Endpoint source} (p : Retention E D) {TU TW : Type} {q : ℕ} {u : Space q}
    {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
    {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}
    (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u),
    (∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x) →
    (∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree) →
    ∀ {tailsU : AmbientCoefficientTails SU} {tailsW : AmbientCoefficientTails SW}
      {basisU : OldImplicitTailBasis SU} {basisW : OldImplicitTailBasis SW}
      (LU : OldImplicitTailLibrary SU tailsU basisU) (LW : OldImplicitTailLibrary SW tailsW basisW),
      (∀ i i', p.OldTailPaired LU LW π base i i' → ∀ (j : Fin E.m)
        (oldStart : LU.start i = j.castSucc) (newStart : LW.start i' = (p.node j).castSucc) a,
        owningTailStart (p.node j) ≠ Fin.last D.m →
        ¬ (a = 0 ∧ (∀ sign v, v ∈ (LU.atlas i).tree.children sign j 0 → 0 ≤ v) ∧
          (∀ sign v, v ∈ (LW.atlas i').tree.children sign (p.node j) 0 → 0 ≤ v)) →
        p.OldTailArrays LU LW π base (LU.childIndex i j oldStart a) (LW.childIndex i' (p.node j) newStart a)) ∧
      (∀ i i', p.OldTailPaired LU LW π base i i' → ∀ j : Fin D.m, j ∉ range p.node →
        ∀ start : LW.start i' = j.castSucc, owningTailStart j ≠ Fin.last D.m →
        (¬ (∀ sign v, v ∈ (LW.atlas i').tree.children sign j 0 → 0 ≤ v) →
          p.OldTailArrays LU LW π base i (LW.childIndex i' j start 0)) ∧
        (∀ a ≠ 0, LW.Zero (LW.childIndex i' j start a))) ∧
      ∀ i j (start : LW.start i = j.castSucc) a, owningTailStart j ≠ Fin.last D.m →
        ¬ (a = 0 ∧ ∀ sign v, v ∈ (LW.atlas i).tree.children sign j 0 → 0 ≤ v) →
        LW.Zero i → LW.Zero (LW.childIndex i j start a)

/-- If the retained band is last in the enlarged flag, its old band
was last as well, by strict order of the retained node embedding. -/
theorem Retention.oldLast_of_newLast {E D : Endpoint source} (p : Retention E D)
    (j : Fin E.m) (last : owningTailStart (p.node j) = Fin.last D.m) :
    owningTailStart j = Fin.last E.m := by
  have size := congrArg Fin.val last
  change (p.node j).val+1 = D.m at size
  apply Fin.ext
  change j.val+1 = E.m
  by_contra h
  let l : Fin E.m := ⟨j.val+1,by have bound := j.isLt; omega⟩
  have lt : j < l := by change j.val < j.val+1; omega
  have strict := p.node.strictMono lt
  have bound := (p.node l).isLt
  change (p.node j).val < (p.node l).val at strict
  omega

set_option maxHeartbeats 1000000 in
/-- The full independent law is equivalent to its remaining
nonterminal comparisons. All final owning bands and the exact
nonnegative zero exponents are discharged by actual coefficient reads. -/
theorem retainedImplicitInputRules_iff_nonterminal : RetainedImplicitInputRules source ↔ RetainedImplicitNonterminalRules source := by
  constructor
  · intro rules E D p TU TW q u PU PW SU SW π base select eqs tailsU tailsW basisU basisW LU LW
    obtain ⟨retained,inserted,zero⟩ := rules p π base select eqs LU LW
    exact ⟨fun i i' pair j hs ht a _ _ => retained i i' pair j hs ht a,
      fun i i' pair j fresh start _ => ⟨fun _ => (inserted i i' pair j fresh start).1,
        (inserted i i' pair j fresh start).2⟩,
      fun i j start a _ _ hz => zero i j start a hz⟩
  · intro rules E D p TU TW q u PU PW SU SW π base select eqs tailsU tailsW basisU basisW LU LW
    obtain ⟨retained,inserted,zero⟩ := rules p π base select eqs LU LW
    obtain ⟨requestU⟩ := Hilbert16.EliminationCharts.packet_request_nonempty_proof E.m (E.n+q) E.k (Fin.append E.b u)
    obtain ⟨requestW⟩ := Hilbert16.EliminationCharts.packet_request_nonempty_proof D.m (D.n+q) D.k (Fin.append D.b u)
    constructor
    · intro i i' pair j hs ht a
      by_cases last : owningTailStart (p.node j) = Fin.last D.m
      · exact p.oldTailRetainedRule_last π base select eqs i i' pair j hs ht (p.oldLast_of_newLast j last) last a requestU requestW
      · by_cases exactZero : a = 0 ∧ (∀ sign v, v ∈ (LU.atlas i).tree.children sign j 0 → 0 ≤ v) ∧
            (∀ sign v, v ∈ (LW.atlas i').tree.children sign (p.node j) 0 → 0 ≤ v)
        · obtain ⟨rfl,old,new⟩ := exactZero
          exact p.oldTailRetainedRule_zero_nonnegative π base i i' pair j hs ht old new
        · exact retained i i' pair j hs ht a last exactZero
    constructor
    · intro i i' pair j fresh start
      by_cases last : owningTailStart j = Fin.last D.m
      · exact p.oldTailInsertedRule_last π base eqs i i' pair j fresh start last requestW
      · obtain ⟨zeroBand,nonzeroBand⟩ := inserted i i' pair j fresh start last
        refine ⟨?_,nonzeroBand⟩
        by_cases nonnegative : ∀ sign v, v ∈ (LW.atlas i').tree.children sign j 0 → 0 ≤ v
        · exact p.oldTailInsertedRule_zero_nonnegative π base i i' pair j fresh start nonnegative
        · exact zeroBand nonnegative
    · intro i j start a hz
      by_cases last : owningTailStart j = Fin.last D.m
      · exact LW.terminal_child_zero i j start last a requestW hz
      · by_cases exactZero : a = 0 ∧ ∀ sign v, v ∈ (LW.atlas i).tree.children sign j 0 → 0 ≤ v
        · obtain ⟨rfl,nonnegative⟩ := exactZero
          exact LW.zero_child_zero_nonnegative i j start nonnegative hz
        · exact zero i j start a last exactZero hz

#print axioms retainedImplicitInputRules_iff_nonterminal

end Hilbert16.CleanRoom
