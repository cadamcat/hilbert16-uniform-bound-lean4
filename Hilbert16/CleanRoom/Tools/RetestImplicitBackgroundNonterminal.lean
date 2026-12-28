import Hilbert16.Blueprint.Elimination.PacketCharts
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
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestImplicitBackgroundInputRules
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestImplicitOldRules
import Hilbert16.CleanRoom.Tools.RetestImplicitRemainingRules
import Hilbert16.CleanRoom.Tools.RetestImplicitTerminalRetained
import Hilbert16.CleanRoom.Tools.RetestImplicitTerminalRules
import Hilbert16.CleanRoom.Tools.RetestImplicitZeroSlices
import Hilbert16.EliminationCharts.FinitePacketRequestProof
/-! # Reduction of the retained-background implicit rule to nonterminal bands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}

/-- The remaining coefficient comparisons concern nonterminal owning
bands, excluding exact nonnegative zero-exponent extractions. -/
def RetainedImplicitNonterminalRulesWithBackgrounds (source : RootCertificate P B) : Prop :=
  ∀ {E D : Endpoint source} (p : Retention E D) {TU TW : Type} {q : ℕ} {u : Space q}
    {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
    {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}
    (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u),
    (∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x) →
    (∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree) →
    p.IndependentBackgroundArrays SU SW π base →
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

set_option maxHeartbeats 1000000 in
/-- The full independent law is equivalent to its remaining
nonterminal comparisons. All final owning bands and the exact
nonnegative zero exponents are discharged by actual coefficient reads. -/
theorem retainedImplicitInputRulesWithBackgrounds_iff_nonterminal : RetainedImplicitInputRulesWithBackgrounds source ↔ RetainedImplicitNonterminalRulesWithBackgrounds source := by
  constructor
  · intro rules E D p TU TW q u PU PW SU SW π base select eqs bg tailsU tailsW basisU basisW LU LW
    obtain ⟨retained,inserted,zero⟩ := rules p π base select eqs bg LU LW
    exact ⟨fun i i' pair j hs ht a _ _ => retained i i' pair j hs ht a,
      fun i i' pair j fresh start _ => ⟨fun _ => (inserted i i' pair j fresh start).1,
        (inserted i i' pair j fresh start).2⟩,
      fun i j start a _ _ hz => zero i j start a hz⟩
  · intro rules E D p TU TW q u PU PW SU SW π base select eqs bg tailsU tailsW basisU basisW LU LW
    obtain ⟨retained,inserted,zero⟩ := rules p π base select eqs bg LU LW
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

#print axioms retainedImplicitInputRulesWithBackgrounds_iff_nonterminal

end Hilbert16.CleanRoom
