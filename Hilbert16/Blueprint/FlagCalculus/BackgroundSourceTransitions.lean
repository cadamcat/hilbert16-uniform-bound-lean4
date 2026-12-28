import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ActualSourceFormulas
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.TailAtlasWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
/-! # Exact differentiated transitions of zero source backgrounds -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- The extracted zero child is the next background zero prefix on the
actual overlapping fringe, with every independent derivative retained.
Source: 04-calculus.tex:141–158. -/
theorem PacketEvaluation.background_zero_child {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (l : Fin m) (sign : Bool) (j : Fin m)
    (h : j.val + 1 < m) (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).fringe) :
    (E.backgroundRaw l sign (PacketLabel.child j 0 0)).jet word z =
      (E.background sign ⟨j.val + 1, h⟩ l).jet word z := by
  have label : PacketLabel.child j 0 0 =
      (⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩ : PacketLabel m) := by
    have coordinates : Fin.snoc (0 : Space j.val) (0 : ℝ) = (0 : Space (j.val + 1)) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro a
        simp
    exact congrArg (fun α : Space (j.val + 1) =>
      (⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, α⟩ : PacketLabel m)) coordinates
  rw [label]
  exact E.background_zero_value l sign ⟨j.val + 1, h⟩ word z
    (T.geometry.fringe_overlap sign j h hz)

/-- Literal zero background atlases have actual zero ambient functions,
not just zero formal coefficients. -/
theorem zeroBackgroundSourceValues
    (zero : ∀ l, (C.backgroundAtlas l).asLaterTail = zeroLaterTailAtlas Tag F n b 0) :
    ∀ sign j l r x, x ∈ (C.background sign j l).domain r →
      (C.background sign j l).value r x = 0 := by
  intro sign j l
  rw [C.background_raw_identity]
  change ∀ r x, x ∈ ((C.backgroundAtlas l).asLaterTail.raw sign ⟨j.castSucc, 0⟩).domain r →
    ((C.backgroundAtlas l).asLaterTail.raw sign ⟨j.castSucc, 0⟩).value r x = 0
  rw [zero l]
  intros
  rfl

/-- The preselected truncation of an actual zero background has no terms.
See 04-calculus.tex:141–158 and 04-calculus.tex:288–304. -/
theorem InitialSourcePlan.zero_background_terms (P : InitialSourcePlan C R)
    (zero : ∀ l, (C.backgroundAtlas l).asLaterTail = zeroLaterTailAtlas Tag F n b 0)
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ P.working.transitions) (matchAt : t.Matches sign j 0) : (P.backgroundTruncation l sign j t ht matchAt).terms = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hchild := ((P.backgroundTruncation l sign j t ht matchAt).exact_terms a).mp ha |>.1
  change a ∈ (C.backgroundAtlas l).asLaterTail.tree.children sign j 0 at hchild
  rw [zero l] at hchild
  exact hchild

/-- Construct the full actual differentiated background transition from
its original zero source atlas, using the truncation fixed by the initial
plan before the family. Sources, cutoffs and remainders are not postulated.
Source: 04-calculus.tex:101–127,141–158. -/
def zeroBackgroundSourceTransition (P : InitialSourcePlan C R)
    (zero : ∀ l, (C.backgroundAtlas l).asLaterTail = zeroLaterTailAtlas Tag F n b 0)
    {ι : Type} (A : ControlledPacketTests F b P.working ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (l : Fin m) (sign : Bool) (j : Fin m)
    (t : TransitionRequest m) (ht : t ∈ P.working.transitions) (matchAt : t.Matches sign j 0) (H : RateThreshold m)
    (K : ℝ) (hK : 0 ≤ K) : UniformBackgroundTransition A E l sign j t.budget H K := by
  classical
  let Q := P.backgroundTruncation l sign j t ht matchAt
  have terms : Q.terms = ∅ := P.zero_background_terms zero l sign j t ht matchAt
  let f : PacketFormula C := PacketFormula.backgroundTransition l sign j Q.terms.toList
  let v : PacketAtom C → ComplexSpace (n + k) → ℂ := fun _ _ => 0
  have atoms : ∀ a ∈ f.atoms, a = .background sign j l := by
    intro a ha
    simpa [f, terms, PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.sum, PacketFormula.atoms] using ha
  have domains : ∀ i a, a ∈ f.atoms →
      (A.test i).admittedRegion H sign j .fringe ⊆ a.domain (E i) := by
    intro i a ha
    rw [atoms a ha]
    exact fun _ hz => hz.1.1
  have actual : ∀ a ∈ f.atoms, ∀ r x,
      x ∈ a.function.domain r → a.function.value r x = v a x := by
    intro a ha
    rw [atoms a ha]
    exact zeroBackgroundSourceValues zero sign j l
  have regular : ∀ x, f.RegularAt v x := by
    intro x
    simp [f, terms, PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.sum, PacketFormula.RegularAt]
  have formula_zero : f.eval v = 0 := by
    funext x
    simp [f, terms, v, PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.sum, PacketFormula.eval]
  refine
    { truncation := Q
      truncation_terms := P.backgroundTruncation_terms l sign j t ht matchAt
      cutoff_positive := P.background_truncation_positive l sign j t ht matchAt
      evaluation := fun i => formulaEvaluationOfActualSources (E i) f
        ((A.test i).admittedRegion H sign j .fringe) v (domains i) actual regular
      estimate := ?_
      zero_child := ?_ }
  · intro i word hw z hz
    rw [formulaEvaluationOfActualSources_zero (E i) f _ v (domains i) actual regular formula_zero,
      norm_zero]
    exact mul_nonneg hK (Real.exp_pos _).le
  · intro i h word hw z hz
    exact (E i).background_zero_child l sign j h word hz.1

#print axioms PacketEvaluation.background_zero_child
#print axioms zeroBackgroundSourceValues
#print axioms InitialSourcePlan.zero_background_terms
#print axioms zeroBackgroundSourceTransition

end Hilbert16.Blueprint
