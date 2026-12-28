import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ExactTransitions
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ZeroFormulas
/-! # Exact transitions of the ordinary chart background packets -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

private lemma snocZero {q : ℕ} :
    (Fin.snoc (α := fun _ : Fin (q + 1) => ℝ)
      (0 : Space q) (0 : ℝ) : Space (q + 1)) = (0 : Space (q + 1)) := by
  funext i
  simp [Fin.snoc]

theorem backgroundTransitionFormula
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (hroom : R.ordinary.larger ⊆ E.domain)
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T) (l : Fin m) (sign : Bool)
    (j : Fin m) (M : ℝ)
    (Q : PrefixTruncation ((initialChartCore C hm E V hV hVsub).backgroundAtlas l).tree sign j 0 M)
    (hterms : Q.terms = {0}) :
    ∃ V : FormulaEvaluation (canonicalEvaluation T hroom seed)
      (PacketFormula.backgroundTransition l sign j Q.terms.toList)
      (T.geometry.room sign j).fringe,
      ∀ w z, V.jet w z = 0 := by
  classical
  letI : DecidableEq (PacketAtom (initialChartCore C hm E V hV hVsub)) := Classical.decEq _
  let p : PacketAtom (initialChartCore C hm E V hV hVsub) := .background sign j l
  let q : PacketAtom (initialChartCore C hm E V hV hVsub) := .logarithm sign j j
  let c : PacketAtom (initialChartCore C hm E V hV hVsub) := .backgroundRaw l sign (PacketLabel.child j 0 0)
  let f : PacketFormula (initialChartCore C hm E V hV hVsub) :=
    PacketFormula.backgroundTransition l sign j Q.terms.toList
  let vals := fun (rp : p.function.Representative) (rq : q.function.Representative)
      (rc : c.function.Representative) (a : PacketAtom (initialChartCore C hm E V hV hVsub))
      (x : ComplexSpace (n + k)) =>
        if a = p then p.function.value rp x else
        if a = q then q.function.value rq x else
        if a = c then c.function.value rc x else 0
  have hpDom : (T.geometry.room sign j).fringe ⊆ p.domain (canonicalEvaluation T hroom seed) := by
    intro z hz
    exact hz.1
  have hqDom : (T.geometry.room sign j).fringe ⊆ q.domain (canonicalEvaluation T hroom seed) := by
    intro z hz
    exact hz.1
  have hcDom : (T.geometry.room sign j).fringe ⊆ c.domain (canonicalEvaluation T hroom seed) := by
    intro z hz
    exact canonicalEvaluation_backgroundRaw_domain T hroom seed l sign _ sign j hz.1
  have hAtoms : ∀ a ∈ f.atoms, a = p ∨ a = q ∨ a = c := by
    intro a ha
    simpa [f, p, q, c, PacketFormula.backgroundTransition, PacketFormula.sub,
      PacketFormula.neg, PacketFormula.sum, PacketFormula.atoms, hterms] using ha
  have hparent : ∀ rp x, p.function.value rp x = E.background (complexOrdinaryPart x) l := by
    intro rp x
    change (flagBackgroundRaw E l ⟨j.castSucc, 0⟩).value rp x = _
    exact FlagRawJet.flagBackgroundRaw_zero (E := E) l j.castSucc rp x
  have hchild : ∀ rc x, c.function.value rc x = E.background (complexOrdinaryPart x) l := by
    intro rc x
    change (flagBackgroundRaw E l (PacketLabel.child j 0 0)).value rc x = _
    change (if (Fin.snoc (α := fun _ : Fin (j.val + 1) => ℝ)
      (0 : Space j.val) (0 : ℝ) : Space (j.val + 1)) = 0 then
      E.background (complexOrdinaryPart x) l else 0) = _
    rw [snocZero]
    simp
  refine threeAtomZeroFormulaEvaluation (canonicalEvaluation T hroom seed) f _ p q c hpDom hqDom hcDom hAtoms vals
    ?_ ?_ ?_ ?_ ?_
  · intro rp rq rc x
    simp [vals, p, q, c, hparent]
  · intro rp rq rc x
    simp [vals, p, q, c]
  · intro rp rq rc x
    simp [vals, p, q, c, hchild]
  · intro rp rq rc x
    simp [f, PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.sum, PacketFormula.RegularAt, hterms]
  · intro rp rq rc
    funext x
    simp [f, vals, p, q, c, PacketFormula.eval, PacketFormula.backgroundTransition,
      PacketFormula.sub, PacketFormula.neg, PacketFormula.sum, hterms, hparent, hchild]

private lemma snoc_ne_zero {q : ℕ} (α : Space q) (a : ℝ) (hα : α ≠ 0) :
    (Fin.snoc (α := fun _ : Fin (q + 1) => ℝ) α a : Space (q + 1)) ≠ 0 := by
  intro hz
  apply hα
  funext i
  have hi := congrFun hz (Fin.castSucc i)
  simpa [Fin.snoc] using hi

theorem backgroundLabelTransitionFormula
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (hroom : R.ordinary.larger ⊆ E.domain)
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T) (l : Fin m) (sign : Bool)
    (j : Fin m) (α : Space j.val) (hα : α ≠ 0) (M : ℝ)
    (Q : PrefixTruncation ((initialChartCore C hm E V hV hVsub).backgroundAtlas l).tree sign j α M)
    (hterms : Q.terms = {0}) :
    ∃ V : FormulaEvaluation (canonicalEvaluation T hroom seed)
      (PacketFormula.backgroundLabelTransition l sign j α Q.terms.toList)
      (T.geometry.room sign j).fringe,
      ∀ w z, V.jet w z = 0 := by
  classical
  letI : DecidableEq (PacketAtom (initialChartCore C hm E V hV hVsub)) := Classical.decEq _
  let p : PacketAtom (initialChartCore C hm E V hV hVsub) := .backgroundRaw l sign ⟨j.castSucc, α⟩
  let q : PacketAtom (initialChartCore C hm E V hV hVsub) := .logarithm sign j j
  let c : PacketAtom (initialChartCore C hm E V hV hVsub) := .backgroundRaw l sign (PacketLabel.child j α 0)
  let f : PacketFormula (initialChartCore C hm E V hV hVsub) :=
    PacketFormula.backgroundLabelTransition l sign j α Q.terms.toList
  let vals := fun (rp : p.function.Representative) (rq : q.function.Representative)
      (rc : c.function.Representative) (a : PacketAtom (initialChartCore C hm E V hV hVsub))
      (x : ComplexSpace (n + k)) => if a = q then q.function.value rq x else 0
  have hpDom : (T.geometry.room sign j).fringe ⊆ p.domain (canonicalEvaluation T hroom seed) := by
    intro z hz
    exact canonicalEvaluation_backgroundRaw_domain T hroom seed l sign _ sign j hz.1
  have hqDom : (T.geometry.room sign j).fringe ⊆ q.domain (canonicalEvaluation T hroom seed) := by
    intro z hz
    exact hz.1
  have hcDom : (T.geometry.room sign j).fringe ⊆ c.domain (canonicalEvaluation T hroom seed) := by
    intro z hz
    exact canonicalEvaluation_backgroundRaw_domain T hroom seed l sign _ sign j hz.1
  have hAtoms : ∀ a ∈ f.atoms, a = p ∨ a = q ∨ a = c := by
    intro a ha
    simpa [f, p, q, c, PacketFormula.backgroundLabelTransition, PacketFormula.sub,
      PacketFormula.neg, PacketFormula.sum, PacketFormula.atoms, hterms] using ha
  have hparent : ∀ rp x, p.function.value rp x = 0 := by
    intro rp x
    change (if α = 0 then E.background (complexOrdinaryPart x) l else 0) = 0
    simp [hα]
  have hchild : ∀ rc x, c.function.value rc x = 0 := by
    intro rc x
    change (if (Fin.snoc (α := fun _ : Fin (j.val + 1) => ℝ)
      α (0 : ℝ) : Space (j.val + 1)) = 0 then
      E.background (complexOrdinaryPart x) l else 0) = 0
    simp [snoc_ne_zero α 0 hα]
  refine threeAtomZeroFormulaEvaluation (canonicalEvaluation T hroom seed) f _ p q c hpDom hqDom hcDom hAtoms vals
    ?_ ?_ ?_ ?_ ?_
  · intro rp rq rc x
    simp [vals, p, q, c, hparent]
  · intro rp rq rc x
    simp [vals, p, q, c]
  · intro rp rq rc x
    simp [vals, p, q, c, hchild]
  · intro rp rq rc x
    simp [f, PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.sum, PacketFormula.RegularAt, hterms]
  · intro rp rq rc
    funext x
    simp [f, vals, p, q, c, PacketFormula.eval, PacketFormula.backgroundLabelTransition,
      PacketFormula.sub, PacketFormula.neg, PacketFormula.sum, hterms, hparent, hchild]

end Hilbert16.TerminalAtlas.InitialChartData
