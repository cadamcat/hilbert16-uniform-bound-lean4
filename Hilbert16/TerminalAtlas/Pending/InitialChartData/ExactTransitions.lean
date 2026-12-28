import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceTransitions
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget2
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ZeroFormulas
/-! # Exact finite transitions of the constant chart atlas -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

/-- A positive truncation of a constant tree retains precisely its zero child. -/
theorem constantTree_truncation_terms {c : ComplexOrdinaryGerm b}
    {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    (Q : PrefixTruncation (flagConstantTree c) sign j α M) (hpos : 0 < Q.cutoff) :
    Q.terms = {0} := by
  ext a
  constructor
  · intro ha
    exact Finset.mem_singleton.mpr (show a = 0 from (Q.exact_terms a).mp ha |>.1)
  · intro ha
    have ha0 : a = 0 := Finset.mem_singleton.mp ha
    subst a
    exact (Q.exact_terms 0).mpr ⟨by simp [flagConstantTree], hpos⟩

/-- All differentiated main transition remainders vanish in their actual
local representatives, including at terminal children. -/
theorem mainTransitionFormula {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (hchart : R.ordinary.larger ⊆ E.domain)
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T)
    (t : TransitionRequest m)
    (Q : PrefixTruncation (initialChartCore C hm E V hV hVsub).tree
      t.sign t.band t.prefixValues t.budget) (hterms : Q.terms = {0}) :
    ∃ W : FormulaEvaluation (canonicalEvaluation T hchart seed)
      (PacketFormula.transition t.sign t.band t.prefixValues Q.terms.toList)
      (T.geometry.room t.sign t.band).fringe, ∀ w z, W.jet w z = 0 := by
  classical
  let Ev := canonicalEvaluation T hchart seed
  let p : PacketAtom (initialChartCore C hm E V hV hVsub) :=
    .raw t.sign ⟨t.band.castSucc, t.prefixValues⟩
  let q : PacketAtom (initialChartCore C hm E V hV hVsub) :=
    .logarithm t.sign t.band t.band
  let c : PacketAtom (initialChartCore C hm E V hV hVsub) :=
    .raw t.sign (PacketLabel.child t.band t.prefixValues 0)
  let f : PacketFormula (initialChartCore C hm E V hV hVsub) :=
    PacketFormula.transition t.sign t.band t.prefixValues Q.terms.toList
  let vals := fun (_ : p.function.Representative) (rq : q.function.Representative)
      (_ : c.function.Representative) (a : PacketAtom (initialChartCore C hm E V hV hVsub))
      (x : ComplexSpace (n + k)) =>
        if a = q then q.function.value rq x else if t.prefixValues = 0 then 1 else 0
  have hAtoms : ∀ a ∈ f.atoms, a = p ∨ a = q ∨ a = c := by
    intro a ha
    simpa [f, p, q, c, PacketFormula.transition, PacketFormula.sub,
      PacketFormula.neg, PacketFormula.sum, PacketFormula.atoms, hterms] using ha
  refine threeAtomZeroFormulaEvaluation Ev f _ p q c
    (fun _ _ => mem_univ _) (fun _ hz => hz.1) (fun _ _ => mem_univ _)
    hAtoms vals ?_ ?_ ?_ ?_ ?_
  · intro rp rq rc x
    change (if p = q then _ else _) = (if t.prefixValues = 0 then 1 else 0)
    simp [p, q]
  · intro rp rq rc x
    simp [vals]
  · intro rp rq rc x
    change (if c = q then _ else _) =
      (if (PacketLabel.child t.band t.prefixValues 0).2 = 0 then 1 else 0)
    simp [c, q, PacketLabel.child_prefix_zero]
  · intro rp rq rc x
    simp [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.sum, PacketFormula.RegularAt, hterms]
  · intro rp rq rc
    funext x
    by_cases hα : t.prefixValues = 0 <;>
      simp [f, vals, p, q, c, PacketFormula.eval, PacketFormula.transition,
        PacketFormula.sub, PacketFormula.neg, PacketFormula.sum, hterms, hα]

/-- The fitted plan's main transitions use their exact selected truncations.
See 03-separation.tex:115–147 and 04-calculus.tex:101–109,291–304. -/
def fittedMainTransition (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (initialChartFittedPlan C E hm hV hVsub R).working ι)
    (seed : ∀ i, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (A.test i))
    (t : TransitionRequest m) (ht : t ∈ (initialChartFittedPlan C E hm hV hVsub R).working.transitions)
    (H : RateThreshold m) (K : ℝ) (hK : 0 ≤ K) :
    UniformTransition A (fun i => canonicalEvaluation (A.test i)
      (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i)) t H K := by
  let P := initialChartFittedPlan C E hm hV hVsub R
  let Q := P.truncation t ht
  have hpos : 0 < Q.cutoff := by
    change 0 < max 0 t.budget + 1
    positivity
  have hterms : Q.terms = {0} := constantTree_truncation_terms Q hpos
  let data := fun i => mainTransitionFormula (A.test i)
    (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i) t Q hterms
  refine
    { truncation := Q
      truncation_terms := P.truncation_terms t ht
      evaluation := fun i => (data i).choose.restrict (fun _ hz => hz.1)
      estimate := ?_ }
  intro i word hw z hz
  change ‖(data i).choose.jet word z‖ ≤ _
  rw [(data i).choose_spec word z, norm_zero]
  exact mul_nonneg hK (Real.exp_pos _).le

end Hilbert16.TerminalAtlas.InitialChartData
