import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.RawBoundsAssembly
import Hilbert16.OneRateLayers.Pending.TransitionAbsent
import Hilbert16.OneRateLayers.Pending.TransitionWindow
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.PlanTaylorOrder
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget2
import Hilbert16.PacketDesign.ProductTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Transitions at absent labels of a stable jet

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/- Proof sketch. `K₀ := 0`, with the coverage threshold of the family. The tree is `supportPacketTree (stableExtractedArray …) (stableExponentMonoid A) _`
(`stableTree`, FlagAtlas.lean), whose children are `PacketDesign.supportNext (support ∪ monoid) j α`. An absent label
(`labelAbsent`: its last entry is not a child of its own prefix) is the prefix of no exponent of `support ∪ monoid`,
so `children sign band α = ∅` and the plan truncation (`sourcePrefixTruncation`, kept by `fitPlanRoom`) has no
terms: the formula is `raw - 0`. The raw function at an absent nonroot label is `zeroLifted` (`stableRaw`, second
branch; the band is positive because `labelAbsent` needs `j + 1 = band`). Build the evaluation as in
`bilateralNonrootTransition` (ExactZeroCharts/BilateralTransition.lean) with `formulaEvaluationOfActualSources` and
`v := 0`; atom domain from the requested uses of the plan (the covered parent, the transition label is among the
uses of `buildInitialSourcePlan`); the jet is `0`, so `estimate` is `0 ≤ K * exp _`. -/

private theorem supportPacketTree_children_empty_of_labelAbsent {m n : ℕ} {b : Space n}
    (A : PairedArray m n b) (S : Set (Retest.FlagExponent m))
    (hS : Retest.PrefixLeftFinite S) (sign : Bool) (j : Fin m) (α : Space j.val)
    (habs : labelAbsent (supportPacketTree A S hS) sign ⟨j.castSucc, α⟩) :
    (supportPacketTree A S hS).children sign j α = ∅ := by
  classical
  rcases habs with ⟨i, hi, hmiss⟩
  have hi' : i.val + 1 = j.val := by simpa using hi
  let q : Fin j.val := ⟨i.val, by omega⟩
  let β : Space i.val := fun l => α ⟨l.val, by omega⟩
  have hmiss' : α q ∉ PacketDesign.supportNext
      (Function.support (A sign).coeff ∪ S) i β := by
    change α q ∉ (supportPacketTree A S hS).children sign i β at hmiss
    simpa [q, β, supportPacketTree] using hmiss
  apply Set.ext
  intro c
  constructor
  · intro hc
    change c ∈ PacketDesign.supportNext (Function.support (A sign).coeff ∪ S) j α at hc
    rcases hc with ⟨ν, hν, hprefix, hcoord⟩
    have hprefix' : PacketLabel.takePrefix ν i = β := by
      funext l
      let q' : Fin j.val := ⟨l.val, by omega⟩
      have h := congrFun hprefix q'
      simpa [PacketLabel.takePrefix, β, q'] using h
    have hcoord' : ν ⟨i.val, by omega⟩ = α q := by
      have h := congrFun hprefix q
      simpa [PacketLabel.takePrefix, q] using h
    exact hmiss' ⟨ν, hν, hprefix', hcoord'⟩
  · intro hc
    exact False.elim (by simpa using hc)

private theorem labelAbsent_childDecomposition {m n : ℕ} {b : Space n}
    {T : PacketTree m n b} {sign : Bool} {α : PacketLabel m}
    (habs : labelAbsent T sign α) :
    ∃ (j : Fin m) (β : Space j.val) (c : ℝ),
      α = PacketLabel.child j β c ∧ c ∉ T.children sign j β := by
  rcases habs with ⟨j, hj, hmiss⟩
  rcases α with ⟨l, vals⟩
  rcases l with ⟨lv, hlv⟩
  have hjv : j.val + 1 = lv := by simpa using hj
  cases hjv
  let β : Space j.val := Fin.init vals
  let c : ℝ := vals (Fin.last j.val)
  refine ⟨j, β, c, ?_, ?_⟩
  · dsimp [PacketLabel.child]
    apply Sigma.ext
    · apply Fin.ext
      rfl
    dsimp only [β, c]
    rw [Fin.snoc_init_self]
  · change vals (Fin.last j.val) ∉ T.children sign j (Fin.init vals) at hmiss
    exact hmiss

private theorem packetCore_raw_zero_of_labelAbsent {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {α : PacketLabel m} (habs : labelAbsent C.tree sign α)
    (r : (C.raw sign α).Representative) (x : ComplexSpace (n + k))
    (hx : x ∈ (C.raw sign α).domain r) : (C.raw sign α).value r x = 0 := by
  obtain ⟨j, β, c, hα, hc⟩ := labelAbsent_childDecomposition habs
  subst α
  exact C.absent_raw sign j β c hc r x hx

private theorem complexIndependentJet_zero_local {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (0 : ComplexSpace d → ℂ) = 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
    funext x
    change fderiv ℝ (complexIndependentJet rest (0 : ComplexSpace d → ℂ)) x _ = 0
    rw [ih]
    change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
    rw [fderiv_const_apply]
    rfl

private theorem zeroFormulaEvaluationOfActualSources
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (f : PacketFormula C) (D : Set ℂ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (domains : ∀ a ∈ f.atoms, D ⊆ a.domain E)
    (actual : ∀ a ∈ f.atoms, ∀ r x,
      x ∈ a.function.domain r → a.function.value r x = v a x)
    (regular : ∀ x, f.RegularAt v x) (zero : f.eval v = 0) :
    ∃ V : FormulaEvaluation E f D, ∀ word z, V.jet word z = 0 := by
  classical
  refine ⟨{ atom_domains := domains, jet := fun _ _ => 0, local_formula := ?_ }, ?_⟩
  · intro z hz
    let entries := f.atoms.toFinset
    let r : ∀ a : entries, RepresentativeAt a.val.function
        ((a.val.evaluation E).lift) (T.input z) :=
      fun a => Classical.choose ((a.val.evaluation E).sample_representative
        (domains a.val (by simpa only [entries, List.mem_toFinset] using a.property) hz))
    let W := ⋂ a : entries, a.val.function.domain (r a).representative
    have hW : IsOpen W := isOpen_iInter_of_finite fun a =>
      a.val.function.domain_open (r a).representative
    have hzW : T.input z ∈ W := mem_iInter.mpr fun a => (r a).contains
    refine ⟨W, v, hW, hzW, ?_, ?_, ?_⟩
    · intro a ha
      let a' : entries := ⟨a, by simpa only [entries, List.mem_toFinset] using ha⟩
      refine ⟨(r a').representative, (r a').same_lift, ?_, ?_⟩
      · intro x hx
        exact mem_iInter.mp hx a'
      · intro x hx
        exact (actual a ha (r a').representative x (mem_iInter.mp hx a')).symm
    · intro x hx
      exact regular x
    · intro word
      rw [zero, complexIndependentJet_zero_local]
      rfl
  · intro word z
    rfl
/-- Transitions at absent labels of a re-evaluated stable jet vanish identically.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem stable_transition_absent (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (habs : labelAbsent (stableTree X C A word) t.sign
      ⟨t.band.castSucc, t.prefixValues⟩) :
    EventuallyInThreshold T fun K H =>
      ∃ U : UniformTransition T E' t H K,
        U.truncation = (stableRequestPlan X C hC A word R').truncation t ht := by
  let P := buildInitialSourcePlan (stableCore X C hC A word) R'
  have htP : t ∈ P.working.transitions := by
    dsimp [P]
    simpa [stableRequestPlan, raisePlanTaylorOrder, fitPlanRoom, shrinkPlanRoom] using ht
  have hlabel : (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) ∈
      (stableRequestPlan X C hC A word R').working.labels := by
    have hp := P.parent_requested t htP
    simpa [P, stableRequestPlan, raisePlanTaylorOrder, fitPlanRoom, shrinkPlanRoom] using hp
  have hchildren : (stableCore X C hC A word).tree.children t.sign t.band t.prefixValues = ∅ := by
    change (stableTree X C A word).children t.sign t.band t.prefixValues = ∅
    exact supportPacketTree_children_empty_of_labelAbsent
      (stableExtractedArray X C A word) (stableExponentMonoid A)
      (stableExponentMonoid_prefixLeftFinite A) t.sign t.band t.prefixValues habs
  let Q : PrefixTruncation (stableCore X C hC A word).tree t.sign t.band
      t.prefixValues t.budget :=
    sourcePrefixTruncation (stableTree X C A word) t.sign t.band t.prefixValues t.budget
  have hQ : Q = (stableRequestPlan X C hC A word R').truncation t ht := by rfl
  have hterms : Q.terms = ∅ := by
    apply Finset.ext
    intro c
    constructor
    · intro hc
      have hchild : c ∈ (stableCore X C hC A word).tree.children t.sign t.band t.prefixValues :=
        (Q.exact_terms c).mp hc |>.1
      rw [hchildren] at hchild
      exact False.elim (by simpa using hchild)
    · intro hc
      exact False.elim (by simpa using hc)
  have hlist : Q.terms.toList = [] := by simp [hterms]
  let label : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  let f : PacketFormula (stableCore X C hC A word) :=
    PacketFormula.transition t.sign t.band t.prefixValues Q.terms.toList
  let v : PacketAtom (stableCore X C hC A word) → ComplexSpace (n + k) → ℂ := fun _ _ => 0
  have hatoms : f.atoms = [PacketAtom.raw t.sign label] := by
    dsimp only [label]
    simp only [f, hlist, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.sum, PacketFormula.atoms, List.map_nil, List.foldr_nil, List.append_nil]
  apply eventuallyInThreshold_of_coverage window
  intro K₁ H hK cover
  have domains : ∀ i a, a ∈ f.atoms →
      ((T.test i).admittedRegion H t.sign t.band .fringe) ⊆ a.domain (E' i) := by
    intro i a ha
    have ha' : a = PacketAtom.raw t.sign label := by
      simpa [hatoms, List.mem_singleton] using ha
    subst ha'
    intro _ hz
    exact transition_parent_domain (seed i) (E' i) (hE i).domain t hlabel H (cover i) hz
  have actual : ∀ a ∈ f.atoms, ∀ r x,
      x ∈ a.function.domain r → a.function.value r x = v a x := by
    intro a ha r x _hx
    have ha' : a = PacketAtom.raw t.sign label := by
      simpa [hatoms, List.mem_singleton] using ha
    subst ha'
    exact packetCore_raw_zero_of_labelAbsent (C := stableCore X C hC A word) habs r x _hx
  have regular : ∀ x, f.RegularAt v x := by
    intro x
    simp only [f, hlist, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.sum, PacketFormula.RegularAt, List.map_nil, List.foldr_nil]
    exact ⟨trivial, ⟨trivial, trivial⟩⟩
  have formula_zero : f.eval v = 0 := by
    funext x
    simp only [f, hlist, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.eval, PacketFormula.sum, List.map_nil, List.foldr_nil, v, Pi.zero_apply]
    ring
  let evaluationWitness : ∀ i,
      ∃ V : FormulaEvaluation (E' i) f ((T.test i).admittedRegion H t.sign t.band .fringe),
        ∀ w z, V.jet w z = 0 := fun i =>
    zeroFormulaEvaluationOfActualSources (E' i) f
      ((T.test i).admittedRegion H t.sign t.band .fringe) v (domains i) actual regular formula_zero
  let evaluation : ∀ i, FormulaEvaluation (E' i) f
      ((T.test i).admittedRegion H t.sign t.band .fringe) :=
    fun i => Classical.choose (evaluationWitness i)
  have evaluation_zero : ∀ i w z, (evaluation i).jet w z = 0 := by
    intro i w z
    exact Classical.choose_spec (evaluationWitness i) w z
  refine ⟨{
    truncation := Q
    truncation_terms := ?_
    evaluation := evaluation
    estimate := ?_
  }, hQ⟩
  · intro c hc
    have hc' : c ∈ Q.terms := hc
    simp [hterms] at hc'
  · intro i w hw z hz
    rw [evaluation_zero i w z]
    rw [norm_zero]
    exact mul_nonneg hK (Real.exp_pos _).le

end Hilbert16.OneRateLayers
