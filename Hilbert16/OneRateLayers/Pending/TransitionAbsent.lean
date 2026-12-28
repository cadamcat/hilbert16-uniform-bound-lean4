import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.TransitionWindow
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget2
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Transitions at absent labels of a layer jet
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/- Proof sketch. `K₀ := 0`, with the coverage threshold of the family. The tree is `supportPacketTree (layerExtractedArray …) (layerExponentMonoid A) _`
(`layerTree`, FlagAtlas.lean), whose children are `PacketDesign.supportNext (support ∪ monoid) j α`. An absent label
(`labelAbsent`: its last entry is not a child of its own prefix) is the prefix of no exponent of `support ∪ monoid`,
so `children sign band α = ∅` and the plan truncation (`sourcePrefixTruncation`, kept by `fitPlanRoom`) has no
terms: the formula is `raw - 0`. The raw function at an absent nonroot label is `zeroLifted` (`layerRaw`, second
branch; the band is positive because `labelAbsent` needs `j + 1 = band`). Build the evaluation as in
`bilateralNonrootTransition` (ExactZeroCharts/BilateralTransition.lean) with `formulaEvaluationOfActualSources` and
`v := 0`; atom domain from the requested uses of the plan (the covered parent, the transition label is among the
uses of `buildInitialSourcePlan`); the jet is `0`, so `estimate` is `0 ≤ K * exp _`. -/
/-- If the last entry of a label is absent from its parent, then the label is
the prefix of no exponent used by the support tree, so the tree has no
children at that prefix. -/
private theorem children_eq_empty_of_labelAbsent_supportPacketTree
    {m n : ℕ} {b : Space n} (Arr : PairedArray m n b)
    (S : Set (Retest.FlagExponent m)) (hS : Retest.PrefixLeftFinite S)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (h : labelAbsent (supportPacketTree Arr S hS) sign ⟨j.castSucc, α⟩) :
    (supportPacketTree Arr S hS).children sign j α = ∅ := by
  obtain ⟨i, hi, hmiss⟩ := h
  have hi' : i.val + 1 = j.val := by simpa using hi
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨ν, hν, hpref, hνj⟩ := hc
  apply hmiss
  refine ⟨ν, hν, ?_, ?_⟩
  · funext k
    have hk := congrFun hpref ⟨k.val, by omega⟩
    simpa [PacketLabel.takePrefix] using hk
  · have hi'' := congrFun hpref ⟨i.val, by omega⟩
    simpa [PacketLabel.takePrefix] using hi''

/-- A lifted function equal to the zero lifted function has vanishing values in
every representative. -/
private theorem lifted_value_eq_zero {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} (h : g = zeroLifted Tag d)
    (r : g.Representative) (x : ComplexSpace d) : g.value r x = 0 := by
  subst h
  rfl

/-- Every independent jet of the zero function vanishes. -/
private theorem complexIndependentJet_zero_fun {d : ℕ}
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

/-- An actual representative of an evaluation at a point of its domain. -/
private theorem sampleRepresentativeAux {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    {domain : Set ℂ} {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g domain input)
    {z : ℂ} (hz : z ∈ domain) :
    ∃ r : RepresentativeAt g E.lift (input z),
      ∀ word, E.jet word z = complexIndependentJet word (g.value r.representative) (input z) := by
  obtain ⟨W, r, hW, hzW, hlift, hrep⟩ := E.locally_represented z hz
  exact ⟨⟨r, (hrep z ⟨hzW, hz⟩).1, hlift⟩, (hrep z ⟨hzW, hz⟩).2⟩

/-- A formula evaluation from the actual original source representatives: the
formula is evaluated in a common local neighbourhood of the finitely many
atoms, and the jet is that of the evaluated formula at the test input. -/
private def formulaEvaluationOfActualSourcesAux {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (f : PacketFormula C) (D : Set ℂ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (domains : ∀ a ∈ f.atoms, D ⊆ a.domain E)
    (actual : ∀ a ∈ f.atoms, ∀ r x, x ∈ a.function.domain r → a.function.value r x = v a x)
    (regular : ∀ x, f.RegularAt v x) : FormulaEvaluation E f D where
  atom_domains := domains
  jet := fun word z => complexIndependentJet word (f.eval v) (T.input z)
  local_formula := by
    classical
    intro z hz
    let entries := f.atoms.toFinset
    let r : ∀ a : entries, RepresentativeAt a.val.function ((a.val.evaluation E).lift) (T.input z) :=
      fun a => Classical.choose (sampleRepresentativeAux (a.val.evaluation E)
        (domains a.val (by simpa only [entries, List.mem_toFinset] using a.property) hz))
    let W := ⋂ a : entries, a.val.function.domain (r a).representative
    have hW : IsOpen W := isOpen_iInter_of_finite fun a =>
      a.val.function.domain_open (r a).representative
    have hzW : T.input z ∈ W := mem_iInter.mpr fun a => (r a).contains
    refine ⟨W, v, hW, hzW, ?_, fun x _ => regular x, fun _ => rfl⟩
    intro a ha
    let a' : entries := ⟨a, by simpa only [entries, List.mem_toFinset] using ha⟩
    refine ⟨(r a').representative, (r a').same_lift, ?_, ?_⟩
    · intro x hx
      exact mem_iInter.mp hx a'
    · intro x hx
      exact (actual a ha (r a').representative x (mem_iInter.mp hx a')).symm

/-- Every independent jet of an exact ambient source formula vanishes. -/
private theorem formulaEvaluationOfActualSourcesAux_zero {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (f : PacketFormula C) (D : Set ℂ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (domains : ∀ a ∈ f.atoms, D ⊆ a.domain E)
    (actual : ∀ a ∈ f.atoms, ∀ r x, x ∈ a.function.domain r → a.function.value r x = v a x)
    (regular : ∀ x, f.RegularAt v x) (zero : f.eval v = 0)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (formulaEvaluationOfActualSourcesAux E f D v domains actual regular).jet word z = 0 := by
  change complexIndependentJet word (f.eval v) (T.input z) = 0
  rw [zero, complexIndependentJet_zero_fun]
  rfl

/-- Transitions at absent labels of a re-evaluated layer jet vanish identically.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem layer_transition_absent (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (t : TransitionRequest m) (ht : t ∈ (layerRequestPlan X C hC A word R').working.transitions)
    (habs : labelAbsent (layerTree X C A word) t.sign
      ⟨t.band.castSucc, t.prefixValues⟩) :
    EventuallyInThreshold T fun K H =>
      ∃ U : UniformTransition T E' t H K,
        U.truncation = (layerRequestPlan X C hC A word R').truncation t ht := by
  classical
  let C₀ : PacketCore (FlagLift F) F n b := layerCore X C hC A word
  let P : PlannedPacketRequest C₀ R' := layerRequestPlan X C hC A word R'
  let label : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  have hlabelAbsent : labelAbsent (layerTree X C A word) t.sign label := habs
  have hlevel : label.1 ≠ 0 := by
    have hcopy := habs
    obtain ⟨i, hi, -⟩ := hcopy
    intro hz
    have hzero : t.band.val = 0 := by
      simpa [label] using congrArg Fin.val hz
    have hi' : i.val + 1 = t.band.val := by simpa [label] using hi
    omega
  have hchildren : C₀.tree.children t.sign t.band t.prefixValues = ∅ := by
    show (layerTree X C A word).children t.sign t.band t.prefixValues = ∅
    exact children_eq_empty_of_labelAbsent_supportPacketTree
      (layerExtractedArray X C A word) (layerExponentMonoid A)
      (layerExponentMonoid_prefixLeftFinite A) habs
  have hterms : (P.truncation t ht).terms = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hmem := ((P.truncation t ht).exact_terms a).mp ha
    rw [hchildren] at hmem
    exact hmem.1
  have hlist : (P.truncation t ht).terms.toList = [] := by
    simp [hterms]
  let f : PacketFormula C₀ :=
    PacketFormula.transition t.sign t.band t.prefixValues (P.truncation t ht).terms.toList
  let v : PacketAtom C₀ → ComplexSpace (n + k) → ℂ := fun _ _ => 0
  have hatoms : f.atoms = [PacketAtom.raw t.sign label] := by
    dsimp only [label]
    simp only [f, hlist, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.sum, PacketFormula.atoms, List.map_nil, List.foldr_nil, List.append_nil]
  have hraw : C₀.raw t.sign label = zeroLifted (FlagLift F) (n + k) := by
    show layerRaw Φ (layerChartData A) word (layerTree X C A word)
        (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
          (layerPrefixSmooth_chartData X C word A)) t.sign label =
      zeroLifted (FlagLift F) (n + k)
    unfold layerRaw
    rw [if_neg hlevel, if_pos hlabelAbsent]
  have hparents : (t.sign, label) ∈ P.working.labels := by
    have hinit : (t.sign, label) ∈ (buildInitialSourcePlan C₀ R').working.labels :=
      (buildInitialSourcePlan C₀ R').parent_requested t ht
    exact hinit
  apply eventuallyInThreshold_of_coverage window
  intro K H hK cover
  have domains : ∀ i a, a ∈ f.atoms →
      ((T.test i).admittedRegion H t.sign t.band .fringe) ⊆ a.domain (E' i) := by
    intro i a ha
    have ha' : a = PacketAtom.raw t.sign label := by
      simpa [hatoms, List.mem_singleton] using ha
    subst ha'
    intro _ hz
    exact transition_parent_domain (seed i) (E' i) (hE i).domain t hparents H (cover i) hz
  have actual : ∀ a ∈ f.atoms, ∀ r x,
      x ∈ a.function.domain r → a.function.value r x = v a x := by
    intro a ha r x _hx
    have ha' : a = PacketAtom.raw t.sign label := by
      simpa [hatoms, List.mem_singleton] using ha
    subst ha'
    exact lifted_value_eq_zero hraw r x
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
  refine
    ⟨{ truncation := P.truncation t ht
       truncation_terms := P.truncation_terms t ht
       evaluation := fun i => formulaEvaluationOfActualSourcesAux (E' i) f
         ((T.test i).admittedRegion H t.sign t.band .fringe) v (domains i) actual regular
       estimate := ?_ }, rfl⟩
  intro i word _hw z _hz
  rw [formulaEvaluationOfActualSourcesAux_zero (E' i) f
      ((T.test i).admittedRegion H t.sign t.band .fringe) v (domains i) actual regular
      formula_zero]
  rw [norm_zero]
  exact mul_nonneg hK (Real.exp_pos _).le

end Hilbert16.OneRateLayers
