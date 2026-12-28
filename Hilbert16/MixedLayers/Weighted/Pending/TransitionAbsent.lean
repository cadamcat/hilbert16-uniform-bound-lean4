import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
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
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ExpFlagLogarithms
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.LeafComponentRoom
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OneRateLayers.Pending.TransitionWindow
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget2
import Hilbert16.PacketDesign.ProductTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Transitions of a charge chart at absent labels and before the leading node
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private noncomputable def formulaEvaluationFromActualSources
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (f : PacketFormula C)
    (D : Set ℂ) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (domains : ∀ a ∈ f.atoms, D ⊆ a.domain E)
    (actual : ∀ a ∈ f.atoms, ∀ r x,
      x ∈ a.function.domain r → a.function.value r x = v a x)
    (regular : ∀ x, f.RegularAt v x) : FormulaEvaluation E f D := by
  classical
  refine {
    atom_domains := domains
    jet := fun word z => complexIndependentJet word (f.eval v) (T.input z)
    local_formula := ?_ }
  intro z hz
  let entries := f.atoms.toFinset
  let reps : ∀ a : entries,
      RepresentativeAt a.val.function ((a.val.evaluation E).lift) (T.input z) := fun a =>
    Classical.choose (show ∃ r : RepresentativeAt a.val.function
        ((a.val.evaluation E).lift) (T.input z), True from by
      have hdomain : D ⊆ a.val.domain E :=
        domains a.val (by simpa only [entries, List.mem_toFinset] using a.property)
      obtain ⟨W, r, hW, hzW, htag, hrep⟩ :=
        (a.val.evaluation E).locally_represented z (hdomain hz)
      have hpoint := hrep z ⟨hzW, hdomain hz⟩
      exact ⟨⟨r, hpoint.1, htag⟩, trivial⟩)
  let W := ⋂ a : entries, a.val.function.domain (reps a).representative
  have hW : IsOpen W := isOpen_iInter_of_finite fun a =>
    a.val.function.domain_open (reps a).representative
  have hzW : T.input z ∈ W := mem_iInter.mpr fun a => (reps a).contains
  refine ⟨W, v, hW, hzW, ?_, fun x _ => regular x, fun _ => rfl⟩
  intro a ha
  let a' : entries := ⟨a, by simpa only [entries, List.mem_toFinset] using ha⟩
  refine ⟨(reps a').representative, (reps a').same_lift, ?_, ?_⟩
  · intro x hx
    exact mem_iInter.mp hx a'
  · intro x hx
    exact (actual a ha (reps a').representative x (mem_iInter.mp hx a')).symm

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

private theorem supportPacketTree_children_empty_of_absent
    {m n : ℕ} {b : Space n} (array : PairedArray m n b)
    {S : Set (Retest.FlagExponent m)} (hS : Retest.PrefixLeftFinite S)
    (sign : Bool) (band : Fin m) (prefVals : Space band.val)
    (ha : labelAbsent (supportPacketTree array S hS) sign ⟨band.castSucc, prefVals⟩) :
    (supportPacketTree array S hS).children sign band prefVals = ∅ := by
  classical
  unfold labelAbsent at ha
  rcases ha with ⟨j, hj, hnot⟩
  have hjband : j.val + 1 = band.val := by
    simpa only [Fin.val_castSucc] using hj
  let q : Fin band.val := ⟨j.val, by omega⟩
  have hnot' : prefVals q ∉ (supportPacketTree array S hS).children sign j
      (fun i => prefVals ⟨i.val, by omega⟩) := by
    simpa [q] using hnot
  ext c
  constructor
  · intro hc
    change c ∈ PacketDesign.supportNext (Function.support (array sign).coeff ∪ S) band prefVals at hc
    rcases hc with ⟨ν, hν, hprefix, hvalue⟩
    have hshortPrefix : PacketLabel.takePrefix ν j =
        (fun i => prefVals ⟨i.val, by omega⟩) := by
      funext i
      let qi : Fin band.val := ⟨i.val, by omega⟩
      have hqi := congrFun hprefix qi
      simpa [PacketLabel.takePrefix, qi] using hqi
    have hlast : ν j = prefVals q := by
      have hq := congrFun hprefix q
      simpa [PacketLabel.takePrefix, q] using hq
    have hchild : prefVals q ∈ (supportPacketTree array S hS).children sign j
        (fun i => prefVals ⟨i.val, by omega⟩) := by
      change prefVals q ∈ PacketDesign.supportNext (Function.support (array sign).coeff ∪ S)
        j (fun i => prefVals ⟨i.val, by omega⟩)
      exact ⟨ν, hν, hshortPrefix, hlast⟩
    exact (hnot' hchild).elim
  · intro hc
    exact False.elim (by simpa using hc)

private theorem zeroLifted_value_eq_zero {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} (hg : g = zeroLifted Tag d)
    (r : g.Representative) (x : ComplexSpace d) : g.value r x = 0 := by
  subst hg
  rfl


/- Proof sketch. As `layer_transition_absent` (OneRateLayers/Pending/TransitionAbsent.lean): the tree is
`supportPacketTree array X.monoid _` (`MixedWeightedChart.jet`), an absent label has no children, so the plan truncation has no
terms and the formula is `raw - 0` with `raw = zeroLifted` (`mixedRaw`, second branch); build the evaluation with
`formulaEvaluationOfActualSources` and `v := 0`; the jet is `0 ≤ K * exp _`. -/
/-- Transitions at absent labels vanish.
Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem MixedWeightedChart.transition_absent (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (habs : labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩) :
    EventuallyInThreshold T fun K H =>
      ∃ U : UniformTransition T E' t H K, U.truncation = (X.plan array R').truncation t ht := by
  classical
  let label : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  have habs' : labelAbsent (supportPacketTree array X.monoid X.monoid_finite) t.sign label := by
    simpa [label, MixedWeightedChart.jet] using habs
  have hband_pos : 0 < t.band.val := by
    unfold labelAbsent at habs'
    rcases habs' with ⟨j, hj, _⟩
    have hj' : j.val + 1 = t.band.val := by
      simpa [label] using hj
    omega
  have hlabel_ne : label.1 ≠ 0 := by
    intro h
    have hval : t.band.val = 0 := by
      simpa [label] using congrArg Fin.val h
    omega
  have hchildren :
      (supportPacketTree array X.monoid X.monoid_finite).children t.sign t.band t.prefixValues = ∅ :=
    supportPacketTree_children_empty_of_absent array X.monoid_finite t.sign t.band t.prefixValues habs'
  have hchildrenCore :
      ((X.jet array).toCore X.nodes_pos).tree.children t.sign t.band t.prefixValues = ∅ := by
    change (supportPacketTree array X.monoid X.monoid_finite).children
      t.sign t.band t.prefixValues = ∅
    exact hchildren
  let Q := (X.plan array R').truncation t ht
  have hterms : Q.terms = ∅ := by
    ext c
    rw [Q.exact_terms c]
    simp [hchildrenCore]
  have hlist : Q.terms.toList = [] := by simp [hterms]
  have hraw : ((X.jet array).toCore X.nodes_pos).raw t.sign label =
      zeroLifted (FlagLift F) (n + k) := by
    change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
      X.prefixRaw t.sign label = _
    simp only [mixedRaw, if_neg hlabel_ne, if_pos habs']
  let f : PacketFormula ((X.jet array).toCore X.nodes_pos) :=
    PacketFormula.transition t.sign t.band t.prefixValues Q.terms.toList
  let v : PacketAtom ((X.jet array).toCore X.nodes_pos) → ComplexSpace (n + k) → ℂ :=
    fun _ _ => 0
  have hatoms : f.atoms = [PacketAtom.raw t.sign label] := by
    simp [f, hlist, label, PacketFormula.transition, PacketFormula.sub,
      PacketFormula.neg, PacketFormula.sum, PacketFormula.atoms]
  have hparent : (t.sign, label) ∈ (X.plan array R').working.labels := by
    have ht0 : t ∈ (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').working.transitions := by
      exact ht
    have hl := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').parent_requested t ht0
    change (t.sign, label) ∈ (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').working.labels
    exact hl
  apply eventuallyInThreshold_of_coverage window
  intro K H hK cover
  have domains : ∀ i a, a ∈ f.atoms →
      ((T.test i).admittedRegion H t.sign t.band .fringe) ⊆ a.domain (E' i) := by
    intro i a ha
    have ha' : a = PacketAtom.raw t.sign label := by
      simpa [hatoms] using ha
    subst a
    intro z hz
    exact transition_parent_domain (seed i) (E' i) (hE i).domain t hparent H (cover i) hz
  have actual : ∀ a ∈ f.atoms, ∀ r x,
      x ∈ a.function.domain r → a.function.value r x = v a x := by
    intro a ha r x hx
    have ha' : a = PacketAtom.raw t.sign label := by
      simpa [hatoms] using ha
    subst a
    change (((X.jet array).toCore X.nodes_pos).raw t.sign label).value r x = 0
    exact zeroLifted_value_eq_zero hraw r x
  have regular : ∀ x, f.RegularAt v x := by
    intro x
    simp [f, hlist, PacketFormula.transition, PacketFormula.sub,
      PacketFormula.neg, PacketFormula.RegularAt, PacketFormula.sum]
  have formula_zero : f.eval v = 0 := by
    funext x
    simp [f, hlist, v, PacketFormula.transition, PacketFormula.sub,
      PacketFormula.neg, PacketFormula.eval, PacketFormula.sum]
  refine ⟨{
    truncation := Q
    truncation_terms := (X.plan array R').truncation_terms t ht
    evaluation := fun i => formulaEvaluationFromActualSources (E' i) f
      ((T.test i).admittedRegion H t.sign t.band .fringe) v (domains i) actual regular
    estimate := ?_ }, rfl⟩
  intro i word hw z hz
  have hzero : (formulaEvaluationFromActualSources (E' i) f
      ((T.test i).admittedRegion H t.sign t.band .fringe) v (domains i) actual regular).jet word z = 0 := by
    unfold formulaEvaluationFromActualSources
    change complexIndependentJet word (f.eval v) ((T.test i).input z) = 0
    rw [formula_zero, complexIndependentJet_zero_local]
    rfl
  rw [hzero, norm_zero]
  exact mul_nonneg hK (Real.exp_pos _).le


end Hilbert16.MixedLayers
