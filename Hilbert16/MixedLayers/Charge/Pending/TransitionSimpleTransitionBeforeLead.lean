import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.Motion
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundAnalyticAtMixedCentralOuter
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundExistsJetBound
import Hilbert16.MixedLayers.Pending.MixedRawFacts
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
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private def exponentCoordinateHom : {q : ℕ} → Fin q → Retest.FlagExponent q →+ ℝ
  | 0, i => Fin.elim0 i
  | q + 1, i => Fin.cases
      { toFun := fun e => (ofLex e).1
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
      (fun j => (exponentCoordinateHom j).comp
        { toFun := fun e => (ofLex e).2
          map_zero' := rfl
          map_add' := fun _ _ => rfl }) i

private theorem exponentCoordinateHom_exponentCoordinates (i : Fin m) (e : Retest.FlagExponent m) :
    exponentCoordinateHom i e = exponentCoordinates m e i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
      | zero => rfl
      | succ i => exact ih i (ofLex e).2

private theorem exponentCoordinateHom_exponentOfCoordinates (i : Fin m) (ν : Space m) :
    exponentCoordinateHom i (exponentOfCoordinates m ν) = ν i := by
  rw [exponentCoordinateHom_exponentCoordinates]
  exact congrFun (exponentCoordinates_ofCoordinates m ν) i

private theorem complexIndependentJet_zero' {d : ℕ}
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

private theorem lifted_value_eq {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (heq : g = h) (r : g.Representative) :
    g.value r = h.value (heq ▸ r) := by
  cases heq
  rfl

/- Proof sketch. As `layer_transition_beforeLead` (OneRateLayers/Pending/TransitionBeforeLead.lean). Every exponent of the
support of `array = X.array` vanishes at the nodes `< mixedLeadNode A` (`X.array_before`, with `exponentOfCoordinates_coordinates`),
and so does every element of the monoid (its generators are presentation exponents, `X.exponent_before`;
`AddSubmonoid.closure_induction`). The label is present, so `t.prefixValues = 0`, `children = {0}`, the truncation terms are
`{0}`, and the raw function at `(band, 0)` and at the child `(band + 1, 0)` is `mixedCentral` (root branch or
`X.prefixRaw` with `band + 1 ≤ lead`; not terminal). With `exp 0 = 1` the formula evaluates to `central - central = 0`;
estimate `‖0‖ ≤ K * exp _`. -/
/-- Transitions before the leading node vanish.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem MixedChargeChart.transition_beforeLead (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (harray : array = X.array)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band < mixedLeadNode A) :
    EventuallyInThreshold T fun K H =>
      ∃ U : UniformTransition T E' t H K, U.truncation = (X.plan array R').truncation t ht := by
  classical
  let Core := (X.jet array).toCore X.nodes_pos
  let tree := (X.jet array).tree
  let parent : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  let child : PacketLabel m := PacketLabel.child t.band t.prefixValues 0
  let Q := (X.plan array R').truncation t ht
  let f : PacketFormula Core :=
    PacketFormula.transition t.sign t.band t.prefixValues Q.terms.toList
  let central : ComplexSpace (n + k) → ℂ :=
    fun x => mixedComplexJet X.passage C word (X.data.point x)

  have hmonoid_before : ∀ e ∈ X.monoid, ∀ l : Fin m, l < mixedLeadNode A →
      exponentCoordinateHom l e = 0 := by
    intro e he l hl
    change e ∈ AddSubmonoid.closure _ at he
    induction he using AddSubmonoid.closure_induction with
    | mem e he =>
        rcases he with ⟨ν, hν, hnonneg, s, rfl⟩
        rw [exponentCoordinateHom_exponentOfCoordinates]
        exact X.exponent_before ν hnonneg s l hl
    | zero => simp
    | add e₁ e₂ he₁ he₂ h₁ h₂ => simp [h₁, h₂]

  have hexponent_before : ∀ ν : Space m,
      exponentOfCoordinates m ν ∈ Function.support ((array t.sign).coeff) ∪ X.monoid →
      ∀ l : Fin m, l < mixedLeadNode A → ν l = 0 := by
    intro ν hν l hl
    have hcoord : exponentCoordinateHom l (exponentOfCoordinates m ν) = 0 := by
      have hν' : exponentOfCoordinates m ν ∈ Function.support ((array t.sign).coeff) ∨
          exponentOfCoordinates m ν ∈ X.monoid := by
        simpa only [Set.mem_union] using hν
      rcases hν' with hs | hm
      · have hcoeff : ((array t.sign).coeff (exponentOfCoordinates m ν)) ≠ 0 := by
          simpa only [Function.mem_support] using hs
        have hcoeff' : (X.array t.sign).coeff (exponentOfCoordinates m ν) ≠ 0 := by
          simpa only [harray] using hcoeff
        have hbefore := X.array_before t.sign ν hcoeff' l hl
        rw [exponentCoordinateHom_exponentOfCoordinates]
        exact hbefore
      · exact hmonoid_before _ hm l hl
    rw [exponentCoordinateHom_exponentOfCoordinates] at hcoord
    exact hcoord

  have hprefix : t.prefixValues = 0 := by
    by_cases hband0 : t.band.val = 0
    · apply funext
      intro i
      exact (Fin.elim0 (show Fin 0 from by simpa [hband0] using i))
    · let j : Fin m := ⟨t.band.val - 1, by have := t.band.isLt; omega⟩
      have hjlt : j.val < t.band.val := by dsimp [j]; omega
      have hj_succ : j.val + 1 = t.band.val := by dsimp [j]; omega
      have hjlead : j < mixedLeadNode A := by
        apply Fin.lt_iff_val_lt_val.mpr
        have hbandval : t.band.val < (mixedLeadNode A).val := Fin.lt_iff_val_lt_val.mp hj
        dsimp [j]
        omega
      let α : Space j.val := fun i => t.prefixValues ⟨i.val, lt_trans i.isLt hjlt⟩
      have hlast : t.prefixValues ⟨j.val, hjlt⟩ ∈ tree.children t.sign j α := by
        by_contra hnot
        apply hpres
        refine ⟨j, ?_, ?_⟩
        · simpa [parent] using hj_succ
        · simpa [parent, j, α] using hnot
      change t.prefixValues ⟨j.val, hjlt⟩ ∈
        PacketDesign.supportNext (Function.support ((array t.sign).coeff) ∪ X.monoid) j α at hlast
      rcases hlast with ⟨ν, hν, hpref, hνlast⟩
      have hνbefore : ∀ l : Fin m, l < mixedLeadNode A → ν l = 0 := by
        intro l hl
        exact hexponent_before ν hν l hl
      apply funext
      intro i
      by_cases hi : i.val = j.val
      · have hij : i = ⟨j.val, hjlt⟩ := Fin.ext hi
        rw [hij]
        calc
          t.prefixValues ⟨j.val, hjlt⟩ = ν j := hνlast.symm
          _ = 0 := hνbefore j hjlead
      · have hij : i.val < j.val := by
          have hi' := i.isLt
          omega
        have hprefi := congrFun hpref ⟨i.val, hij⟩
        have hνi : ν ⟨i.val, lt_trans i.isLt t.band.isLt⟩ = t.prefixValues i := by
          simpa [PacketLabel.takePrefix, α] using hprefi
        rw [← hνi]
        have hiLead : (⟨i.val, lt_trans i.isLt t.band.isLt⟩ : Fin m) < mixedLeadNode A := by
          apply Fin.lt_iff_val_lt_val.mpr
          exact lt_trans (lt_trans hij hjlt) (Fin.lt_iff_val_lt_val.mp hj)
        exact hνbefore ⟨i.val, lt_trans i.isLt t.band.isLt⟩ hiLead

  have hchildren : tree.children t.sign t.band t.prefixValues = {0} := by
    apply Set.ext
    intro c
    constructor
    · intro hc
      change c ∈ PacketDesign.supportNext (Function.support ((array t.sign).coeff) ∪ X.monoid)
        t.band t.prefixValues at hc
      rcases hc with ⟨ν, hν, hpref, hνband⟩
      calc
        c = ν t.band := hνband.symm
        _ = 0 := hexponent_before ν hν t.band hj
    · intro hc
      have hc0 : c = 0 := by simpa using hc
      subst c
      change (0 : ℝ) ∈ PacketDesign.supportNext
        (Function.support ((array t.sign).coeff) ∪ X.monoid) t.band t.prefixValues
      refine ⟨0, ?_, ?_, ?_⟩
      · right
        change exponentOfCoordinates m (0 : Space m) ∈ AddSubmonoid.closure _
        rw [exponentOfCoordinates_zero]
        exact AddSubmonoid.zero_mem _
      · rw [hprefix]
        funext i
        rfl
      · simp

  have hzerochild : (0 : ℝ) ∈ tree.children t.sign t.band t.prefixValues := by
    rw [hchildren]
    simp

  have hcut : 0 < Q.cutoff := by
    change 0 < max 0 t.budget + 1
    have hmax : (0 : ℝ) ≤ max 0 t.budget := le_max_left _ _
    linarith

  have hterms : Q.terms = {0} := by
    apply Finset.ext
    intro c
    constructor
    · intro hc
      have hmem := (Q.exact_terms c).mp hc
      change c ∈ tree.children t.sign t.band t.prefixValues ∧ c < Q.cutoff at hmem
      rw [hchildren] at hmem
      simpa using hmem.1
    · intro hc
      have hc0 : c = 0 := by simpa using hc
      subst c
      exact (Q.exact_terms 0).mpr ⟨hzerochild, hcut⟩

  have hparent_present : ¬ labelAbsent tree t.sign parent := by
    simpa [parent] using hpres
  have hparent_present_raw :
      ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite) t.sign parent := by
    change ¬ labelAbsent (X.jet array).tree t.sign parent
    exact hparent_present

  have hleadval : t.band.val < (mixedLeadNode A).val := Fin.lt_iff_val_lt_val.mp hj
  have hparent_raw : Core.raw t.sign parent = mixedCentral X.passage X.data word := by
    change mixedRaw (mixedCentral X.passage X.data word)
      (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw t.sign parent = _
    by_cases hroot : parent.1 = 0
    · unfold mixedRaw
      rw [if_pos hroot]
    · have hlast : parent.1 ≠ Fin.last m := ne_of_lt (Fin.castSucc_lt_last t.band)
      have hband : parent.1.val ≤ (mixedLeadNode A).val := by
        simp [parent]
        omega
      unfold mixedRaw
      rw [if_neg hroot, if_neg hparent_present_raw, dif_neg hlast]
      unfold MixedChargeChart.prefixRaw
      rw [if_pos hband]

  have hchild_present : ¬ labelAbsent tree t.sign child := by
    intro h
    rcases h with ⟨j, hjlabel, hnot⟩
    have hjband : j = t.band := Fin.ext (by
      simp [child, PacketLabel.child] at hjlabel
      omega)
    subst j
    have hlast : child.2 ⟨t.band.val, by omega⟩ = 0 := by
      change (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1))
        (Fin.last t.band.val) = 0
      simp [Fin.snoc_last]
    have hprefix :
        (fun i : Fin t.band.val =>
          (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) (Fin.castSucc i)) =
            t.prefixValues := by
      funext i
      change (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1))
        (Fin.castSucc i) = t.prefixValues i
      simp [Fin.snoc_castSucc]
    have hnot' : (0 : ℝ) ∉ tree.children t.sign t.band t.prefixValues := by
      change (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1))
          (Fin.last t.band.val) ∉ tree.children t.sign t.band
        (fun i : Fin t.band.val =>
          (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) (Fin.castSucc i)) at hnot
      simpa only [Fin.snoc_last, hprefix] using hnot
    exact hnot' hzerochild
  have hchild_present_raw :
      ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite) t.sign child := by
    change ¬ labelAbsent (X.jet array).tree t.sign child
    exact hchild_present

  have hchild_raw : Core.raw t.sign child = mixedCentral X.passage X.data word := by
    change mixedRaw (mixedCentral X.passage X.data word)
      (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw t.sign child = _
    have hroot : child.1 ≠ 0 := by
      intro h
      have hv : t.band.val + 1 = 0 := by
        simpa [child, PacketLabel.child] using congrArg Fin.val h
      omega
    have hlast : child.1 ≠ Fin.last m := by
      intro h
      have hv := congrArg Fin.val h
      simp [child, PacketLabel.child] at hv
      have hleadval' : (mixedLeadNode A).val < m := (mixedLeadNode A).isLt
      omega
    have hband : child.1.val ≤ (mixedLeadNode A).val := by
      simp [child, PacketLabel.child]
      omega
    unfold mixedRaw
    rw [if_neg hroot, if_neg hchild_present_raw, dif_neg hlast]
    unfold MixedChargeChart.prefixRaw
    rw [if_pos hband]

  have hparent_label : (t.sign, parent) ∈ (X.plan array R').working.labels := by
    change (t.sign, parent) ∈
      (buildInitialSourcePlan Core R').working.labels
    apply (buildInitialSourcePlan Core R').parent_requested t
    change t ∈ (X.plan array R').working.transitions at ht
    exact ht

  let parentAtom : PacketAtom Core := .raw t.sign parent
  let childAtom : PacketAtom Core := .raw t.sign child
  let logAtom : PacketAtom Core := .logarithm t.sign t.band t.band
  have hzeroTerm : (0 : ℝ) ∈ Q.terms := by
    rw [hterms]
    simp

  have atomsExact : ∀ a, a ∈ f.atoms →
      a = parentAtom ∨ a = logAtom ∨ a = childAtom := by
    intro a ha
    have hcases : a = PacketAtom.raw t.sign parent ∨
        a = PacketAtom.logarithm t.sign t.band t.band ∨
        a = PacketAtom.raw t.sign child := by
      simpa [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
        PacketFormula.atoms, PacketFormula.sum, hterms, child] using ha
    simpa [parentAtom, childAtom, logAtom] using hcases

  have atoms : ∀ a, a ∈ f.atoms →
      a = PacketAtom.raw t.sign parent ∨
        ∃ γ ∈ Q.terms, a = PacketAtom.logarithm t.sign t.band t.band ∨
          a = PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues γ) := by
    intro a ha
    rcases atomsExact a ha with hp | hl | hc
    · exact Or.inl (by simpa [parentAtom] using hp)
    · exact Or.inr ⟨0, hzeroTerm, Or.inl (by simpa [logAtom] using hl)⟩
    · exact Or.inr ⟨0, hzeroTerm, Or.inr (by simpa [childAtom, child] using hc)⟩

  apply eventuallyInThreshold_of_coverage window
  intro K' H hK' cover
  have domains : ∀ i a, a ∈ f.atoms →
      ((T.test i).admittedRegion H t.sign t.band .fringe) ⊆ a.domain (E' i) := by
    intro i a ha
    rcases atoms a ha with rfl | ⟨γ, hγ, rfl | rfl⟩
    · intro z hz
      exact transition_parent_domain (seed i) (E' i) (hE i).domain t hparent_label H (cover i) hz
    · intro z hz
      exact hz.1.1
    · exact transition_child_domain (seed i) (E' i) (hE i).domain t γ ((X.plan array R').child_use t ht γ hγ) H (cover i)

  have memParent : PacketAtom.raw t.sign parent ∈ f.atoms := by
    change PacketAtom.raw t.sign parent ∈
      (PacketFormula.transition t.sign t.band t.prefixValues Q.terms.toList).atoms
    simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms, List.mem_append, List.mem_singleton]
    exact Or.inl rfl
  have memLog : PacketAtom.logarithm t.sign t.band t.band ∈ f.atoms := by
    simp [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms, PacketFormula.sum, hterms]
  have memChild : PacketAtom.raw t.sign child ∈ f.atoms := by
    simp [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms, PacketFormula.sum, hterms, child]

  let formulaEvaluations : ∀ i, FormulaEvaluation (E' i) f
      ((T.test i).admittedRegion H t.sign t.band .fringe) := by
    intro i
    refine {
      atom_domains := domains i
      jet := fun _ _ => 0
      local_formula := ?_ }
    intro z hz
    let rParent := Classical.choose ((parentAtom.evaluation (E' i)).sample_representative
      (domains i parentAtom (by simpa [parentAtom] using memParent) hz))
    let rLog := Classical.choose ((logAtom.evaluation (E' i)).sample_representative
      (domains i logAtom (by simpa [logAtom] using memLog) hz))
    let rChild := Classical.choose ((childAtom.evaluation (E' i)).sample_representative
      (domains i childAtom (by simpa [childAtom] using memChild) hz))
    let W : Set (ComplexSpace (n + k)) :=
      parentAtom.function.domain rParent.representative ∩
        (logAtom.function.domain rLog.representative ∩
          childAtom.function.domain rChild.representative)
    let v : PacketAtom Core → ComplexSpace (n + k) → ℂ
      | .raw _ _ => central
      | .logarithm _ _ _ => fun x => logAtom.function.value rLog.representative x
      | _ => 0
    have hopen : IsOpen W :=
      parentAtom.function.domain_open rParent.representative |>.inter
        (logAtom.function.domain_open rLog.representative |>.inter
          (childAtom.function.domain_open rChild.representative))
    have hinput : (T.test i).input z ∈ W :=
      ⟨rParent.contains, rLog.contains, rChild.contains⟩
    have hparent_value (x : ComplexSpace (n + k)) :
        parentAtom.function.value rParent.representative x = central x := by
      change (Core.raw t.sign parent).value rParent.representative x = central x
      have hvalue := congrFun (lifted_value_eq hparent_raw rParent.representative) x
      rw [hvalue]
      simp [central, mixedCentral, ExactZeroCharts.holomorphicLiftedFunction]
    have hchild_value (x : ComplexSpace (n + k)) :
        childAtom.function.value rChild.representative x = central x := by
      change (Core.raw t.sign child).value rChild.representative x = central x
      have hvalue := congrFun (lifted_value_eq hchild_raw rChild.representative) x
      rw [hvalue]
      simp [central, mixedCentral, ExactZeroCharts.holomorphicLiftedFunction]
    have hparent_v : v (PacketAtom.raw t.sign parent) = central := by
      funext x
      rfl
    have hchild_v : v (PacketAtom.raw t.sign child) = central := by
      funext x
      rfl
    have heval : f.eval v = 0 := by
      funext x
      simp [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
        PacketFormula.eval, PacketFormula.sum, hterms, v]
    have hrep : ∀ a, a ∈ f.atoms → ∃ r' : a.function.Representative,
        a.function.tag r' = (a.evaluation (E' i)).lift ∧ W ⊆ a.function.domain r' ∧
          Set.EqOn (v a) (a.function.value r') W := by
      intro a ha
      rcases atomsExact a ha with hp | hl | hc
      · subst a
        refine ⟨rParent.representative, rParent.same_lift, ?_, ?_⟩
        · intro x hx
          exact hx.1
        · intro x hx
          simp [v, parentAtom, childAtom, logAtom, hparent_value]
      · subst a
        refine ⟨rLog.representative, rLog.same_lift, ?_, ?_⟩
        · intro x hx
          exact hx.2.1
        · intro x hx
          simp [v, parentAtom, childAtom, logAtom]
      · subst a
        refine ⟨rChild.representative, rChild.same_lift, ?_, ?_⟩
        · intro x hx
          exact hx.2.2
        · intro x hx
          simp [v, parentAtom, childAtom, logAtom, hchild_value]
    have hregular : ∀ x ∈ W, f.RegularAt v x := by
      intro x hx
      simp [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
        PacketFormula.RegularAt, PacketFormula.sum, hterms]
    refine ⟨W, v, hopen, hinput, hrep, hregular, ?_⟩
    intro word'
    change (0 : ℂ) = complexIndependentJet word' (f.eval v) ((T.test i).input z)
    rw [heval, complexIndependentJet_zero']
    rfl

  have hjet0 : ∀ i word' z, (formulaEvaluations i).jet word' z = 0 := by
    intro i word' z
    simp [formulaEvaluations]
  refine ⟨{
    truncation := Q
    truncation_terms := (X.plan array R').truncation_terms t ht
    evaluation := formulaEvaluations
    estimate := ?_
  }, rfl⟩
  intro i word' hw z hz
  rw [hjet0, norm_zero]
  exact mul_nonneg hK' (Real.exp_pos _).le

end Hilbert16.MixedLayers
