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
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedRawFacts
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.MixedLayers.Weighted.Pending.TransitionAbsent
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.ChartResponse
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
import Hilbert16.OneRateLayers.PlanRoom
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

private theorem weighted_exponentCoordinates_add (m : ℕ) (x y : Retest.FlagExponent m) :
    exponentCoordinates m (x + y) = exponentCoordinates m x + exponentCoordinates m y := by
  induction m with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ m ih =>
    have hhead : (ofLex (x + y)).1 = (ofLex x).1 + (ofLex y).1 := rfl
    have htail : (ofLex (x + y)).2 = (ofLex x).2 + (ofLex y).2 := rfl
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [exponentCoordinates, Fin.cons_zero, Pi.add_apply, hhead]
    · intro i
      simp only [exponentCoordinates, Fin.cons_succ, Pi.add_apply, htail, ih]

private theorem weighted_exponentCoordinates_zero (m : ℕ) :
    exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
  have h := weighted_exponentCoordinates_add m (0 : Retest.FlagExponent m) 0
  have hz : exponentCoordinates m 0 + 0 = exponentCoordinates m 0 + exponentCoordinates m 0 := by
    simpa only [add_zero] using h
  have hzero : (0 : Space m) = exponentCoordinates m 0 := add_left_cancel hz
  exact hzero.symm

private theorem MixedWeightedChart.monoid_coordinate_before
    (X : MixedWeightedChart word A) {e : Retest.FlagExponent m}
    (he : e ∈ X.monoid) (l : Fin m) (hl : l < X.lead) :
    exponentCoordinates m e l = 0 := by
  change e ∈ AddSubmonoid.closure {e | ∃ ν ∈ X.chargeSet, ∃ hν : 0 ≤ ν, ∃ t,
    e = exponentOfCoordinates m ((X.basePres ν hν).exponent t)} at he
  induction he using AddSubmonoid.closure_induction with
  | mem e he =>
    rcases he with ⟨ν, hνset, hν, t, rfl⟩
    simpa only [exponentCoordinates_ofCoordinates] using X.exponent_before ν hν t l hl
  | zero => simp [weighted_exponentCoordinates_zero]
  | add e₁ e₂ he₁ he₂ ih₁ ih₂ =>
    rw [weighted_exponentCoordinates_add]
    simp only [Pi.add_apply]
    rw [ih₁, ih₂]
    simp

private theorem transition_complexIndependentJet_zero {N : ℕ}
    (word : List (ComplexDerivativeSlot N)) (x : ComplexSpace N) :
    complexIndependentJet word (fun _ => (0 : ℂ)) x = 0 := by
  induction word generalizing x with
  | nil => rfl
  | cons slot rest ih =>
    simp only [complexIndependentJet]
    rw [show complexIndependentJet rest (fun _ => (0 : ℂ)) = fun _ => 0 from funext ih]
    simp

private theorem liftedFunction_value_cast {Tag : Type} {N : ℕ}
    {g g' : LiftedFunction Tag N} (h : g = g') (r : g.Representative)
    (x : ComplexSpace N) : g.value r x = g'.value (h ▸ r) x := by
  cases h
  rfl


/- Proof sketch. As `layer_transition_beforeLead` (OneRateLayers/Pending/TransitionBeforeLead.lean). Every exponent of the
support of `array = X.array` vanishes at the nodes `< X.lead` (`X.array_before`, with `exponentOfCoordinates_coordinates`),
and so does every element of the monoid (its generators are presentation exponents, `X.exponent_before`;
`AddSubmonoid.closure_induction`). The label is present, so `t.prefixValues = 0`, `children = {0}`, the truncation terms are
`{0}`, and the raw function at `(band, 0)` and at the child `(band + 1, 0)` is `X.centralLifted` (root branch or
`X.prefixRaw` with `band + 1 ≤ lead`; not terminal). With `exp 0 = 1` the formula evaluates to `central - central = 0`;
estimate `‖0‖ ≤ K * exp _`. -/
/-- Transitions before the leading node vanish.
Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem MixedWeightedChart.transition_beforeLead (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (harray : array = X.array)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band < X.lead) :
    EventuallyInThreshold T fun K H =>
      ∃ U : UniformTransition T E' t H K, U.truncation = (X.plan array R').truncation t ht := by
  classical
  let core := (X.jet array).toCore X.nodes_pos
  let tree := (X.jet array).tree
  let label : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  have hbefore (ν : Space m)
      (hν : exponentOfCoordinates m ν ∈ Function.support (array t.sign).coeff ∪ X.monoid) :
      ∀ l : Fin m, l < X.lead → ν l = 0 := by
    intro l hl
    rcases hν with hsupport | hmonoid
    · change (array t.sign).coeff (exponentOfCoordinates m ν) ≠ 0 at hsupport
      have hcoeff : (X.array t.sign).coeff (exponentOfCoordinates m ν) ≠ 0 := by
        rw [← harray]
        exact hsupport
      exact X.array_before t.sign ν hcoeff l hl
    · have hcoord := X.monoid_coordinate_before hmonoid l hl
      simpa using hcoord
  have hpres' : ¬ labelAbsent tree t.sign label := by
    simpa only [tree, label] using hpres
  have hprefix : t.prefixValues = 0 := by
    funext i
    by_cases hband0 : t.band.val = 0
    · exact False.elim (by have hi := i.isLt; omega)
    · let j : Fin m := ⟨t.band.val - 1, by omega⟩
      have hjlt : j.val < t.band.val := by dsimp [j]; omega
      let lastI : Fin t.band.val := ⟨j.val, hjlt⟩
      let α : Space j.val := fun q => label.2 ⟨q.val, q.isLt.trans hjlt⟩
      have hlen : j.val + 1 = label.1.val := by
        change j.val + 1 = t.band.val
        dsimp [j]
        omega
      have hmem : label.2 lastI ∈ tree.children t.sign j α := by
        by_contra hnot
        apply hpres'
        unfold labelAbsent
        refine ⟨j, hlen, ?_⟩
        simpa [label, lastI, α, PacketLabel.takePrefix] using hnot
      change label.2 lastI ∈
        PacketDesign.supportNext (Function.support (array t.sign).coeff ∪ X.monoid) j α at hmem
      rcases hmem with ⟨ν, hν, htake, hlast⟩
      have hνbefore := hbefore ν hν
      let l : Fin m := ⟨i.val, by omega⟩
      have hle : i.val ≤ j.val := by dsimp [j]; omega
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · let q : Fin j.val := ⟨i.val, hlt⟩
        have hq := congrFun htake q
        have hcoordinate : ν l = t.prefixValues i := by
          simpa [PacketLabel.takePrefix, α, label, l, q] using hq
        calc
          t.prefixValues i = ν l := hcoordinate.symm
          _ = 0 := hνbefore l (by
            have hli : l < X.lead := by
              apply Fin.lt_iff_val_lt_val.mpr
              dsimp [l]
              exact Nat.lt_trans i.isLt (Fin.lt_iff_val_lt_val.mp hj)
            exact hli)
      · have hi : i = lastI := Fin.ext heq
        subst i
        have hl : l = j := Fin.ext rfl
        have hlastcoord : ν l = t.prefixValues lastI := by
          simpa [label, lastI, l, hl] using hlast
        have hjlead : j < X.lead := by
          apply Fin.lt_iff_val_lt_val.mpr
          dsimp [j]
          omega
        calc
          t.prefixValues lastI = ν l := hlastcoord.symm
          _ = 0 := hνbefore l (by rw [hl]; exact hjlead)
  have hzeroChild : (0 : ℝ) ∈ tree.children t.sign t.band 0 := by
    change (0 : ℝ) ∈ PacketDesign.supportNext
      (Function.support (array t.sign).coeff ∪ X.monoid) t.band 0
    refine ⟨0, ?_, ?_, ?_⟩
    · rw [exponentOfCoordinates_zero]
      exact Or.inr (by
        change (0 : Retest.FlagExponent m) ∈ AddSubmonoid.closure _
        exact AddSubmonoid.zero_mem _)
    · ext i
      simp [PacketLabel.takePrefix]
    · simp
  have hchildrenZero : tree.children t.sign t.band 0 = {0} := by
    apply Set.ext
    intro a₀
    constructor
    · intro ha
      change a₀ ∈ PacketDesign.supportNext
        (Function.support (array t.sign).coeff ∪ X.monoid) t.band 0 at ha
      rcases ha with ⟨ν, hν, _, hνa⟩
      have hz := hbefore ν hν t.band hj
      have : a₀ = 0 := hνa.symm.trans hz
      simpa [this]
    · intro ha
      have : a₀ = 0 := Set.mem_singleton_iff.mp ha
      subst a₀
      exact hzeroChild
  have hchildren : tree.children t.sign t.band t.prefixValues = {0} := by
    simpa [hprefix] using hchildrenZero
  have hzeroChildActual : (0 : ℝ) ∈ tree.children t.sign t.band t.prefixValues := by
    simpa [hprefix] using hzeroChild
  let Q := sourcePrefixTruncation tree t.sign t.band t.prefixValues t.budget
  have hcut : 0 < Q.cutoff := by
    change 0 < max 0 t.budget + 1
    have h := le_max_left 0 t.budget
    linarith
  have hterms : Q.terms = {0} := by
    apply Finset.ext
    intro a₀
    constructor
    · intro ha
      have hchild := (Q.exact_terms a₀).mp ha |>.1
      change a₀ ∈ tree.children t.sign t.band t.prefixValues at hchild
      rw [hchildren] at hchild
      exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp hchild)
    · intro ha
      have ha0 : a₀ = 0 := Finset.mem_singleton.mp ha
      subst a₀
      have hzeroQ : (0 : ℝ) ∈ Q.terms := by
        apply (Q.exact_terms 0).mpr
        constructor
        · change (0 : ℝ) ∈ tree.children t.sign t.band t.prefixValues
          exact hzeroChildActual
        · exact hcut
      exact hzeroQ
  have htermsList : Q.terms.toList = [0] := by simp [hterms]
  have hparent : core.raw t.sign label = X.centralLifted := by
    change mixedRaw X.centralLifted tree X.prefixRaw t.sign label = X.centralLifted
    by_cases hroot : label.1 = 0
    · simp [mixedRaw, hroot]
    · have hnotlast : label.1 ≠ Fin.last m := by
        intro h
        have hv := congrArg Fin.val h
        simp [label] at hv
        omega
      have hlead : label.1.val ≤ X.lead.val := by
        simp [label]
        exact Nat.le_of_lt hj
      have hprefixRaw : X.prefixRaw t.sign label = X.centralLifted := by
        unfold MixedWeightedChart.prefixRaw
        rw [if_pos hlead]
      rw [mixedRaw, if_neg hroot, if_neg hpres', dif_neg hnotlast]
      exact hprefixRaw
  have hchildPresent0 : ¬ labelAbsent tree t.sign (PacketLabel.child t.band 0 0) := by
    intro habs
    rcases habs with ⟨j, hjlen, hnot⟩
    have hj : j = t.band := Fin.ext (by
      simp [PacketLabel.child] at hjlen
      omega)
    subst j
    have hnot' : (0 : ℝ) ∉ tree.children t.sign t.band 0 := by
      let snoc : Space (t.band.val + 1) := Fin.snoc (0 : Space t.band.val) 0
      have hlast : snoc (Fin.last t.band.val) = 0 := by simp [snoc]
      have hprefix : (fun i : Fin t.band.val => snoc (Fin.castSucc i)) = 0 := by
        funext i
        simp [snoc]
      change snoc (Fin.last t.band.val) ∉
        tree.children t.sign t.band (fun i : Fin t.band.val => snoc (Fin.castSucc i)) at hnot
      rw [hlast, hprefix] at hnot
      exact hnot
    exact hnot' hzeroChild
  have hchild0 : core.raw t.sign (PacketLabel.child t.band 0 0) = X.centralLifted := by
    change mixedRaw X.centralLifted tree X.prefixRaw t.sign (PacketLabel.child t.band 0 0) =
      X.centralLifted
    have hroot : (PacketLabel.child t.band 0 0).1 ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      simp [PacketLabel.child] at hv
    have hnotlast : (PacketLabel.child t.band 0 0).1 ≠ Fin.last m := by
      intro h
      have hv := congrArg Fin.val h
      simp [PacketLabel.child] at hv
      have hbandlead : t.band.val < X.lead.val := Fin.lt_iff_val_lt_val.mp hj
      have hleadlt := X.lead.isLt
      omega
    have hlead : (PacketLabel.child t.band 0 0).1.val ≤ X.lead.val := by
      simp [PacketLabel.child]
      have h := hj
      simp only [Fin.lt_iff_val_lt_val] at h
      omega
    have hprefixRaw : X.prefixRaw t.sign (PacketLabel.child t.band 0 0) = X.centralLifted := by
      unfold MixedWeightedChart.prefixRaw
      rw [if_pos hlead]
    rw [mixedRaw, if_neg hroot, if_neg hchildPresent0, dif_neg hnotlast]
    exact hprefixRaw
  let childLabel := PacketLabel.child t.band t.prefixValues 0
  have hchildPresent : ¬ labelAbsent tree t.sign childLabel := by
    simpa [childLabel, hprefix] using hchildPresent0
  have hchild : core.raw t.sign childLabel = X.centralLifted := by
    simpa [childLabel, hprefix] using hchild0
  let parentAtom : PacketAtom core := .raw t.sign label
  let logAtom : PacketAtom core := .logarithm t.sign t.band t.band
  let childAtom : PacketAtom core := .raw t.sign childLabel
  let initial := buildInitialSourcePlan core R'
  have htR : t ∈ R'.transitions := by
    change t ∈ R'.transitions at ht
    exact ht
  have hparentLabel : (t.sign, label) ∈ (X.plan array R').working.labels := by
    have h := initial.parent_requested t htR
    simpa only [MixedWeightedChart.plan, raisePlanJetOrder, fitPlanRoom, shrinkPlanRoom] using h
  have hzeroTerm : (0 : ℝ) ∈ Q.terms := by simp [hterms]
  apply eventuallyInThreshold_of_coverage window
  intro K₁ H hK cover
  have hparentDomain (i : ι) :
      ((T.test i).admittedRegion H t.sign t.band .fringe) ⊆ (E' i).domain t.sign label := by
    intro z hz
    exact transition_parent_domain (seed i) (E' i) (hE i).domain t hparentLabel H (cover i) hz
  have hchildDomain (i : ι) :
      ((T.test i).admittedRegion H t.sign t.band .fringe) ⊆
        (E' i).domain t.sign childLabel := by
    exact transition_child_domain (seed i) (E' i) (hE i).domain t 0
      ((X.plan array R').child_use t ht 0 hzeroTerm) H (cover i)
  let f : PacketFormula core :=
    PacketFormula.transition t.sign t.band t.prefixValues Q.terms.toList
  have hatoms : f.atoms = [parentAtom, logAtom, childAtom] := by
    simp [f, htermsList, hprefix, label, childLabel, parentAtom, logAtom, childAtom, PacketFormula.transition,
      PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms, PacketFormula.sum]
  have atom_mem (a₀ : PacketAtom core) (ha : a₀ ∈ f.atoms) :
      a₀ = parentAtom ∨ a₀ = logAtom ∨ a₀ = childAtom := by
    simpa [hatoms] using ha
  have formula_zero (v : PacketAtom core → ComplexSpace (n + k) → ℂ)
      (hparentV : v parentAtom = X.centralValue) (hchildV : v childAtom = X.centralValue) :
      f.eval v = 0 := by
    have hp : v (PacketAtom.raw t.sign label) = X.centralValue := by
      simpa [parentAtom] using hparentV
    have hc : v (PacketAtom.raw t.sign childLabel) = X.centralValue := by
      simpa [childAtom] using hchildV
    funext x
    simp [f, htermsList, label, childLabel, PacketFormula.transition,
      PacketFormula.sub, PacketFormula.neg, PacketFormula.eval, PacketFormula.sum,
      hp, hc]
  let evaluation : ∀ i, FormulaEvaluation (E' i) f
      ((T.test i).admittedRegion H t.sign t.band .fringe) := fun i => by
    refine {
      atom_domains := ?_
      jet := fun _ _ => 0
      local_formula := ?_ }
    · intro a₀ ha
      rcases atom_mem a₀ ha with rfl | rfl | rfl
      · exact hparentDomain i
      · exact fun _ hz => hz.1.1
      · exact hchildDomain i
    · intro z hz
      have hzroom : z ∈ ((T.test i).geometry.room t.sign t.band).domain := hz.1.1
      obtain ⟨Wp, rp, hWp, hzp, htagp, hlocp⟩ :=
        (E' i).raw t.sign label |>.locally_represented z ((hparentDomain i) hz)
      obtain ⟨Wc, rc, hWc, hzc, htagc, hlocc⟩ :=
        (E' i).raw t.sign childLabel |>.locally_represented z
          ((hchildDomain i) hz)
      obtain ⟨Wl, rl, hWl, hzl, htagl, hlocl⟩ :=
        (E' i).logarithm t.sign t.band t.band |>.locally_represented z hzroom
      let W := parentAtom.function.domain rp ∩ logAtom.function.domain rl ∩ childAtom.function.domain rc
      let v : PacketAtom core → ComplexSpace (n + k) → ℂ := fun a₀ x =>
        if ha : a₀ = logAtom then logAtom.function.value rl x else X.centralValue x
      have hvalp : ∀ x, parentAtom.function.value rp x = X.centralValue x := by
        intro x
        calc
          parentAtom.function.value rp x = X.centralLifted.value (hparent ▸ rp) x :=
            liftedFunction_value_cast hparent rp x
          _ = X.centralValue x := by
            simp [MixedWeightedChart.centralLifted, ExactZeroCharts.holomorphicLiftedFunction]
      have hvalc : ∀ x, childAtom.function.value rc x = X.centralValue x := by
        intro x
        calc
          childAtom.function.value rc x = X.centralLifted.value (hchild ▸ rc) x :=
            liftedFunction_value_cast hchild rc x
          _ = X.centralValue x := by
            simp [MixedWeightedChart.centralLifted, ExactZeroCharts.holomorphicLiftedFunction]
      have hformula : f.eval v = 0 := by
        apply formula_zero v
        · funext x
          simp [v, parentAtom, logAtom, childAtom]
        · funext x
          simp [v, parentAtom, logAtom, childAtom]
      refine ⟨W, v, ?_, ?_, ?_, ?_, ?_⟩
      · exact ((parentAtom.function.domain_open rp).inter
          (logAtom.function.domain_open rl)).inter (childAtom.function.domain_open rc)
      · exact ⟨⟨(hlocp z ⟨hzp, (hparentDomain i) hz⟩).1,
          (hlocl z ⟨hzl, hzroom⟩).1⟩,
          (hlocc z ⟨hzc, (hchildDomain i) hz⟩).1⟩
      · intro a₀ ha
        rcases atom_mem a₀ ha with rfl | rfl | rfl
        · refine ⟨rp, htagp, ?_, ?_⟩
          · exact fun x hx => hx.1.1
          · intro x hx
            simp [v, parentAtom, logAtom, childAtom, hvalp]
        · refine ⟨rl, htagl, ?_, ?_⟩
          · exact fun x hx => hx.1.2
          · intro x hx
            simp [v, parentAtom, logAtom, childAtom]
        · refine ⟨rc, htagc, ?_, ?_⟩
          · exact fun x hx => hx.2
          · intro x hx
            simp [v, parentAtom, logAtom, childAtom, hvalc]
      · intro x hx
        simp [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
          PacketFormula.RegularAt, PacketFormula.sum, htermsList]
      · intro word'
        change (0 : ℂ) = complexIndependentJet word' (f.eval v) ((T.test i).input z)
        rw [hformula]
        exact (transition_complexIndependentJet_zero word' ((T.test i).input z)).symm
  refine ⟨{
    truncation := Q
    truncation_terms := fun a₀ ha => (Q.exact_terms a₀).mp ha |>.2
    evaluation := evaluation
    estimate := by
      intro i word' hw z hz
      have hjet0 : (evaluation i).jet word' z = 0 := rfl
      rw [hjet0, norm_zero]
      exact mul_nonneg hK (Real.exp_pos _).le }, by rfl⟩

end Hilbert16.MixedLayers
