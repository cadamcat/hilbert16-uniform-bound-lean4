import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.Motion
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundAnalyticAtMixedCentralOuter
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundExistsJetBound
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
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

/- Proof sketch. As `layer_transition_absent` (OneRateLayers/Pending/TransitionAbsent.lean): the tree is
`supportPacketTree array X.monoid _` (`MixedChargeChart.jet`), an absent label has no children, so the plan truncation has no
terms and the formula is `raw - 0` with `raw = zeroLifted` (`mixedRaw`, second branch); construct a local formula evaluation
with zero representative values; the jet is `0 ≤ K * exp _`. -/
private theorem supportPacketTree_absent_children_empty {m n : ℕ} {b : Space n}
    (array : PairedArray m n b) (S : Set (Retest.FlagExponent m))
    (hS : Retest.PrefixLeftFinite S) {sign : Bool} {j : Fin m} {α : Space j.val}
    (habs : labelAbsent (supportPacketTree array S hS) sign ⟨j.castSucc, α⟩) :
    (supportPacketTree array S hS).children sign j α = ∅ := by
  classical
  unfold labelAbsent at habs
  obtain ⟨i, hi, hnot⟩ := habs
  have hij : i.val + 1 = j.val := by simpa using hi
  let iα : Fin j.val := ⟨i.val, by omega⟩
  let αprev : Space i.val := fun l => α ⟨l.val, by omega⟩
  have hnot' : α iα ∉ (supportPacketTree array S hS).children sign i αprev := by
    simpa [iα, αprev] using hnot
  ext c
  constructor
  · intro hc
    change c ∈ PacketDesign.supportNext (Function.support (array sign).coeff ∪ S) j α at hc
    obtain ⟨ν, hν, hprefix, hchild⟩ := hc
    have hprefix' : PacketLabel.takePrefix ν i = αprev := by
      funext l
      have h := congrFun hprefix ⟨l.val, by omega⟩
      simpa [PacketLabel.takePrefix, αprev] using h
    have hlast : ν i = α iα := by
      have h := congrFun hprefix iα
      simpa [PacketLabel.takePrefix, iα] using h
    have hmem : ν i ∈ (supportPacketTree array S hS).children sign i αprev := by
      change ν i ∈ PacketDesign.supportNext (Function.support (array sign).coeff ∪ S) i αprev
      exact ⟨ν, hν, hprefix', rfl⟩
    apply hnot'
    rw [← hlast]
    exact hmem
  · intro hc
    simp at hc

private theorem lifted_value_cast {Tag : Type} {d : ℕ}
    {g g' : LiftedFunction Tag d} (h : g = g')
    (r : g.Representative) (x : ComplexSpace d) :
    g.value r x = g'.value (h ▸ r) x := by
  subst h
  rfl

private theorem complexIndependentJet_zero {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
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

/-- Transitions at absent labels vanish.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem MixedChargeChart.transition_absent (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (habs : labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩) :
    EventuallyInThreshold T fun K H =>
      ∃ U : UniformTransition T E' t H K, U.truncation = (X.plan array R').truncation t ht := by
  apply eventuallyInThreshold_of_coverage window
  · intro K H hK cover
    classical
    let core := (X.jet array).toCore X.nodes_pos
    let Q := (X.plan array R').truncation t ht
    let label : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
    have habs' : labelAbsent (supportPacketTree array X.monoid X.monoid_finite) t.sign label := by
      change labelAbsent (supportPacketTree array X.monoid X.monoid_finite) t.sign
        ⟨t.band.castSucc, t.prefixValues⟩
      exact habs
    have hchildren : core.tree.children t.sign t.band t.prefixValues = ∅ := by
      change (supportPacketTree array X.monoid X.monoid_finite).children
        t.sign t.band t.prefixValues = ∅
      exact supportPacketTree_absent_children_empty array X.monoid X.monoid_finite habs'
    have hterms : Q.terms = ∅ := by
      ext c
      constructor
      · intro hc
        have hchild : c ∈ core.tree.children t.sign t.band t.prefixValues :=
          (Q.exact_terms c).mp hc |>.1
        rw [hchildren] at hchild
        simp at hchild
      · intro hc
        simp at hc
    have hlist : Q.terms.toList = [] := by simp [hterms, Finset.toList_empty]
    let f : PacketFormula core :=
      PacketFormula.transition t.sign t.band t.prefixValues Q.terms.toList
    let v : PacketAtom core → ComplexSpace (n + k) → ℂ := fun _ _ => 0
    have hatoms : f.atoms = [PacketAtom.raw t.sign label] := by
      dsimp only [label]
      simp only [f, hlist, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
        PacketFormula.sum, PacketFormula.atoms, List.map_nil, List.foldr_nil, List.append_nil]
    have hband : t.band.val ≠ 0 := by
      unfold labelAbsent at habs'
      obtain ⟨j, hj, _⟩ := habs'
      have hj' : j.val + 1 = t.band.val := by simpa [label] using hj
      omega
    have hroot : label.1 ≠ 0 := by
      intro h
      apply hband
      exact congrArg Fin.val h
    have hraw : (PacketAtom.raw (C := core) t.sign label).function =
        zeroLifted (FlagLift F) (n + k) := by
      change core.raw t.sign label = zeroLifted (FlagLift F) (n + k)
      change mixedRaw (mixedCentral X.passage X.data word)
        (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw t.sign label = _
      unfold mixedRaw
      rw [if_neg hroot, if_pos habs']
    have ht' : t ∈ R'.transitions := by
      change t ∈ R'.transitions at ht
      exact ht
    have hmem : (t.sign, label) ∈ (X.plan array R').working.labels := by
      change (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈
        (buildInitialSourcePlan core R').working.labels
      exact (buildInitialSourcePlan core R').parent_requested t ht'
    have domains : ∀ i a, a ∈ f.atoms →
        ((T.test i).admittedRegion H t.sign t.band .fringe) ⊆ a.domain (E' i) := by
      intro i a ha
      have ha' : a = PacketAtom.raw t.sign label := by
        simpa [hatoms, List.mem_singleton] using ha
      subst ha'
      intro z hz
      exact transition_parent_domain (seed i) (E' i) (hE i).domain t hmem H (cover i) hz
    have formula_zero : f.eval v = 0 := by
      funext x
      simp only [f, hlist, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
        PacketFormula.eval, PacketFormula.sum, List.map_nil, List.foldr_nil, v,
        Pi.zero_apply]
      ring
    let formulaEvaluation (i : ι) : FormulaEvaluation (E' i) f
        ((T.test i).admittedRegion H t.sign t.band .fringe) := by
      refine
        { atom_domains := domains i
          jet := fun _ _ => 0
          local_formula := ?_ }
      intro z hz
      let araw : PacketAtom core := PacketAtom.raw t.sign label
      have haraw : araw ∈ f.atoms := by simp [hatoms, araw]
      have hdom : z ∈ araw.domain (E' i) := (domains i araw haraw) hz
      obtain ⟨Wpath, r, hWpath, hzpath, htag, hlocal⟩ :=
        ((E' i).raw t.sign label).locally_represented z hdom
      have hinput : (T.test i).input z ∈ araw.function.domain r :=
        (hlocal z ⟨hzpath, hdom⟩).1
      refine ⟨araw.function.domain r, v, araw.function.domain_open r, hinput, ?_, ?_, ?_⟩
      · intro a ha
        have ha' : a = araw := by
          simpa [hatoms, araw, List.mem_singleton] using ha
        subst a
        refine ⟨r, htag, Set.Subset.rfl, ?_⟩
        intro x hx
        dsimp [v]
        rw [lifted_value_cast hraw r x]
        rfl
      · intro x hx
        simp only [f, hlist, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
          PacketFormula.RegularAt, PacketFormula.sum, List.map_nil, List.foldr_nil]
        exact ⟨trivial, ⟨trivial, trivial⟩⟩
      · intro word'
        change (0 : ℂ) = complexIndependentJet word' (f.eval v) ((T.test i).input z)
        rw [formula_zero]
        rw [complexIndependentJet_zero]
        rfl
    refine ⟨
      { truncation := Q
        truncation_terms := fun a ha => (Q.exact_terms a).mp ha |>.2
        evaluation := formulaEvaluation
        estimate := ?_ }
      , rfl⟩
    intro i word' hw z hz
    change ‖(0 : ℂ)‖ ≤ K * Real.exp
      (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re)
    rw [norm_zero]
    exact mul_nonneg hK (Real.exp_pos _).le

end Hilbert16.MixedLayers
