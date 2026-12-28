import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.LayerRawAbsent
import Hilbert16.OneRateLayers.Pending.RawBoundsAssembly
import Hilbert16.OneRateLayers.Pending.TransitionBeforeLead
import Hilbert16.OneRateLayers.Pending.TransitionWindow
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ExtractedSupportBefore
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget2
import Hilbert16.PacketDesign.ProductTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Transitions of a stable jet before the leading node

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/- Proof sketch. `K₀ := 0`, with the coverage threshold of the family. The tree is `supportPacketTree (stableExtractedArray …) (stableExponentMonoid A) _`
(`stableTree`). Every exponent of the support vanishes at the nodes `< stableLeadNode A`
(`stableExtractedArray_support_before`), and so does every element of the monoid (its generators `stableExponent A t`
vanish there: the clock coefficients, `F.coefficient lead` and `F.coefficient l` for `l > lead` vanish at nodes
`< lead`; `AddSubmonoid.closure_induction`). Since the label is present (`hpres`) it is a prefix of such an exponent,
so `t.prefixValues = 0`, and `children sign band 0 = {0}` (`0` is in the monoid). The plan truncation
(`sourcePrefixTruncation`, cutoff `max 0 budget + 1 > 0`) has terms `{0}`. The raw function at `(band, 0)` and at the
child `(band + 1, 0)` is `stableCentral Φ (stableChartData A) word` (`stableRaw`: root branch, or present and
`stablePrefixRaw` with `band ≤ lead`, `band + 1 ≤ lead`; not terminal since `band + 1 ≤ lead < m`). With
`exp (-0 * _) = 1` the formula evaluates to `central - 1 * central = 0` on every local representative: build the
evaluation with `formulaEvaluationOfActualSources` (as in `bilateralNonrootTransition`), `v` the central value for both
raw atoms; atom domains from the plan uses (`buildInitialSourcePlan`: the label and its truncation children on the
fringe are requested uses). Estimate `‖0‖ ≤ K * exp _`.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/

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

private theorem lifted_value_transport {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (e : g = h) (r : g.Representative)
    (x : ComplexSpace d) : g.value r x = h.value (e ▸ r) x := by
  cases e
  rfl

private theorem exponentCoordinates_zero_local (m : ℕ) :
    exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
  simpa only [exponentOfCoordinates_zero] using
    (exponentCoordinates_ofCoordinates m (0 : Space m))

private theorem exponentCoordinates_add_local (m : ℕ) (x y : Retest.FlagExponent m) :
    exponentCoordinates m (x + y) = exponentCoordinates m x + exponentCoordinates m y := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have h1 : ofLex (x + y) = ofLex x + ofLex y := ofLex_add _ _
    have hfst : (ofLex (x + y)).1 = (ofLex x).1 + (ofLex y).1 := by
      rw [h1]
      rfl
    have hsnd : (ofLex (x + y)).2 = (ofLex x).2 + (ofLex y).2 := by
      rw [h1]
      rfl
    simp only [exponentCoordinates, hfst, hsnd, ih]
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [Pi.add_apply]

private theorem stableExponent_zero_before {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) (t : Fin (m + 3)) (l : Fin m)
    (hl : l < stableLeadNode A) : stableExponent A t l = 0 := by
  classical
  have hc : (stablePrimary A).coefficient l = 0 :=
    (stablePrimary A).positive_leading.choose_spec.2 l hl
  have hF : F.coefficient (stableLeadNode A) l = 0 :=
    F.triangular (stableLeadNode A) l (le_of_lt hl)
  unfold stableExponent
  by_cases h0 : t.val = 0
  · rw [if_pos h0]
    exact hc
  · rw [if_neg h0]
    by_cases h1 : t.val = 1
    · rw [if_pos h1]
      simp only [Pi.sub_apply, hc, hF, sub_zero]
    · rw [if_neg h1]
      by_cases h2 : t.val = 2
      · rw [if_pos h2]
        exact hF
      · rw [if_neg h2]
        have h3 : 3 ≤ t.val := by omega
        rw [dif_pos h3]
        by_cases hused : StableRatioUsed A (stableRatioNode t h3)
        · rw [if_pos hused]
          have hnode : stableLeadNode A ≤ stableRatioNode t h3 := by
            by_contra hlt
            exact hused.2 ((stablePrimary A).positive_leading.choose_spec.2 _
              (lt_of_not_ge hlt))
          have hnodeF : F.coefficient (stableRatioNode t h3) l = 0 :=
            F.triangular _ l (le_trans (le_of_lt hl) hnode)
          simp only [Pi.sub_apply, hF, hnodeF, sub_zero]
        · rw [if_neg hused]
          exact hc

private theorem stableExponentMonoid_zero_before {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) {x : Retest.FlagExponent m}
    (hx : x ∈ stableExponentMonoid A) (l : Fin m) (hl : l < stableLeadNode A) :
    exponentCoordinates m x l = 0 := by
  classical
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    simpa using stableExponent_zero_before A t l hl
  | zero => simp [exponentCoordinates_zero_local]
  | add x y _ _ ihx ihy =>
    rw [exponentCoordinates_add_local]
    simp only [Pi.add_apply, ihx, ihy, add_zero]

private theorem stable_support_zero_before (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (sign : Bool) (ν : Space m)
    (hν : exponentOfCoordinates m ν ∈
      (Function.support ((stableExtractedArray X C A word) sign).coeff ∪
        stableExponentMonoid A))
    (l : Fin m) (hl : l < stableLeadNode A) : ν l = 0 := by
  rw [Set.mem_union] at hν
  rcases hν with h | h
  · exact stableExtractedArray_support_before X C A word sign ν h l hl
  · have := stableExponentMonoid_zero_before A h l hl
    simpa using this

private theorem stable_prefixValues_zero (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (t : TransitionRequest m)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign
      ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band < stableLeadNode A) : t.prefixValues = 0 := by
  classical
  by_cases h0 : t.band.val = 0
  · funext i
    exact Fin.elim0 (h0 ▸ i)
  · let j : Fin m := ⟨t.band.val - 1, by have := t.band.isLt; omega⟩
    have hjval : j.val + 1 = t.band.val := by
      simp only [j]
      omega
    have hjlead : j < stableLeadNode A := by
      show j.val < (stableLeadNode A).val
      exact lt_trans (by omega) hj
    have hmem : t.prefixValues ⟨j.val, by omega⟩ ∈
        (stableTree X C A word).children t.sign j
          (fun i : Fin j.val => t.prefixValues ⟨i.val, by omega⟩) := by
      by_contra hc
      exact hpres ⟨j, by simpa [Fin.val_castSucc] using hjval, hc⟩
    have hmem' : t.prefixValues ⟨j.val, by omega⟩ ∈
        PacketDesign.supportNext
          (Function.support ((stableExtractedArray X C A word) t.sign).coeff ∪
            stableExponentMonoid A) j
          (fun i : Fin j.val => t.prefixValues ⟨i.val, by omega⟩) := by
      simpa only [stableTree, supportPacketTree] using hmem
    obtain ⟨ν, hν, hpref, hlast⟩ := hmem'
    funext i
    by_cases hil : i.val = j.val
    · have hi : (⟨j.val, by omega⟩ : Fin t.band.val) = i := Fin.ext hil.symm
      rw [← hi, ← hlast]
      exact stable_support_zero_before X C A word t.sign ν hν j hjlead
    · have hilt : i.val < j.val := by
        have := i.isLt
        omega
      let i' : Fin j.val := ⟨i.val, hilt⟩
      have htake := congrFun hpref i'
      have hi'_eq : (⟨i.val, by omega⟩ : Fin t.band.val) = i := Fin.ext rfl
      have hval : t.prefixValues i = ν ⟨i.val, lt_trans hilt j.isLt⟩ := by
        calc
          t.prefixValues i =
              (fun k : Fin j.val => t.prefixValues ⟨k.val, by omega⟩) i' :=
            (congrArg t.prefixValues hi'_eq).symm
          _ = PacketLabel.takePrefix ν j i' := htake.symm
          _ = ν ⟨i.val, lt_trans hilt j.isLt⟩ := rfl
      rw [hval]
      refine stable_support_zero_before X C A word t.sign ν hν
        ⟨i.val, lt_trans hilt j.isLt⟩ ?_
      show i.val < (stableLeadNode A).val
      exact lt_trans (lt_trans hilt (by omega)) hj

private theorem stable_children_zero (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (sign : Bool) (band : Fin m) (hj : band < stableLeadNode A) :
    (stableTree X C A word).children sign band (0 : Space band.val) = {0} := by
  classical
  ext c
  constructor
  · intro hc
    have hc' : c ∈ PacketDesign.supportNext
        (Function.support ((stableExtractedArray X C A word) sign).coeff ∪
          stableExponentMonoid A) band (0 : Space band.val) := by
      simpa only [stableTree, supportPacketTree] using hc
    obtain ⟨ν, hν, _hpref, hlast⟩ := hc'
    rw [Set.mem_singleton_iff, ← hlast]
    exact stable_support_zero_before X C A word sign ν hν band hj
  · intro hc
    rw [Set.mem_singleton_iff] at hc
    subst hc
    have hmem : (0 : ℝ) ∈ PacketDesign.supportNext
        (Function.support ((stableExtractedArray X C A word) sign).coeff ∪
          stableExponentMonoid A) band (0 : Space band.val) := by
      refine ⟨0, ?_, ?_, ?_⟩
      · rw [exponentOfCoordinates_zero]
        exact Or.inr (AddSubmonoid.zero_mem _)
      · funext i
        rfl
      · rfl
    simpa only [stableTree, supportPacketTree] using hmem

private theorem stable_plan_truncation (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions) :
    (stableRequestPlan X C hC A word R').truncation t ht =
      sourcePrefixTruncation (stableTree X C A word) t.sign t.band t.prefixValues t.budget :=
  rfl

private theorem stable_plan_terms_singleton (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign
      ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band < stableLeadNode A) :
    ((stableRequestPlan X C hC A word R').truncation t ht).terms = {0} := by
  classical
  have hpre : t.prefixValues = 0 := stable_prefixValues_zero X C A word t hpres hj
  have hch : (stableTree X C A word).children t.sign t.band t.prefixValues = {0} := by
    rw [hpre]
    exact stable_children_zero X C A word t.sign t.band hj
  rw [stable_plan_truncation X C hC A word R' t ht]
  have hcut : 0 < (sourcePrefixTruncation (stableTree X C A word) t.sign t.band
      t.prefixValues t.budget).cutoff := by
    change 0 < max 0 t.budget + 1
    linarith [le_max_left (0 : ℝ) t.budget]
  ext a
  rw [(sourcePrefixTruncation (stableTree X C A word) t.sign t.band t.prefixValues
    t.budget).exact_terms]
  simp only [hch, Set.mem_singleton_iff, Finset.mem_singleton]
  constructor
  · intro h
    exact h.1
  · intro ha
    exact ⟨ha, by rw [ha]; exact hcut⟩

private theorem stableRaw_central (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (sign : Bool) (α : PacketLabel m)
    (habs : ¬ labelAbsent (stableTree X C A word) sign α)
    (hle : α.1.val ≤ (stableLeadNode A).val) :
    (stableCore X C hC A word).raw sign α = stableCentral Φ (stableChartData A) word := by
  classical
  change stableRaw Φ (stableChartData A) word (stableTree X C A word)
    (stablePrefixRaw X C hC A word (stableChartExtension A) (stableChartData A)
      (stablePrefixSmooth_chartData X C word A)) sign α =
    stableCentral Φ (stableChartData A) word
  unfold stableRaw
  by_cases h0 : α.1 = 0
  · rw [if_pos h0]
  · rw [if_neg h0, if_neg habs]
    have hlast : ¬ (α.1 = Fin.last m) := by
      intro h
      have hval : α.1.val = m := by rw [h]; exact Fin.val_last m
      have := (stableLeadNode A).isLt
      omega
    rw [dif_neg hlast]
    unfold stablePrefixRaw
    rw [dif_pos hle]

private theorem stableRaw_value_central (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (sign : Bool) (α : PacketLabel m)
    (habs : ¬ labelAbsent (stableTree X C A word) sign α)
    (hle : α.1.val ≤ (stableLeadNode A).val)
    (r : ((stableCore X C hC A word).raw sign α).Representative)
    (x : ComplexSpace (n + k)) :
    ((stableCore X C hC A word).raw sign α).value r x =
      stableComplexJet Φ C word ((stableChartData A).point x) := by
  have hraw := stableRaw_central X C hC A word sign α habs hle
  rw [lifted_value_transport hraw r x]
  rfl

private theorem not_labelAbsent_child {T : PacketTree m n b} {sign : Bool}
    {j : Fin m} {α : Space j.val} {c : ℝ} (hc : c ∈ T.children sign j α) :
    ¬ labelAbsent T sign (PacketLabel.child j α c) := by
  classical
  rintro ⟨j', h, hnot⟩
  have hj' : j' = j := by
    apply Fin.ext
    have hv := h
    rw [PacketLabel.child] at hv
    simp only at hv
    omega
  cases hj'
  apply hnot
  have hprefix : (fun i : Fin j.val =>
      ((Fin.snoc α c : Space (j.val + 1)) (Fin.castSucc i))) = α := by
    funext i
    simp
  have hentry : (Fin.snoc α c : Space (j.val + 1)) (Fin.last j.val) = c := by
    simp
  change (Fin.snoc α c : Space (j.val + 1)) (Fin.last j.val) ∈
    T.children sign j (fun i : Fin j.val =>
      (Fin.snoc α c : Space (j.val + 1)) (Fin.castSucc i))
  rw [hentry, hprefix]
  exact hc

private theorem stable_plan_parent_mem (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions) :
    (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈
      (stableRequestPlan X C hC A word R').working.labels :=
  (buildInitialSourcePlan (stableCore X C hC A word) R').parent_requested t ht

private def stableTransitionEvaluation_beforeLead (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign
      ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band < stableLeadNode A)
    (H : RateThreshold m)
    (cover : ∀ i (z : ℂ), (T.test i).InWindow H z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z) (i : ι) :
    FormulaEvaluation (E' i)
      (PacketFormula.transition t.sign t.band t.prefixValues
        (((stableRequestPlan X C hC A word R').truncation t ht).terms.toList))
      (((T.test i).admittedRegion H t.sign t.band .fringe)) := by
  classical
  let Cc : PacketCore (FlagLift F) F n b := stableCore X C hC A word
  let Q : PrefixTruncation Cc.tree t.sign t.band t.prefixValues t.budget :=
    (stableRequestPlan X C hC A word R').truncation t ht
  let label : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  let child : PacketLabel m := PacketLabel.child t.band t.prefixValues 0
  let f : PacketFormula Cc := PacketFormula.transition t.sign t.band t.prefixValues Q.terms.toList
  have hpre : t.prefixValues = 0 := stable_prefixValues_zero X C A word t hpres hj
  have hterms : Q.terms = {0} :=
    stable_plan_terms_singleton X C hC A word R' t ht hpres hj
  have hlist : Q.terms.toList = [0] := by
    rw [hterms, Finset.toList_singleton]
  have hatoms : f.atoms = [PacketAtom.raw t.sign label,
      PacketAtom.logarithm t.sign t.band t.band, PacketAtom.raw t.sign child] := by
    simp only [f, hlist, label, child, PacketFormula.transition, PacketFormula.sub,
      PacketFormula.neg, PacketFormula.sum, PacketFormula.atoms, List.map_singleton,
      List.foldr_cons, List.foldr_nil, List.append_nil, List.nil_append, List.cons_append]
  have hparent : (t.sign, label) ∈
      (stableRequestPlan X C hC A word R').working.labels :=
    stable_plan_parent_mem X C hC A word R' t ht
  have hzero_mem : (0 : ℝ) ∈ Q.terms := by
    rw [hterms]
    exact Finset.mem_singleton_self 0
  have huse : ({sign := t.sign, label := child, backgroundNode := none, owner := t.band, region := .fringe} : PacketDomainUse m) ∈
      (stableRequestPlan X C hC A word R').working.domainUses :=
    (stableRequestPlan X C hC A word R').child_use t ht 0 hzero_mem
  have hdomL : ((T.test i).admittedRegion H t.sign t.band .fringe) ⊆
      (E' i).domain t.sign label := by
    intro z hz
    exact transition_parent_domain (seed i) (E' i) (hE i).domain t hparent H (cover i) hz
  have hdomC : ((T.test i).admittedRegion H t.sign t.band .fringe) ⊆
      (E' i).domain t.sign child := by
    exact transition_child_domain (seed i) (E' i) (hE i).domain t 0 huse H (cover i)
  have hdom : ∀ a ∈ f.atoms,
      ((T.test i).admittedRegion H t.sign t.band .fringe) ⊆ a.domain (E' i) := by
    intro a ha
    rw [hatoms] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hdomL
    · exact fun z hz => hz.1.1
    · exact hdomC
  have hch : (stableTree X C A word).children t.sign t.band
      (0 : Space t.band.val) = {0} := stable_children_zero X C A word t.sign t.band hj
  have habsL : ¬ labelAbsent (stableTree X C A word) t.sign label := by
    simpa only [label] using hpres
  have hleL : label.1.val ≤ (stableLeadNode A).val := le_of_lt hj
  have hchild_abs : ¬ labelAbsent (stableTree X C A word) t.sign child := by
    apply not_labelAbsent_child
    rw [hpre]
    rw [hch]
    exact Set.mem_singleton 0
  have hleC : child.1.val ≤ (stableLeadNode A).val := by
    show (PacketLabel.child t.band t.prefixValues 0).1.val ≤ (stableLeadNode A).val
    simp only [PacketLabel.child, Fin.val_mk]
    exact Nat.succ_le_of_lt hj
  refine
    { atom_domains := hdom
      jet := fun _ _ => 0
      local_formula := ?_ }
  intro z hz
  have hxL : z ∈ (E' i).domain t.sign label := hdomL hz
  have hxC : z ∈ (E' i).domain t.sign child := hdomC hz
  have hxLog : z ∈ ((T.test i).geometry.room t.sign t.band).domain := hz.1.1
  obtain ⟨W1, r1, _hW1, hzW1, htag1, hloc1⟩ :=
    ((E' i).raw t.sign label).locally_represented z hxL
  obtain ⟨W2, r2, _hW2, hzW2, htag2, hloc2⟩ :=
    ((E' i).raw t.sign child).locally_represented z hxC
  obtain ⟨W3, r3, _hW3, hzW3, htag3, hloc3⟩ :=
    ((E' i).logarithm t.sign t.band t.band).locally_represented z hxLog
  let W : Set (ComplexSpace (n + k)) :=
    (Cc.raw t.sign label).domain r1 ∩ (Cc.raw t.sign child).domain r2 ∩
      (Cc.logarithm t.sign t.band t.band).domain r3
  have hWopen : IsOpen W :=
    (((Cc.raw t.sign label).domain_open r1).inter
      ((Cc.raw t.sign child).domain_open r2)).inter
      ((Cc.logarithm t.sign t.band t.band).domain_open r3)
  have hzW : (T.test i).input z ∈ W :=
    ⟨⟨(hloc1 z ⟨hzW1, hxL⟩).1, (hloc2 z ⟨hzW2, hxC⟩).1⟩,
      (hloc3 z ⟨hzW3, hxLog⟩).1⟩
  let v : PacketAtom Cc → ComplexSpace (n + k) → ℂ := fun a =>
    if a = PacketAtom.raw t.sign label then (Cc.raw t.sign label).value r1
    else if a = PacketAtom.raw t.sign child then (Cc.raw t.sign child).value r2
    else if a = PacketAtom.logarithm t.sign t.band t.band then
      (Cc.logarithm t.sign t.band t.band).value r3
    else 0
  have hcl : PacketLabel.child t.band t.prefixValues 0 ≠
      (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m) := by
    intro h
    have hlen := congrArg (fun α : PacketLabel m => α.1.val) h
    simp only [PacketLabel.child, Fin.val_mk, Fin.val_castSucc] at hlen
    omega
  have hvL : v (PacketAtom.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩) =
      (Cc.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value r1 := by
    simp [v, label]
  have hvC : v (PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues 0)) =
      (Cc.raw t.sign (PacketLabel.child t.band t.prefixValues 0)).value r2 := by
    simp [v, child, label, hcl]
  have hvLog : v (PacketAtom.logarithm t.sign t.band t.band) =
      (Cc.logarithm t.sign t.band t.band).value r3 := by
    simp [v]
  have hfv : f.eval v = 0 := by
    funext x
    simp only [f, hlist, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.sum, PacketFormula.eval, List.map_singleton, List.foldr_cons,
      List.foldr_nil]
    have hLx : (Cc.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value r1 x =
        stableComplexJet Φ C word ((stableChartData A).point x) := by
      simpa only [label] using
        stableRaw_value_central X C hC A word t.sign label habsL hleL r1 x
    have hCx : (Cc.raw t.sign (PacketLabel.child t.band t.prefixValues 0)).value r2 x =
        stableComplexJet Φ C word ((stableChartData A).point x) := by
      simpa only [child] using
        stableRaw_value_central X C hC A word t.sign child hchild_abs hleC r2 x
    rw [hvL, hvC, hvLog, hLx, hCx]
    simp
  have hreg : ∀ x, f.RegularAt v x := by
    intro x
    simp [f, hlist, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.sum, PacketFormula.RegularAt]
  refine ⟨W, v, hWopen, hzW, ?_, fun x _ => hreg x, ?_⟩
  · intro a ha
    rw [hatoms] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · refine ⟨r1, htag1, ?_, ?_⟩
      · intro x hx
        exact hx.1.1
      · intro x _hx
        simp [label, hvL]
        rfl
    · refine ⟨r3, htag3, ?_, ?_⟩
      · intro x hx
        exact hx.2
      · intro x _hx
        simp [hvLog]
        rfl
    · refine ⟨r2, htag2, ?_, ?_⟩
      · intro x hx
        exact hx.1.2
      · intro x _hx
        simp [child, hvC]
        rfl
  · intro word'
    rw [hfv, complexIndependentJet_zero_local]
    rfl

/-- Transitions of a re-evaluated stable jet at present labels of bands before the leading node vanish
identically: all raw functions there are the actual output and the only child exponent is zero.
Source: `07-regular.tex:449–451`.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem stable_transition_beforeLead (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign
      ⟨t.band.castSucc, t.prefixValues⟩) (hj : t.band < stableLeadNode A) :
    EventuallyInThreshold T fun K H =>
      ∃ U : UniformTransition T E' t H K,
        U.truncation = (stableRequestPlan X C hC A word R').truncation t ht := by
  classical
  apply eventuallyInThreshold_of_coverage window
  · intro K H hK cover
    refine ⟨{ truncation := (stableRequestPlan X C hC A word R').truncation t ht
              truncation_terms := (stableRequestPlan X C hC A word R').truncation_terms t ht
              evaluation := fun i =>
                stableTransitionEvaluation_beforeLead X C hC A word R' T seed E' hE t ht hpres hj H cover i
              estimate := ?_ }, rfl⟩
    intro i word' _hw z _hz
    show ‖(0 : ℂ)‖ ≤ K * Real.exp
      (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re)
    rw [norm_zero]
    exact mul_nonneg hK (Real.exp_pos _).le

end Hilbert16.OneRateLayers
