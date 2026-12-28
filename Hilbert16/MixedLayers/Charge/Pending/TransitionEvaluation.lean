import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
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
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundAnalyticAtMixedCentralOuter
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundExistsJetBound
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ExpFlagLogarithms
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.LeafComponentRoom
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OneRateLayers.Pending.TransitionWindow
import Hilbert16.Retest.FormalArray
/-!
# Evaluation of the transition formulas of a charge chart
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}


/-! ## Generic helpers -/

/-- Transporting a representative along an equality of lifted functions changes no value. -/
private theorem value_transport {T : Type} {d : ℕ} {g h : LiftedFunction T d} (e : g = h)
    (r : g.Representative) (x : ComplexSpace d) :
    h.value (e ▸ r) x = g.value r x := by
  cases e
  rfl

/-- Independent jets agree on an open set where the functions agree. -/
private theorem complexIndependentJet_congr {d : ℕ} {f g : ComplexSpace d → ℂ}
    {O : Set (ComplexSpace d)} (hO : IsOpen O) (hfg : EqOn f g O) :
    ∀ word : List (ComplexDerivativeSlot d),
      EqOn (complexIndependentJet word f) (complexIndependentJet word g) O
  | [] => hfg
  | (j, b) :: rest => fun z hz => by
    have hev : complexIndependentJet rest f =ᶠ[nhds z] complexIndependentJet rest g := by
      filter_upwards [hO.mem_nhds hz] with w hw
      exact complexIndependentJet_congr hO hfg rest hw
    show fderiv ℝ (complexIndependentJet rest f) z _ = fderiv ℝ (complexIndependentJet rest g) z _
    rw [hev.fderiv_eq]

/-! ## Values of the raw functions of the chart core -/

/-- The value of a raw function of the chart core at any representative is `X.rawFun`. -/
private theorem raw_value (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (sign : Bool) (α : PacketLabel m) :
    ∀ (r : (((X.jet array).toCore X.nodes_pos).raw sign α).Representative)
      (x : ComplexSpace (n + k)),
      (((X.jet array).toCore X.nodes_pos).raw sign α).value r x = X.rawFun array sign α x := by
  classical
  let J := X.jet array
  change ∀ (r : (mixedRaw (mixedCentral X.passage X.data word) J.tree X.prefixRaw sign α).Representative)
      (x : ComplexSpace (n + k)),
      (mixedRaw (mixedCentral X.passage X.data word) J.tree X.prefixRaw sign α).value r x =
        X.rawFun array sign α x
  intro r x
  by_cases hroot : α.1 = 0
  · have hG : mixedRaw (mixedCentral X.passage X.data word) J.tree X.prefixRaw sign α
        = mixedCentral X.passage X.data word := by
      unfold mixedRaw
      rw [ite_eq_left hroot]
    rw [← value_transport hG r x]
    rw [MixedChargeChart.rawFun, ite_eq_left hroot]
    rfl
  by_cases habsent : labelAbsent J.tree sign α
  · have hG : mixedRaw (mixedCentral X.passage X.data word) J.tree X.prefixRaw sign α
        = zeroLifted (FlagLift F) (n + k) := by
      unfold mixedRaw
      rw [ite_eq_right hroot, ite_eq_left habsent]
    rw [← value_transport hG r x]
    rw [MixedChargeChart.rawFun, ite_eq_right hroot, ite_eq_left habsent]
    rfl
  by_cases hleaf : α.1 = Fin.last m
  · have hG : mixedRaw (mixedCentral X.passage X.data word) J.tree X.prefixRaw sign α
        = ordinaryCoefficientLift
            (flagCoefficient ((J.tree.array sign).coeff
              (exponentOfCoordinates m (leafExponent α hleaf)))) (FlagLift F) := by
      unfold mixedRaw
      rw [ite_eq_right hroot, ite_eq_right habsent, dite_eq_left hleaf]
    rw [← value_transport hG r x]
    rw [MixedChargeChart.rawFun, ite_eq_right hroot, ite_eq_right habsent, dite_eq_left hleaf]
    rfl
  by_cases hlead : α.1.val ≤ (mixedLeadNode A).val
  · have hG : mixedRaw (mixedCentral X.passage X.data word) J.tree X.prefixRaw sign α
        = mixedCentral X.passage X.data word := by
      unfold mixedRaw MixedChargeChart.prefixRaw
      rw [ite_eq_right hroot, ite_eq_right habsent, dite_eq_right hleaf, ite_eq_left hlead]
    rw [← value_transport hG r x]
    rw [MixedChargeChart.rawFun, ite_eq_right hroot, ite_eq_right habsent, dite_eq_right hleaf,
      ite_eq_left hlead]
    rfl
  by_cases hν : 0 ≤ mixedLeadCharge A α.2
  · have hG : mixedRaw (mixedCentral X.passage X.data word) J.tree X.prefixRaw sign α
        = ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
            ((X.rawPres _ hν).extractDomain α.1.val)
            ((X.rawPres _ hν).extract α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2)
            ((X.rawPres _ hν).isOpen_extractDomain α.1.val)
            ((X.rawPres _ hν).analyticOnNhd_extract α.1.val _ α.2) := by
      unfold mixedRaw MixedChargeChart.prefixRaw
      rw [ite_eq_right hroot, ite_eq_right habsent, dite_eq_right hleaf, ite_eq_right hlead,
        dite_eq_left hν]
    rw [← value_transport hG r x]
    rw [MixedChargeChart.rawFun, ite_eq_right hroot, ite_eq_right habsent, dite_eq_right hleaf,
      ite_eq_right hlead, dite_eq_left hν]
    rfl
  · have hG : mixedRaw (mixedCentral X.passage X.data word) J.tree X.prefixRaw sign α
        = zeroLifted (FlagLift F) (n + k) := by
      unfold mixedRaw MixedChargeChart.prefixRaw
      rw [ite_eq_right hroot, ite_eq_right habsent, dite_eq_right hleaf, ite_eq_right hlead,
        dite_eq_right hν]
    rw [← value_transport hG r x]
    rw [MixedChargeChart.rawFun, ite_eq_right hroot, ite_eq_right habsent, dite_eq_right hleaf,
      ite_eq_right hlead, dite_eq_right hν]
    rfl

/-! ## The transition formula as a sum of elementary terms -/

/-- One extracted child term of a transition. -/
private def transitionTerm {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Core : PacketCore Tag F n b} (sign : Bool) (j : Fin m) (α : Space j.val) (t : ℝ) :
    PacketFormula Core :=
  .mul (.exp (.mul (.constant (-(t : ℂ))) (.exp (.atom (.logarithm sign j j)))))
    (.atom (.raw sign (PacketLabel.child j α t)))

private theorem transition_eq_term_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {Core : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    PacketFormula.transition (C := Core) sign j α terms =
      PacketFormula.sub (PacketFormula.atom (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        (PacketFormula.sum (terms.map (transitionTerm (Core := Core) sign j α))) := by
  unfold PacketFormula.transition transitionTerm
  rfl

private theorem eval_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Core : PacketCore Tag F n b} (v : PacketAtom Core → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula Core)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.eval]
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval,
      List.map_cons, List.sum_cons]
    rw [← PacketFormula.sum, ih]

/-- The value of a transition formula at any reading of its three atom types. -/
private theorem transition_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Core : PacketCore Tag F n b} (v : PacketAtom Core → ComplexSpace (n + k) → ℂ) (sign : Bool)
    (j : Fin m) (α : Space j.val) (terms : List ℝ) (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α terms).eval v x =
      v (.raw sign ⟨j.castSucc, α⟩) x -
        (terms.map fun c : ℝ => Complex.exp (-(c : ℂ) * Complex.exp (v (.logarithm sign j j) x)) *
          v (.raw sign (PacketLabel.child j α c)) x).sum := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg, PacketFormula.eval,
    eval_sum, List.map_map, Function.comp_def]
  ring

/-! ## The atoms of a transition formula -/

private theorem atoms_map_terms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Core : PacketCore Tag F n b} (sign : Bool) (j : Fin m) (α : Space j.val) :
    ∀ (cs : List ℝ) (atm : PacketAtom Core),
      atm ∈ (PacketFormula.sum (cs.map (transitionTerm (Core := Core) sign j α))).atoms ↔
        ∃ c ∈ cs, atm = .logarithm sign j j ∨ atm = .raw sign (PacketLabel.child j α c)
  | [], atm => by
    simp only [List.map_nil]
    constructor
    · intro h
      simp only [PacketFormula.sum, List.foldr_nil, PacketFormula.atoms, List.not_mem_nil] at h
    · rintro ⟨c, hc, -⟩
      simp at hc
  | c :: cs, atm => by
    have hstep : PacketFormula.sum (List.map (transitionTerm (Core := Core) sign j α) (c :: cs)) =
        PacketFormula.add (transitionTerm (Core := Core) sign j α c)
          (PacketFormula.sum (List.map (transitionTerm (Core := Core) sign j α) cs)) := by
      simp only [List.map_cons, PacketFormula.sum, List.foldr_cons]
    rw [hstep]
    have hterm : (transitionTerm (Core := Core) sign j α c).atoms =
        [PacketAtom.logarithm sign j j, PacketAtom.raw sign (PacketLabel.child j α c)] := by
      simp [transitionTerm, PacketFormula.atoms]
    rw [PacketFormula.atoms, hterm]
    constructor
    · intro h
      rw [List.mem_append] at h
      rcases h with h | h
      · rw [List.mem_cons] at h
        rcases h with h | h
        · exact ⟨c, List.mem_cons_self, Or.inl h⟩
        · rw [List.mem_singleton] at h
          exact ⟨c, List.mem_cons_self, Or.inr h⟩
      · obtain ⟨d, hd, h'⟩ := (atoms_map_terms sign j α cs atm).mp h
        exact ⟨d, List.mem_cons_of_mem _ hd, h'⟩
    · rintro ⟨d, hd, h'⟩
      rw [List.mem_append]
      rcases List.mem_cons.mp hd with rfl | hd
      · refine Or.inl ?_
        rcases h' with h' | h'
        · rw [List.mem_cons]; exact Or.inl h'
        · rw [List.mem_cons]; exact Or.inr (by rwa [List.mem_singleton])
      · exact Or.inr ((atoms_map_terms sign j α cs atm).mpr ⟨d, hd, h'⟩)

private theorem mem_transition_atoms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {Core : PacketCore Tag F n b} (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) (atm : PacketAtom Core) :
    atm ∈ (PacketFormula.transition sign j α terms).atoms ↔
      atm = .raw sign ⟨j.castSucc, α⟩ ∨
        ∃ c ∈ terms, atm = .logarithm sign j j ∨ atm = .raw sign (PacketLabel.child j α c) := by
  rw [transition_eq_term_sum]
  rw [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms, PacketFormula.atoms]
  rw [List.mem_append]
  simp only [PacketFormula.atoms, List.mem_singleton, List.mem_append, List.not_mem_nil,
    false_or]
  rw [atoms_map_terms sign j α terms atm]

/-! ## Regularity -/

private theorem regularAt_terms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Core : PacketCore Tag F n b} (v : PacketAtom Core → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    ∀ (cs : List ℝ) (x : ComplexSpace (n + k)),
      (PacketFormula.sum (cs.map (transitionTerm (Core := Core) sign j α))).RegularAt v x
  | [], x => by
    simp [PacketFormula.sum, PacketFormula.RegularAt]
  | c :: cs, x => by
    have hstep : PacketFormula.sum (List.map (transitionTerm (Core := Core) sign j α) (c :: cs)) =
        PacketFormula.add (transitionTerm (Core := Core) sign j α c)
          (PacketFormula.sum (List.map (transitionTerm (Core := Core) sign j α) cs)) := by
      simp only [List.map_cons, PacketFormula.sum, List.foldr_cons]
    rw [hstep]
    have hc : (transitionTerm (Core := Core) sign j α c).RegularAt v x := by
      simp [transitionTerm, PacketFormula.RegularAt]
    have := regularAt_terms v sign j α cs x
    simp only [PacketFormula.RegularAt, hc, this, and_true]

private theorem regularAt_transition {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {Core : PacketCore Tag F n b} (v : PacketAtom Core → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α terms).RegularAt v x := by
  rw [transition_eq_term_sum]
  have h := regularAt_terms v sign j α terms x
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.RegularAt, h, and_true]

/- Proof sketch. As `layer_transitionEvaluation` (OneRateLayers/Pending/LayerTransitionEvaluation.lean): atoms of
`PacketFormula.transition` are the raw atom of the label, the raw atoms of the children `c ∈ terms` and the logarithm atom
`(sign, band, band)`; their domains on the fringe come from the plan's uses (`buildInitialSourcePlan` keeps the request's
uses; `fitPlanRoom` keeps them). At `z` take the intersection of the local representative neighbourhoods; the raw
values of the core are `X.rawFun array` (unfold `FlagRawJet.toCore`, `MixedComparableChart.jet`, `mixedComparableRawJet`,
`mixedRaw`, `mixedPrefixRaw`, `mixedCentral`, `ExactZeroCharts.holomorphicLiftedFunction`, `zeroLifted`,
`ordinaryCoefficientLift`), and `exp (logarithm atom) = flagScales X.extension` (`exp_flagLogarithms`). So the formula
evaluates to `X.transitionFun array t terms` near `T.input z` and the jets agree. `RegularAt`: no `inv`. -/
/-- The transition formulas of a re-evaluated charge chart evaluate, on the fringe, to the jets of the
transition remainder.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem MixedChargeChart.transitionEvaluation (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (H : RateThreshold m)
    (cover : ∀ i (z : ℂ), (T.test i).InWindow H z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z) (i : ι) :
    ∃ ev : FormulaEvaluation (E' i) (PacketFormula.transition t.sign t.band t.prefixValues
        ((X.plan array R').truncation t ht).terms.toList)
        ((T.test i).admittedRegion H t.sign t.band .fringe),
      ∀ word' z, z ∈ ((T.test i).admittedRegion H t.sign t.band .fringe) →
        ev.jet word' z = complexIndependentJet word'
          (X.transitionFun array t ((X.plan array R').truncation t ht).terms) ((T.test i).input z) := by
  classical
  set terms : Finset ℝ := ((X.plan array R').truncation t ht).terms with hterms
  set Fr : Set ℂ := ((T.test i).admittedRegion H t.sign t.band .fringe) with hFr
  have hparent : (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ (X.plan array R').working.labels :=
    InitialSourcePlan.parent_requested
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R') t ht
  have hchilduse : ∀ c ∈ terms,
      ({sign := t.sign, label := PacketLabel.child t.band t.prefixValues c,
        backgroundNode := none, owner := t.band, region := .fringe} : PacketDomainUse m) ∈
        (X.plan array R').working.domainUses := by
    intro c hc
    rw [hterms] at hc
    exact (X.plan array R').child_use t ht c hc
  have hroom : ∀ z ∈ Fr, z ∈ ((T.test i).geometry.room t.sign t.band).domain := by
    intro z hz
    rw [hFr] at hz
    exact hz.1.1
  have hD : ∀ atm ∈ (PacketFormula.transition t.sign t.band t.prefixValues terms.toList).atoms,
      Fr ⊆ atm.domain (E' i) := by
    intro atm hatm
    rw [mem_transition_atoms] at hatm
    rcases hatm with rfl | ⟨c, hc, rfl | rfl⟩
    · exact transition_parent_domain (seed i) (E' i) (hE i).domain t hparent H (cover i)
    · exact fun z hz => hroom z hz
    · exact transition_child_domain (seed i) (E' i) (hE i).domain t c
        (hchilduse c (Finset.mem_toList.mp hc)) H (cover i)
  have hex : ∀ z : ℂ, ∃ (W : Set (ComplexSpace (n + k)))
      (v : PacketAtom ((X.jet array).toCore X.nodes_pos) → ComplexSpace (n + k) → ℂ),
      z ∈ Fr → IsOpen W ∧ (T.test i).input z ∈ W ∧
        (∀ atm ∈ (PacketFormula.transition t.sign t.band t.prefixValues terms.toList).atoms,
          ∃ r : atm.function.Representative,
            atm.function.tag r = (atm.evaluation (E' i)).lift ∧ W ⊆ atm.function.domain r ∧
              Set.EqOn (v atm) (atm.function.value r) W) ∧
        (∀ x ∈ W, (PacketFormula.transition t.sign t.band t.prefixValues terms.toList).RegularAt v x) ∧
        (∀ x ∈ W, (PacketFormula.transition t.sign t.band t.prefixValues terms.toList).eval v x =
          X.transitionFun array t terms x) := by
    intro z
    by_cases hz : z ∈ Fr
    · let entries : Finset (PacketAtom ((X.jet array).toCore X.nodes_pos)) :=
        (PacketFormula.transition t.sign t.band t.prefixValues terms.toList).atoms.toFinset
      have hmem : ∀ atm : entries,
          atm.val ∈ (PacketFormula.transition t.sign t.band t.prefixValues terms.toList).atoms :=
        fun atm => by simpa only [entries, List.mem_toFinset] using atm.property
      have hdom : ∀ atm : entries, z ∈ atm.val.domain (E' i) :=
        fun atm => hD atm.val (hmem atm) hz
      let repAt : ∀ atm : entries, RepresentativeAt atm.val.function
          ((atm.val.evaluation (E' i)).lift) ((T.test i).input z) := fun atm =>
        Classical.choose (LiftedEvaluation.sample_representative (atm.val.evaluation (E' i)) (hdom atm))
      have htag : ∀ atm : entries, atm.val.function.tag (repAt atm).representative =
          (atm.val.evaluation (E' i)).lift := fun atm => (repAt atm).same_lift
      have hcontains : ∀ atm : entries, (T.test i).input z ∈
          atm.val.function.domain (repAt atm).representative := fun atm => (repAt atm).contains
      let v : PacketAtom ((X.jet array).toCore X.nodes_pos) → ComplexSpace (n + k) → ℂ :=
        fun atm x => if h : atm ∈ entries then atm.function.value (repAt ⟨atm, h⟩).representative x else 0
      have hval : ∀ (atm : PacketAtom ((X.jet array).toCore X.nodes_pos)) (h : atm ∈ entries)
          (x : ComplexSpace (n + k)),
          v atm x = atm.function.value (repAt ⟨atm, h⟩).representative x := by
        intro atm h x
        show (if h : atm ∈ entries then
          atm.function.value (repAt ⟨atm, h⟩).representative x else 0) = _
        rw [dite_eq_left h]
      refine ⟨⋂ atm : entries, atm.val.function.domain (repAt atm).representative, v, ?_⟩
      intro hz'
      refine ⟨isOpen_iInter_of_finite fun atm => atm.val.function.domain_open _, ?_,
        ?_, ?_, ?_⟩
      · exact Set.mem_iInter.mpr fun atm => hcontains atm
      · intro atm ha
        have hae : atm ∈ entries := by simpa only [entries, List.mem_toFinset] using ha
        exact ⟨(repAt ⟨atm, hae⟩).representative, htag ⟨atm, hae⟩,
          fun x hx => Set.mem_iInter.mp hx ⟨atm, hae⟩,
          fun x _ => hval atm hae x⟩
      · intro x _
        exact regularAt_transition _ t.sign t.band t.prefixValues terms.toList x
      · intro x hx
        have hparentmem : PacketAtom.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∈ entries := by
          simp only [entries, List.mem_toFinset]
          rw [mem_transition_atoms]
          exact Or.inl rfl
        have hlogexp : ∀ c ∈ terms,
            Complex.exp (v (PacketAtom.logarithm t.sign t.band t.band) x) =
              flagScales X.extension x t.band := by
          intro c hc
          have hmemlog : PacketAtom.logarithm (C := (X.jet array).toCore X.nodes_pos)
              t.sign t.band t.band ∈
              (PacketFormula.transition (C := (X.jet array).toCore X.nodes_pos)
                t.sign t.band t.prefixValues terms.toList).atoms := by
            rw [mem_transition_atoms]
            exact Or.inr ⟨c, by rwa [Finset.mem_toList], Or.inl rfl⟩
          have hmemE : PacketAtom.logarithm (C := (X.jet array).toCore X.nodes_pos)
              t.sign t.band t.band ∈ entries := by
            simpa only [entries, List.mem_toFinset] using hmemlog
          rw [hval _ hmemE x]
          exact exp_flagLogarithms X.extension _
            (Set.mem_iInter.mp hx ⟨PacketAtom.logarithm (C := (X.jet array).toCore X.nodes_pos)
              t.sign t.band t.band, hmemE⟩) t.band
        have hchildval : ∀ c ∈ terms,
            v (PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues c)) x =
              X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x := by
          intro c hc
          have hmemchild : PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues c) ∈ entries := by
            simp only [entries, List.mem_toFinset]
            rw [mem_transition_atoms]
            exact Or.inr ⟨c, by rwa [Finset.mem_toList], Or.inr rfl⟩
          rw [hval _ hmemchild x]
          exact raw_value X array t.sign (PacketLabel.child t.band t.prefixValues c) _ x
        have hsum : (terms.toList.map (fun c : ℝ =>
            Complex.exp (-(c : ℂ) * Complex.exp (v (PacketAtom.logarithm t.sign t.band t.band) x)) *
              v (PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues c)) x)).sum =
            ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales X.extension x t.band) *
              X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x := by
          rw [Finset.sum_map_toList]
          exact Finset.sum_congr rfl fun c hc => by rw [hlogexp c hc, hchildval c hc]
        have hparentval : v (PacketAtom.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩) x =
            X.rawFun array t.sign ⟨t.band.castSucc, t.prefixValues⟩ x := by
          rw [hval _ hparentmem x]
          exact raw_value X array t.sign ⟨t.band.castSucc, t.prefixValues⟩ _ x
        rw [transition_eval, hparentval, hsum, MixedChargeChart.transitionFun]
    · exact ⟨∅, fun _ _ => 0, fun h => absurd h hz⟩
  choose W v hW using hex
  refine ⟨{ atom_domains := hD
            jet := fun word' z => complexIndependentJet word'
              ((PacketFormula.transition t.sign t.band t.prefixValues terms.toList).eval (v z))
              ((T.test i).input z)
            local_formula := fun z hz =>
              ⟨W z, v z, (hW z hz).1, (hW z hz).2.1, (hW z hz).2.2.1,
                (hW z hz).2.2.2.1, fun _ => rfl⟩ }, ?_⟩
  intro word' z hz
  exact complexIndependentJet_congr (hW z hz).1 (fun x hx => (hW z hz).2.2.2.2 x hx) word'
    (hW z hz).2.1

end Hilbert16.MixedLayers
