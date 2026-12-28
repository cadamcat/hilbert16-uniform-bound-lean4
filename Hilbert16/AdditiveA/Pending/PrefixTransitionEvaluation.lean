import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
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
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.FlagFreeLogExp
import Hilbert16.OneRateLayers.Pending.FlagLogAnalytic
import Hilbert16.OneRateLayers.Pending.FlagLogDependent
import Hilbert16.OneRateLayers.Pending.FlagLogFree
import Hilbert16.OneRateLayers.Pending.TransitionWindow
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.Retest.FormalArray
/-!
# Formula evaluations of the transitions of the additive jet
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/- Proof sketch. Mirror `layer_transitionEvaluation` (`OneRateLayers/Pending/LayerTransitionEvaluation.lean`,
proved; copy its private atom/sum lemmas). The atoms of the transition formula are the parent raw
label and the children `PacketLabel.child t.band t.prefixValues c`, `c ∈ terms`, with their
exponentials; their domains contain the fringe (the covered parent, the plan's child labels;
`transition_parent_mem_labels_local`, `PrefixValues.lean`). Local formula: by `hE` (re-evaluation
keeps the raw functions of the jet) every representative of a raw label of `E' i` has the value
`additiveRawFun` (cases of `additiveRaw`, `ChargeChart.lean`: `holomorphicLiftedFunction` values for
the root/central, absent, terminal labels; `additivePrefixRaw` value `fun _ => additivePrefixValue`
after the lead), and the exponential atom is `exp (-c Z_j)` with `flagScales` single-valued; so
the formula agrees with `additiveTransitionFun` near each fringe point, and the jets agree
(`complexIndependentJet_eventuallyEq`). -/
/-- Atoms of a sum of packet formulas are the atoms of the summands. -/
private theorem prefixTrans_mem_atoms_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (a : PacketAtom C) (fs : List (PacketFormula C)) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ _
    simp only [List.mem_append, ih, List.mem_cons]
    aesop

/-- A sum of packet formulas is regular where all its summands are. -/
private theorem prefixTrans_regular_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).RegularAt v x ↔ ∀ f ∈ fs, f.RegularAt v x := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.RegularAt]
  | cons f fs ih =>
    change f.RegularAt v x ∧ (PacketFormula.sum fs).RegularAt v x ↔ _
    simp only [ih, List.mem_cons, forall_eq_or_imp]

/-- Evaluation of a sum of packet formulas is the sum of the evaluations. -/
private theorem prefixTrans_eval_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.eval v x + (PacketFormula.sum fs).eval v x = _
    rw [ih]
    rfl

/-- The evaluation of a transition formula: the parent value minus the children's values times
their extracted exponentials. -/
private theorem prefixTrans_eval_transition {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (j : Fin m) (α : Space j.val) (l : List ℝ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α l).eval v x =
      v (.raw sign ⟨j.castSucc, α⟩) x -
        ((l.map fun (a : ℝ) => Complex.exp (-(a : ℂ) * Complex.exp (v (.logarithm sign j j) x)) *
          v (.raw sign (PacketLabel.child j α a)) x).sum) := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.eval, prefixTrans_eval_sum, List.map_map, Function.comp_def,
    neg_one_mul, sub_eq_add_neg]

/-- A transition formula is regular everywhere (it has no inverse atom). -/
private theorem prefixTrans_regular_transition {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α terms).RegularAt v x := by
  simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.RegularAt, prefixTrans_regular_sum]

/-- The atoms of a transition formula: the parent raw atom, the logarithm atom and the children. -/
private theorem prefixTrans_mem_atoms_transition {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) (a : PacketAtom C) :
    a ∈ (PacketFormula.transition sign j α terms).atoms ↔
      a = .raw sign ⟨j.castSucc, α⟩ ∨
        ∃ γ ∈ terms, a = .logarithm sign j j ∨ a = .raw sign (PacketLabel.child j α γ) := by
  simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.atoms, prefixTrans_mem_atoms_sum]

/-- Functions with equal germs at a point have equal complex independent jets there. -/
private theorem prefixTrans_complexJet_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : f =ᶠ[nhds x] g) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f =ᶠ[nhds x] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons slot word ih =>
      have hd := ih.fderiv (𝕜 := ℝ)
      filter_upwards [hd] with y hy
      simp only [complexIndependentJet, hy]

/-- The exponentials of the chart logarithms of a determination are the chart scales, on the
domain of the determination. The scale system is solved by the same triangular fixed point as the
logarithm system: the exponentials of the logarithm vector solve the scale step. -/
private theorem prefixTrans_exp_flagLogarithms {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (t : FlagLift F) {x : ComplexSpace (n + k)}
    (hx : x ∈ flagLogDomain E t) (i : Fin m) :
    Complex.exp (flagLogarithms E t x i) = flagScales E x i := by
  classical
  have hfree : x ∈ flagFreeLogDomain t := hx.1
  have hfix : flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x)
      (fun j => Complex.exp (flagLogVector F (E.background (complexOrdinaryPart x))
        (flagFreeLog t x) j)) =
      fun j => Complex.exp (flagLogVector F (E.background (complexOrdinaryPart x))
        (flagFreeLog t x) j) := by
    funext j
    by_cases hj : j ∈ Set.range F.freeNode
    · obtain ⟨l, rfl⟩ := hj
      have hmem : F.freeNode l ∈ Set.range F.freeNode := ⟨l, rfl⟩
      have hch : Classical.choose hmem = l := F.freeNode.injective (Classical.choose_spec hmem)
      rw [flagScaleStep, dif_pos hmem, hch, flagLogVector_free, exp_flagFreeLog t hfree l]
      rfl
    · rw [flagScaleStep, dif_neg hj, flagLogVector_dependent F _ (flagFreeLog t x) hj]
  have key := flagScaleVector_eq_fixed_local F (E.background (complexOrdinaryPart x))
    (complexFreePart x) _ hfix
  rw [flagLogarithms, flagScales, key]

/-- Every representative of a raw function of the additive jet has the value `additiveRawFun`. -/
private theorem prefixTrans_raw_value (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (α : PacketLabel m)
    (r : (((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
      (additiveMap_nodes_pos hmodel G)).raw sign α).Representative)
    (x : ComplexSpace (n + k)) :
    (((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
      (additiveMap_nodes_pos hmodel G)).raw sign α).value r x =
      additiveRawFun hmodel X G word sign α x := by
  classical
  show (additiveRaw X (additiveChartData G) word
      (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      (additivePrefixRaw hmodel X G word) sign α).value r x = _
  by_cases h0 : α.1 = 0
  · have hraw : additiveRaw X (additiveChartData G) word
        (additiveTree X G word (additivePrefixData_mk hmodel X G word))
        (additivePrefixRaw hmodel X G word) sign α =
        additiveCentral X (additiveChartData G) word := by
      unfold additiveRaw
      rw [if_pos h0]
    refine Eq.trans (liftedFunction_value_transport_local hraw r x) ?_
    have hfun : additiveRawFun hmodel X G word sign α = fun x =>
        X.jet word ((additiveChartData G).clock0Val x) ((additiveChartData G).clock1Val x)
          ((additiveChartData G).boundedOrd (complexOrdinaryPart x)) := by
      unfold additiveRawFun
      rw [if_pos h0]
    rw [hfun]
    rfl
  · by_cases ha : labelAbsent_local
        (additiveTree X G word (additivePrefixData_mk hmodel X G word)) sign α
    · have hraw : additiveRaw X (additiveChartData G) word
          (additiveTree X G word (additivePrefixData_mk hmodel X G word))
          (additivePrefixRaw hmodel X G word) sign α =
          zeroLifted_local (FlagLift F) (n + k) := by
        unfold additiveRaw
        rw [if_neg h0, if_pos ha]
      refine Eq.trans (liftedFunction_value_transport_local hraw r x) ?_
      have hfun : additiveRawFun hmodel X G word sign α = fun _ => (0 : ℂ) := by
        unfold additiveRawFun
        rw [if_neg h0, if_pos ha]
      rw [hfun]
      rfl
    · by_cases hl : α.1 = Fin.last m
      · have hraw : additiveRaw X (additiveChartData G) word
            (additiveTree X G word (additivePrefixData_mk hmodel X G word))
            (additivePrefixRaw hmodel X G word) sign α =
            ordinaryCoefficientLift_local
              (flagCoefficient_local (((additiveTree X G word
                (additivePrefixData_mk hmodel X G word)).array sign).coeff
                (exponentOfCoordinates m (leafExponent_local α hl))))
              (FlagLift F) := by
          unfold additiveRaw
          rw [if_neg h0, if_neg ha, dif_pos hl]
        refine Eq.trans (liftedFunction_value_transport_local hraw r x) ?_
        have hfun : additiveRawFun hmodel X G word sign α = fun x =>
            (flagCoefficient_local (((additiveTree X G word
              (additivePrefixData_mk hmodel X G word)).array sign).coeff
              (exponentOfCoordinates m (leafExponent_local α hl)))).value
              (complexOrdinaryPart x) := by
          unfold additiveRawFun
          rw [if_neg h0, if_neg ha, dif_pos hl]
        rw [hfun]
        rfl
      · have hraw : additiveRaw X (additiveChartData G) word
            (additiveTree X G word (additivePrefixData_mk hmodel X G word))
            (additivePrefixRaw hmodel X G word) sign α =
            additivePrefixRaw hmodel X G word sign α := by
          unfold additiveRaw
          rw [if_neg h0, if_neg ha, dif_neg hl]
        by_cases hle : α.1.val ≤ (additiveOuterLeadNode hmodel G).val
        · have hp : additivePrefixRaw hmodel X G word sign α =
              additiveCentral X (additiveChartData G) word := dif_pos hle
          have hfun : additiveRawFun hmodel X G word sign α = fun x =>
              X.jet word ((additiveChartData G).clock0Val x)
                ((additiveChartData G).clock1Val x)
                ((additiveChartData G).boundedOrd (complexOrdinaryPart x)) := by
            unfold additiveRawFun
            rw [if_neg h0, if_neg ha, dif_neg hl, if_pos hle]
          refine Eq.trans (liftedFunction_value_transport_local hraw r x) ?_
          refine Eq.trans (liftedFunction_value_transport_local hp (hraw ▸ r) x) ?_
          rw [hfun]
          rfl
        · have hp : additivePrefixRaw hmodel X G word sign α =
              { Representative := FlagLift F
                tag := id
                domain := fun _ => additivePrefixRawDomain hmodel X G sign α.1.val
                domain_open := fun _ => isOpen_additivePrefixRawDomain hmodel X G sign α.1.val
                value := fun _ => additivePrefixValue hmodel X G word sign α.1.val
                  (Nat.lt_succ_iff.mp α.1.isLt) α.2
                smooth := fun _ => contDiffOn_additivePrefixValue_rawDomain hmodel X G word sign α.1.val
                  (Nat.lt_succ_iff.mp α.1.isLt) α.2
                overlap := fun _ _ _ _ _ => rfl } := dif_neg hle
          have hfun : additiveRawFun hmodel X G word sign α =
              additivePrefixValue hmodel X G word sign α.1.val
                (Nat.lt_succ_iff.mp α.1.isLt) α.2 := by
            unfold additiveRawFun
            rw [if_neg h0, if_neg ha, dif_neg hl, if_neg hle]
          refine Eq.trans (liftedFunction_value_transport_local hraw r x) ?_
          refine Eq.trans (liftedFunction_value_transport_local hp (hraw ▸ r) x) ?_
          rw [hfun]

/-- Each chart re-evaluation of the additive jet has formula evaluations of its transitions whose
jets are the jets of `additiveTransitionFun` at the test input. Source: `07-regular.tex:433–509`.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem additive_transitionEvaluation (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (hE : ∀ i, ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i))
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (H : RateThreshold m)
    (cover : ∀ i (z : ℂ), (T.test i).InWindow H z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z) (i : ι) :
    ∃ ev : FormulaEvaluation (E' i) (PacketFormula.transition t.sign t.band t.prefixValues
        ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms.toList)
        ((T.test i).admittedRegion H t.sign t.band .fringe),
      ∀ word' z, z ∈ ((T.test i).admittedRegion H t.sign t.band .fringe) →
        ev.jet word' z = complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z) := by
  classical
  let plan := additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R'
  let core := (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
    (additiveMap_nodes_pos hmodel G)
  let Q := plan.truncation t ht
  let terms := Q.terms
  let f : PacketFormula core :=
    PacketFormula.transition t.sign t.band t.prefixValues terms.toList
  let D_fringe := ((T.test i).admittedRegion H t.sign t.band .fringe)
  have h_domains : ∀ a ∈ f.atoms, D_fringe ⊆ a.domain (E' i) := by
    intro a ha
    rcases (prefixTrans_mem_atoms_transition t.sign t.band t.prefixValues terms.toList a).mp ha
      with rfl | ⟨γ, hγ, rfl | rfl⟩
    · intro z hz
      have hparent := transition_parent_mem_labels_local hmodel X G word
        (additivePrefixData_mk hmodel X G word) R' t ht
      exact transition_parent_domain (seed i) (E' i) (hE i).domain t hparent H (cover i) hz
    · intro z hz
      exact hz.1.1
    · intro z hz
      have hγ_terms : γ ∈ terms := Finset.mem_toList.mp hγ
      have huse := plan.child_use t ht γ hγ_terms
      exact transition_child_domain (seed i) (E' i) (hE i).domain t γ huse H (cover i) hz
  have h_local : ∀ z ∈ D_fringe,
      ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom core → ComplexSpace (n + k) → ℂ),
        IsOpen W ∧ (T.test i).input z ∈ W ∧
        (∀ a ∈ f.atoms, ∃ r : a.function.Representative,
          a.function.tag r = (a.evaluation (E' i)).lift ∧ W ⊆ a.function.domain r ∧
            Set.EqOn (v a) (a.function.value r) W) ∧
        (∀ x ∈ W, f.RegularAt v x) ∧
        ∀ word', complexIndependentJet word' (additiveTransitionFun hmodel X G word t terms)
            ((T.test i).input z) =
          complexIndependentJet word' (f.eval v) ((T.test i).input z) := by
    intro z hz
    let entries : Finset (PacketAtom core) := f.atoms.toFinset
    let r : ∀ a : entries, RepresentativeAt a.val.function ((a.val.evaluation (E' i)).lift)
        ((T.test i).input z) :=
      fun a => Classical.choose ((a.val.evaluation (E' i)).sample_representative
        (h_domains a.val (List.mem_toFinset.mp a.property) hz))
    let W := ⋂ a : entries, a.val.function.domain (r a).representative
    have hW : IsOpen W :=
      isOpen_iInter_of_finite fun a => a.val.function.domain_open (r a).representative
    have hzW : (T.test i).input z ∈ W := Set.mem_iInter.mpr fun a => (r a).contains
    let v : PacketAtom core → ComplexSpace (n + k) → ℂ :=
      fun a => if h : a ∈ entries then a.function.value (r ⟨a, h⟩).representative else fun _ => 0
    refine ⟨W, v, hW, hzW, ?_, ?_, ?_⟩
    · intro a ha
      have ha_entries : a ∈ entries := List.mem_toFinset.mpr ha
      refine ⟨(r ⟨a, ha_entries⟩).representative, (r ⟨a, ha_entries⟩).same_lift,
        fun x hx => Set.mem_iInter.mp hx ⟨a, ha_entries⟩, ?_⟩
      intro x _
      dsimp only [v]
      rw [dif_pos ha_entries]
    · intro x _
      exact prefixTrans_regular_transition v t.sign t.band t.prefixValues terms.toList x
    · intro word'
      have h_eqOn : Set.EqOn (f.eval v) (additiveTransitionFun hmodel X G word t terms) W := by
        intro x hx
        have hfeval : (f.eval v) x =
            v (PacketAtom.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩) x -
              ∑ c ∈ terms,
                Complex.exp (-(c : ℂ) * Complex.exp (v (PacketAtom.logarithm t.sign t.band t.band) x)) *
                  v (PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues c)) x := by
          change (PacketFormula.transition t.sign t.band t.prefixValues terms.toList).eval v x = _
          rw [prefixTrans_eval_transition, Finset.sum_map_toList]
        rw [hfeval]
        unfold additiveTransitionFun
        let a_parent : PacketAtom core := PacketAtom.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩
        have hparent_atom : a_parent ∈ entries := by
          apply List.mem_toFinset.mpr
          exact (prefixTrans_mem_atoms_transition t.sign t.band t.prefixValues terms.toList
            a_parent).mpr (Or.inl rfl)
        have hparent_val : v a_parent x =
            additiveRawFun hmodel X G word t.sign ⟨t.band.castSucc, t.prefixValues⟩ x := by
          have hva_parent : v a_parent x =
              a_parent.function.value (r ⟨a_parent, hparent_atom⟩).representative x := by
            dsimp only [v]
            rw [dif_pos hparent_atom]
          rw [hva_parent]
          exact prefixTrans_raw_value hmodel X G word t.sign ⟨t.band.castSucc, t.prefixValues⟩
            (r ⟨a_parent, hparent_atom⟩).representative x
        rw [hparent_val]
        congr 1
        apply Finset.sum_congr rfl
        intro c hc
        have hc_list : c ∈ terms.toList := Finset.mem_toList.mpr hc
        let a_child : PacketAtom core :=
          PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues c)
        have hchild_atom : a_child ∈ entries := by
          apply List.mem_toFinset.mpr
          exact (prefixTrans_mem_atoms_transition t.sign t.band t.prefixValues terms.toList
            a_child).mpr (Or.inr ⟨c, hc_list, Or.inr rfl⟩)
        have hchild_val : v a_child x =
            additiveRawFun hmodel X G word t.sign (PacketLabel.child t.band t.prefixValues c) x := by
          have hva_child : v a_child x =
              a_child.function.value (r ⟨a_child, hchild_atom⟩).representative x := by
            dsimp only [v]
            rw [dif_pos hchild_atom]
          rw [hva_child]
          exact prefixTrans_raw_value hmodel X G word t.sign
            (PacketLabel.child t.band t.prefixValues c) (r ⟨a_child, hchild_atom⟩).representative x
        let a_log : PacketAtom core := PacketAtom.logarithm t.sign t.band t.band
        have hlog_atom : a_log ∈ entries := by
          apply List.mem_toFinset.mpr
          exact (prefixTrans_mem_atoms_transition t.sign t.band t.prefixValues terms.toList
            a_log).mpr (Or.inr ⟨c, hc_list, Or.inl rfl⟩)
        have hlog_val : Complex.exp (v a_log x) = flagScales (additiveChartExtension G) x t.band := by
          have hva_log : v a_log x = a_log.function.value (r ⟨a_log, hlog_atom⟩).representative x := by
            dsimp only [v]
            rw [dif_pos hlog_atom]
          rw [hva_log]
          have hx_dom : x ∈ a_log.function.domain (r ⟨a_log, hlog_atom⟩).representative :=
            Set.mem_iInter.mp hx ⟨a_log, hlog_atom⟩
          exact prefixTrans_exp_flagLogarithms (additiveChartExtension G)
            (r ⟨a_log, hlog_atom⟩).representative hx_dom t.band
        rw [hchild_val, hlog_val]
      have h_ev : f.eval v =ᶠ[nhds ((T.test i).input z)]
          additiveTransitionFun hmodel X G word t terms :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, hW.mem_nhds hzW, h_eqOn⟩
      exact ((prefixTrans_complexJet_eventuallyEq h_ev word').self_of_nhds).symm
  refine ⟨⟨h_domains, fun word' z => complexIndependentJet word'
      (additiveTransitionFun hmodel X G word t terms) ((T.test i).input z), h_local⟩, ?_⟩
  intro word' z hz
  rfl

end Hilbert16.AdditiveA
