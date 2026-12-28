import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.Pending.ExpFlagLogarithms
import Hilbert16.OneRateLayers.Pending.LayerTransitionEvaluation
import Hilbert16.OneRateLayers.Pending.RawBoundsAssembly
import Hilbert16.OneRateLayers.Pending.TransitionWindow
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableRawValue
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StableTransitionDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Formula evaluations of the transitions of a stable jet

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private theorem complexIndependentJet_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : f =ᶠ[𝓝 x] g) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f =ᶠ[𝓝 x] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons slot word ih =>
      have hd := ih.fderiv (𝕜 := ℝ)
      filter_upwards [hd] with y hy
      simp only [complexIndependentJet, hy]

private theorem mem_atoms_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (a : PacketAtom C) (fs : List (PacketFormula C)) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ _
    simp only [List.mem_append, ih, List.mem_cons]
    aesop

private theorem regular_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).RegularAt v x ↔ ∀ f ∈ fs, f.RegularAt v x := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.RegularAt]
  | cons f fs ih =>
    change f.RegularAt v x ∧ (PacketFormula.sum fs).RegularAt v x ↔ _
    simp only [ih, List.mem_cons, forall_eq_or_imp]

private theorem packetFormula_eval_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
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

private theorem transition_eval_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (j : Fin m) (α : Space j.val) (l : List ℝ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α l).eval v x =
      v (.raw sign ⟨j.castSucc, α⟩) x -
        ((l.map fun (a : ℝ) => Complex.exp (-(a : ℂ) * Complex.exp (v (.logarithm sign j j) x)) *
          v (.raw sign (PacketLabel.child j α a)) x).sum) := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.eval, packetFormula_eval_sum, List.map_map, Function.comp_def,
    neg_one_mul, sub_eq_add_neg]

private theorem transition_regular {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α terms).RegularAt v x := by
  simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.RegularAt, regular_sum]

private theorem mem_atoms_transition_iff {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) (a : PacketAtom C) :
    a ∈ (PacketFormula.transition sign j α terms).atoms ↔
      a = .raw sign ⟨j.castSucc, α⟩ ∨
        ∃ γ ∈ terms, a = .logarithm sign j j ∨ a = .raw sign (PacketLabel.child j α γ) := by
  simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.atoms, mem_atoms_sum]

/- Proof sketch. Model: `PacketCalculus.bandMonomialFormulaEvaluation` (logarithm atoms) and
`formulaEvaluationOfActualSources` (raw atoms). Atoms of `PacketFormula.transition` (`PacketFormula.mem_atoms_sum`,
AffineSourceTransitions.lean): the raw atom of the label, the raw atoms of the children `c ∈ terms` and the
logarithm atom `(sign, band, band)`. Domains on the fringe: children from the plan's `child_use` (region `.fringe`,
the covered raw domains), the label from the plan's requested labels (`buildInitialSourcePlan` keeps the
request's uses), the logarithm atom on the whole room. At `z` take `W` the intersection of the local
representative neighbourhoods of the finitely many atoms (`locally_represented`), `v` = the representative values;
raw values are `stableRawFun` (`stableCore_raw_value`), and `exp (exp-free logarithm) = flagScales` on `W ∩ flagLogDomain`
(`exp_flagLogarithms`; the formula uses `exp (atom logarithm)`). So `f.eval v = stableTransitionFun … ` on `W`
(`PacketFormula.eval_sum`, `Finset.sum_toList`), and the jets agree at `T.input z` (`complexIndependentJet` depends
only on the germ: `Filter.EventuallyEq` on the open `W`). `RegularAt`: the transition has no `inv`. -/
/-- Every transition of the plan of a stable jet has a formula evaluation on the fringe of its band whose jets are
those of `stableTransitionFun` with the plan's terms at the test input.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem stable_transitionEvaluation (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (H : RateThreshold m)
    (cover : ∀ i (z : ℂ), (T.test i).InWindow H z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z) (i : ι) :
    ∃ ev : FormulaEvaluation (E' i) (PacketFormula.transition t.sign t.band t.prefixValues
        ((stableRequestPlan X C hC A word R').truncation t ht).terms.toList)
        ((T.test i).admittedRegion H t.sign t.band .fringe),
      ∀ word' z, z ∈ ((T.test i).admittedRegion H t.sign t.band .fringe) →
        ev.jet word' z = complexIndependentJet word'
          (stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms)
          ((T.test i).input z) := by
  classical
  let plan := stableRequestPlan X C hC A word R'
  let Q := plan.truncation t ht
  let terms := Q.terms
  let f : PacketFormula (stableCore X C hC A word) :=
    PacketFormula.transition t.sign t.band t.prefixValues terms.toList
  let D_fringe := ((T.test i).admittedRegion H t.sign t.band .fringe)
  have h_domains : ∀ a ∈ f.atoms, D_fringe ⊆ a.domain (E' i) := by
    intro a ha
    rcases (mem_atoms_transition_iff t.sign t.band t.prefixValues terms.toList a).mp ha with rfl | ⟨γ, hγ, rfl | rfl⟩
    · intro z hz
      have hparent := (buildInitialSourcePlan (stableCore X C hC A word) R').parent_requested t ht
      exact transition_parent_domain (seed i) (E' i) (hE i).domain t hparent H (cover i) hz
    · intro z hz
      exact hz.1.1
    · intro z hz
      have hγ_terms : γ ∈ terms := Finset.mem_toList.mp hγ
      have huse := plan.child_use t ht γ hγ_terms
      exact transition_child_domain (seed i) (E' i) (hE i).domain t γ huse H (cover i) hz
  have h_local : ∀ z ∈ D_fringe,
      ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom (stableCore X C hC A word) → ComplexSpace (n + k) → ℂ),
        IsOpen W ∧ (T.test i).input z ∈ W ∧
        (∀ a ∈ f.atoms, ∃ r : a.function.Representative,
          a.function.tag r = (a.evaluation (E' i)).lift ∧ W ⊆ a.function.domain r ∧
            Set.EqOn (v a) (a.function.value r) W) ∧
        (∀ x ∈ W, f.RegularAt v x) ∧
        ∀ word', complexIndependentJet word' (stableTransitionFun X C A word t terms) ((T.test i).input z) =
          complexIndependentJet word' (f.eval v) ((T.test i).input z) := by
    intro z hz
    let entries : Finset (PacketAtom (stableCore X C hC A word)) := f.atoms.toFinset
    let r : ∀ a : entries, RepresentativeAt a.val.function ((a.val.evaluation (E' i)).lift) ((T.test i).input z) :=
      fun a => Classical.choose ((a.val.evaluation (E' i)).sample_representative
        (h_domains a.val (List.mem_toFinset.mp a.property) hz))
    let W := ⋂ a : entries, a.val.function.domain (r a).representative
    have hW : IsOpen W := isOpen_iInter_of_finite fun a => a.val.function.domain_open (r a).representative
    have hzW : (T.test i).input z ∈ W := Set.mem_iInter.mpr fun a => (r a).contains
    let v : PacketAtom (stableCore X C hC A word) → ComplexSpace (n + k) → ℂ :=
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
      exact transition_regular v t.sign t.band t.prefixValues terms.toList x
    · intro word'
      have h_eqOn : Set.EqOn (f.eval v) (stableTransitionFun X C A word t terms) W := by
        intro x hx
        have hfeval : (f.eval v) x =
            v (PacketAtom.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩) x -
              ∑ c ∈ terms,
                Complex.exp (-(c : ℂ) * Complex.exp (v (PacketAtom.logarithm t.sign t.band t.band) x)) *
                  v (PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues c)) x := by
          change (PacketFormula.transition t.sign t.band t.prefixValues terms.toList).eval v x = _
          rw [transition_eval_eq, Finset.sum_map_toList]
        rw [hfeval]
        unfold stableTransitionFun
        let a_parent : PacketAtom (stableCore X C hC A word) := PacketAtom.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩
        have hparent_atom : a_parent ∈ entries := by
          apply List.mem_toFinset.mpr
          exact (mem_atoms_transition_iff t.sign t.band t.prefixValues terms.toList a_parent).mpr (Or.inl rfl)
        have hparent_val : v a_parent x = stableRawFun X C A word t.sign ⟨t.band.castSucc, t.prefixValues⟩ x := by
          have hva_parent : v a_parent x = a_parent.function.value (r ⟨a_parent, hparent_atom⟩).representative x := by
            dsimp only [v]
            rw [dif_pos hparent_atom]
          rw [hva_parent]
          exact stableCore_raw_value X C hC A word t.sign ⟨t.band.castSucc, t.prefixValues⟩
            (r ⟨a_parent, hparent_atom⟩).representative x
        rw [hparent_val]
        congr 1
        apply Finset.sum_congr rfl
        intro c hc
        have hc_list : c ∈ terms.toList := Finset.mem_toList.mpr hc
        let a_child : PacketAtom (stableCore X C hC A word) :=
          PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues c)
        have hchild_atom : a_child ∈ entries := by
          apply List.mem_toFinset.mpr
          exact (mem_atoms_transition_iff t.sign t.band t.prefixValues terms.toList a_child).mpr
            (Or.inr ⟨c, hc_list, Or.inr rfl⟩)
        have hchild_val : v a_child x =
            stableRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x := by
          have hva_child : v a_child x = a_child.function.value (r ⟨a_child, hchild_atom⟩).representative x := by
            dsimp only [v]
            rw [dif_pos hchild_atom]
          rw [hva_child]
          exact stableCore_raw_value X C hC A word t.sign (PacketLabel.child t.band t.prefixValues c)
            (r ⟨a_child, hchild_atom⟩).representative x
        let a_log : PacketAtom (stableCore X C hC A word) :=
          PacketAtom.logarithm t.sign t.band t.band
        have hlog_atom : a_log ∈ entries := by
          apply List.mem_toFinset.mpr
          exact (mem_atoms_transition_iff t.sign t.band t.prefixValues terms.toList a_log).mpr
            (Or.inr ⟨c, hc_list, Or.inl rfl⟩)
        have hlog_val : Complex.exp (v a_log x) = flagScales (stableChartExtension A) x t.band := by
          have hva_log : v a_log x = a_log.function.value (r ⟨a_log, hlog_atom⟩).representative x := by
            dsimp only [v]
            rw [dif_pos hlog_atom]
          rw [hva_log]
          have hx_dom : x ∈ a_log.function.domain (r ⟨a_log, hlog_atom⟩).representative :=
            Set.mem_iInter.mp hx ⟨a_log, hlog_atom⟩
          exact exp_flagLogarithms (stableChartExtension A)
            (r ⟨a_log, hlog_atom⟩).representative hx_dom t.band
        rw [hchild_val, hlog_val]
      have h_ev : f.eval v =ᶠ[𝓝 ((T.test i).input z)] stableTransitionFun X C A word t terms :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, hW.mem_nhds hzW, h_eqOn⟩
      exact ((complexIndependentJet_eventuallyEq h_ev word').self_of_nhds).symm
  refine ⟨⟨h_domains, fun word' z => complexIndependentJet word'
      (stableTransitionFun X C A word t terms) ((T.test i).input z), h_local⟩, ?_⟩
  intro word' z hz
  rfl

end Hilbert16.OneRateLayers
