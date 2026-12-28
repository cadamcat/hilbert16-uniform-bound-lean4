import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceTransitions
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawTransitions
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-!
# Explicit background transition jets and canonical truncation corrections

Source: 04-calculus.tex:101–109,141–158,291–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra Set
open scoped BigOperators Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Explicit jets retain every differentiated exponential and background child. -/
def frameBackgroundRemainderJet {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : Finset ℝ) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (E.background sign j l).jet word z - ∑ c ∈ terms,
    ((wordSplits word).map fun uv => transitionWeightJet E sign j c uv.1 z *
      (E.backgroundRaw l sign (PacketLabel.child j 0 c)).jet uv.2 z).sum

private theorem backgroundFormula_eval_eq (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : List ℝ) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.backgroundTransition l sign j terms).eval v x =
      v (.background sign j l) x - (terms.map fun c : ℝ =>
        Complex.exp (-(c : ℂ) * Complex.exp (v (.logarithm sign j j) x)) *
          v (.backgroundRaw l sign (PacketLabel.child j 0 c)) x).sum := by
  unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.eval, formula_sum_eval, List.map_map, Function.comp_def]
  rw [neg_one_mul]
  rfl

/-- Actual child domains give a local formula evaluation on the
selected part of the fringe. Source: 04-calculus.tex:46–77,101–109,141–158. -/
def frameBackgroundTransitionFormulaEvaluation
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : Finset ℝ)
    {D : Set ℂ} (fringe : D ⊆ (T.geometry.room sign j).fringe)
    (hchild : ∀ c ∈ terms, D ⊆
      E.backgroundRawDomain l sign (PacketLabel.child j 0 c)) :
    FormulaEvaluation E (PacketFormula.backgroundTransition l sign j terms.toList)
      D := by
  classical
  let f : PacketFormula C :=
    PacketFormula.backgroundTransition l sign j terms.toList
  have atoms : ∀ a ∈ f.atoms,
      a = .background sign j l ∨
        ∃ c ∈ terms,
          a = .logarithm sign j j ∨
            a = .backgroundRaw l sign (PacketLabel.child j 0 c) := by
    intro a ha
    simpa [f, PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms, PacketFormula.mem_atoms_sum] using ha
  have domains : ∀ a ∈ f.atoms,
      D ⊆ a.domain E := by
    intro a ha
    rcases atoms a ha with rfl | ⟨c, hc, rfl | rfl⟩
    · exact fun _ hz => (fringe hz).1
    · exact fun _ hz => (fringe hz).1
    · exact hchild c hc
  refine
    { atom_domains := domains
      jet := frameBackgroundRemainderJet E l sign j terms
      local_formula := fun z hz => ?_ }
  let allAtoms : Finset (PacketAtom C) :=
    insert (.background sign j l)
      (insert (.logarithm sign j j)
        (terms.image fun c => PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 c)))
  have hmem_parent : PacketAtom.background sign j l ∈ allAtoms :=
    Finset.mem_insert_self _ _
  have hmem_log : PacketAtom.logarithm sign j j ∈ allAtoms :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hmem_child : ∀ c ∈ terms,
      PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 c) ∈ allAtoms :=
    fun c hc => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc))
  have hmem_atoms : ∀ a ∈ f.atoms, a ∈ allAtoms := by
    intro a ha
    rcases atoms a ha with rfl | ⟨c, hc, rfl | rfl⟩
    · exact hmem_parent
    · exact hmem_log
    · exact hmem_child c hc
  have allDomains : ∀ a ∈ allAtoms,
      D ⊆ a.domain E := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact fun _ hz => (fringe hz).1
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · exact fun _ hz => (fringe hz).1
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
        exact hchild c hc
  let r : ∀ a : allAtoms, RepresentativeAt a.val.function
      ((a.val.evaluation E).lift) (T.input z) :=
    fun a => Classical.choose ((a.val.evaluation E).sample_representative
      (allDomains a.val a.property hz))
  let W := ⋂ a : allAtoms, a.val.function.domain (r a).representative
  let v : PacketAtom C → ComplexSpace (n + k) → ℂ :=
    fun a => if h : a ∈ allAtoms then
      a.function.value (r ⟨a, h⟩).representative else 0
  have hW : IsOpen W := isOpen_iInter_of_finite fun a =>
    a.val.function.domain_open (r a).representative
  have hzW : T.input z ∈ W :=
    Set.mem_iInter.mpr fun a => (r a).contains
  have hv_smooth : ∀ a (ha : a ∈ allAtoms), ContDiffOn ℝ (⊤ : ℕ∞) (v a) W := by
    intro a ha
    rw [show v a = a.function.value (r ⟨a, ha⟩).representative from dite_eq_left ha]
    exact (a.function.smooth (r ⟨a, ha⟩).representative).mono
      (fun x hx => Set.mem_iInter.mp hx ⟨a, ha⟩)
  have hv_diff : ∀ a (ha : a ∈ allAtoms) u y, y ∈ W →
      DifferentiableAt ℝ (complexIndependentJet u (v a)) y :=
    fun a ha u y hy => smooth_jets_differentiable (v a) W hW (hv_smooth a ha) u y hy
  have hv_jet : ∀ a (ha : a ∈ allAtoms) u,
      complexIndependentJet u (v a) (T.input z) = (a.evaluation E).jet u z := by
    intro a ha u
    rw [show v a = a.function.value (r ⟨a, ha⟩).representative from dite_eq_left ha]
    exact (evaluation_jet_at_representative (a.evaluation E) (allDomains a ha hz) (r ⟨a, ha⟩) u).symm
  let Jl : ComplexSpace (n + k) → ℂ := v (.logarithm sign j j)
  have hJl_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Jl W := hv_smooth _ hmem_log
  have hJl_diff : ∀ u y, y ∈ W → DifferentiableAt ℝ (complexIndependentJet u Jl) y :=
    hv_diff _ hmem_log
  have hexpJl_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (Jl y)) W := hJl_smooth.cexp
  have hexpJl_diff : ∀ u y, y ∈ W →
      DifferentiableAt ℝ (complexIndependentJet u (fun y => Complex.exp (Jl y))) y :=
    smooth_jets_differentiable _ W hW hexpJl_smooth
  have hh_smooth : ∀ c : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => -(c : ℂ) * Complex.exp (Jl y)) W :=
    fun _ => contDiffOn_const.mul hexpJl_smooth
  have hh_diff : ∀ (c : ℝ) u y, y ∈ W →
      DifferentiableAt ℝ (complexIndependentJet u (fun y => -(c : ℂ) * Complex.exp (Jl y))) y :=
    fun c => smooth_jets_differentiable _ W hW (hh_smooth c)
  have hw_smooth : ∀ c : ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y))) W :=
    fun c => (hh_smooth c).cexp
  have hw_diff : ∀ (c : ℝ) u y, y ∈ W →
      DifferentiableAt ℝ
        (complexIndependentJet u (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y)))) y :=
    fun c => smooth_jets_differentiable _ W hW (hw_smooth c)
  have hF_smooth : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y)) *
        v (.backgroundRaw l sign (PacketLabel.child j 0 c)) y) W :=
    fun c hc => (hw_smooth c).mul (hv_smooth _ (hmem_child c hc))
  have hF_diff : ∀ c ∈ terms, ∀ u y, y ∈ W →
      DifferentiableAt ℝ (complexIndependentJet u
        (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y)) *
          v (.backgroundRaw l sign (PacketLabel.child j 0 c)) y)) y :=
    fun c hc => smooth_jets_differentiable _ W hW (hF_smooth c hc)
  have hJl0 : Jl (T.input z) = (E.logarithm sign j j).jet [] z :=
    hv_jet (.logarithm sign j j) hmem_log []
  have hexpJl_jet : ∀ u,
      complexIndependentJet u (fun y => Complex.exp (Jl y)) (T.input z) =
        expScaleJet E sign j u z := by
    intro u
    rw [expJetForm_correct u Jl W hW hJl_diff (T.input z) hzW]
    unfold expScaleJet expJetEval
    rw [hJl0]
    congr 1
    apply list_sum_congr
    intro p _
    obtain ⟨k_coeff, us⟩ := p
    change k_coeff * ((us.map fun u' => complexIndependentJet u' Jl (T.input z)).prod) =
      k_coeff * ((us.map fun u' => (E.logarithm sign j j).jet u' z).prod)
    congr 1
    congr 1
    apply List.map_congr_left
    intro u' _
    exact hv_jet (.logarithm sign j j) hmem_log u'
  have hh_jet : ∀ (c : ℝ) u,
      complexIndependentJet u (fun y => -(c : ℂ) * Complex.exp (Jl y)) (T.input z) =
        -(c : ℂ) * expScaleJet E sign j u z := by
    intro c u
    rw [complexIndependentJet_const_mul u (-(c : ℂ)) (fun y => Complex.exp (Jl y))
      W hW (hh_diff c) hexpJl_diff (T.input z) hzW, hexpJl_jet u]
  have hw_jet : ∀ (c : ℝ) q₁,
      complexIndependentJet q₁ (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y))) (T.input z) =
        transitionWeightJet E sign j c q₁ z := by
    intro c q₁
    rw [expJetForm_correct q₁ (fun y => -(c : ℂ) * Complex.exp (Jl y))
      W hW (hh_diff c) (T.input z) hzW]
    unfold transitionWeightJet expJetEval
    rw [hJl0]
    congr 1
    apply list_sum_congr
    intro p _
    obtain ⟨k_coeff, us⟩ := p
    change k_coeff * ((us.map fun u' =>
        complexIndependentJet u' (fun y => -(c : ℂ) * Complex.exp (Jl y)) (T.input z)).prod) =
      k_coeff * ((us.map fun u' => -(c : ℂ) * expScaleJet E sign j u' z).prod)
    congr 1
    congr 1
    apply List.map_congr_left
    intro u' _
    exact hh_jet c u'
  have hF_jet : ∀ c ∈ terms, ∀ word,
      complexIndependentJet word
        (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y)) *
          v (.backgroundRaw l sign (PacketLabel.child j 0 c)) y) (T.input z) =
        ((wordSplits word).map fun qp =>
          transitionWeightJet E sign j c qp.1 z *
            (E.backgroundRaw l sign (PacketLabel.child j 0 c)).jet qp.2 z).sum := by
    intro c hc word
    rw [complexIndependentJet_mul_all_explicit word
      (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y)))
      (v (.backgroundRaw l sign (PacketLabel.child j 0 c)))
      W hW (hw_diff c) (hv_diff _ (hmem_child c hc)) (T.input z) hzW]
    apply list_sum_congr
    intro qp _
    rw [hw_jet c qp.1, hv_jet (.backgroundRaw l sign (PacketLabel.child j 0 c))
      (hmem_child c hc) qp.2]
    rfl
  have hfeval : f.eval v = fun x =>
      v (.background sign j l) x -
        ∑ c ∈ terms,
          Complex.exp (-(c : ℂ) * Complex.exp (Jl x)) *
            v (.backgroundRaw l sign (PacketLabel.child j 0 c)) x := by
    funext x
    rw [show f = PacketFormula.backgroundTransition l sign j terms.toList from rfl,
      backgroundFormula_eval_eq, Finset.sum_map_toList]
  refine ⟨W, v, hW, hzW, ?_, ?_, ?_⟩
  · intro a ha
    have ha' : a ∈ allAtoms := hmem_atoms a ha
    refine ⟨(r ⟨a, ha'⟩).representative, (r ⟨a, ha'⟩).same_lift,
      fun x hx => Set.mem_iInter.mp hx ⟨a, ha'⟩, ?_⟩
    intro x _
    exact congrFun (dite_eq_left ha') x
  · intro x _
    simp [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.RegularAt, PacketFormula.regular_sum]
  · intro word
    rw [hfeval, remainder_jet_expand (v (.background sign j l))
      terms (fun c y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y)) *
        v (.backgroundRaw l sign (PacketLabel.child j 0 c)) y)
      word W hW (hv_diff _ hmem_parent) hF_diff (T.input z) hzW]
    unfold frameBackgroundRemainderJet
    congr 1
    · exact (hv_jet (.background sign j l) hmem_parent word).symm
    · exact Finset.sum_congr rfl (fun c hc => (hF_jet c hc word).symm)

/-- Every local background transition formula has the same explicit independent jets
on its own part of the fringe. Source: 04-calculus.tex:46–77,101–109,141–158. -/
theorem frameBackgroundFormula_jet_eq
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : Finset ℝ)
    {D : Set ℂ} (fringe : D ⊆ (T.geometry.room sign j).fringe)
    (V : FormulaEvaluation E (PacketFormula.backgroundTransition l sign j terms.toList) D)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ D) :
    V.jet word z = frameBackgroundRemainderJet E l sign j terms word z := by
  have hchild : ∀ c ∈ terms, D ⊆
      E.backgroundRawDomain l sign (PacketLabel.child j 0 c) := by
    intro c hc
    apply V.atom_domains (.backgroundRaw l sign (PacketLabel.child j 0 c))
    change _ ∈ [_] ++ ([] ++ (PacketFormula.sum _).atoms)
    apply List.mem_append_right
    apply List.mem_append_right
    apply (formula_sum_atoms _ _).mpr
    exact ⟨_, List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩,
      by simp [PacketFormula.atoms]⟩
  exact formulaEvaluation_jet_unique V
    (frameBackgroundTransitionFormulaEvaluation E l sign j terms fringe hchild) word hz hz

/-- Enlarging a background truncation subtracts exactly the added weighted child jets. -/
theorem frameBackgroundRemainderJet_enlarge
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (l : Fin m) (sign : Bool) (j : Fin m)
    {terms terms' : Finset ℝ} (hterms : terms ⊆ terms')
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    frameBackgroundRemainderJet E l sign j terms' word z =
      frameBackgroundRemainderJet E l sign j terms word z -
        ∑ c ∈ terms' \ terms,
          ((wordSplits word).map fun uv => transitionWeightJet E sign j c uv.1 z *
            (E.backgroundRaw l sign (PacketLabel.child j 0 c)).jet uv.2 z).sum := by
  classical
  have hs := Finset.sum_sdiff hterms (f := fun c =>
    ((wordSplits word).map fun uv => transitionWeightJet E sign j c uv.1 z *
      (E.backgroundRaw l sign (PacketLabel.child j 0 c)).jet uv.2 z).sum)
  unfold frameBackgroundRemainderJet
  rw [← hs]
  ring

/-- The canonical background remainder is controlled by the old bound and the added child jets
on the admitted fringe. Source: 04-calculus.tex:46–77,101–109,141–158,288–313. -/
theorem frameUniformBackground_source_norm_le
    {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (T.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundTransition T E l sign j M H K) (i : ι)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (z : ℂ) (hz : z ∈ ((T.test i).geometry.room sign j).fringe)
    (hr : (T.test i).InWindow H z.re) :
    ‖frameBackgroundRemainderJet (E i) l sign j
      (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 M).terms word z‖ ≤
      K * Real.exp (-M * (((T.test i).geometry.determination sign j).scale j z).re) +
        ∑ c ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 M).terms \ U.truncation.terms,
          ‖((wordSplits word).map fun uv => transitionWeightJet (E i) sign j c uv.1 z *
            ((E i).backgroundRaw l sign (PacketLabel.child j 0 c)).jet uv.2 z).sum‖ := by
  rw [frameBackgroundRemainderJet_enlarge (E i) l sign j
    (truncation_terms_subset_source U.truncation U.truncation_terms) word z]
  have hold := U.estimate i word hw z ⟨hz,hr⟩
  rw [frameBackgroundFormula_jet_eq (E i) l sign j U.truncation.terms
    (fun _ hz => hz.1) (U.evaluation i) word z ⟨hz,hr⟩] at hold
  exact (norm_sub_le _ _).trans (add_le_add hold (norm_sum_le _ _))

/-- A bound for the finitely many added children transfers the old estimate to the canonical truncation
on the admitted fringe. Source: 04-calculus.tex:46–77,101–109,141–158,288–313. -/
theorem frameUniformBackground_source_estimate
    {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (T.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m} {K D : ℝ}
    (U : UniformBackgroundTransition T E l sign j M H K) (i : ι)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (z : ℂ) (hz : z ∈ ((T.test i).geometry.room sign j).fringe)
    (hr : (T.test i).InWindow H z.re)
    (hextra : ∀ c ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 M).terms \ U.truncation.terms,
      ‖((wordSplits word).map fun uv => transitionWeightJet (E i) sign j c uv.1 z *
        ((E i).backgroundRaw l sign (PacketLabel.child j 0 c)).jet uv.2 z).sum‖ ≤
        D * Real.exp (-M * (((T.test i).geometry.determination sign j).scale j z).re)) :
    ‖frameBackgroundRemainderJet (E i) l sign j
      (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 M).terms word z‖ ≤
      (K + (((sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 M).terms \ U.truncation.terms).card : ℝ) * D) *
        Real.exp (-M * (((T.test i).geometry.determination sign j).scale j z).re) := by
  refine (frameUniformBackground_source_norm_le U i word hw z hz hr).trans ?_
  calc
    _ ≤ K * Real.exp (-M * (((T.test i).geometry.determination sign j).scale j z).re) +
        ∑ _c ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 M).terms \ U.truncation.terms,
          D * Real.exp (-M * (((T.test i).geometry.determination sign j).scale j z).re) :=
      add_le_add le_rfl (Finset.sum_le_sum hextra)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

end Hilbert16.FramePolynomial
