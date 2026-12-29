import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.FlagCalculus.SourceDefects
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.Blueprint.FlagCalculus.AffineSourceTransitions
import Hilbert16.Blueprint.FlagCalculus.SourceResponses
import Hilbert16.PacketCalculus.BandFormulaEvaluation
/-!
# Raw jet identities for the displayed exponential monomial

Sub-lemmas of `monomialEstimates` (MonomialSkeleton.lean): the displayed
tail is depth-zero, so every proper nonterminal label is the constant-zero
raw function and every full-length label is an ordinary lift. Jets of those
raws are therefore the constant-zero jets and the ordinary-coefficient jets
composed with the ordinary projection. The root (current monomial) bounds
are the remaining analytic piece, handled separately.
Source: 04-calculus.tex:337–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Transport a representative value along a raw-function equality. -/
theorem raw_value_of_eq {Tag : Type} {d : ℕ} {g k : LiftedFunction Tag d}
    (h : g = k) (r : g.Representative) (x : ComplexSpace d) :
    g.value r x = k.value (cast (congrArg LiftedFunction.Representative h) r) x := by
  subst h
  rfl

/-- Full-length-label raw jets are ordinary-coefficient jets precomposed with
the ordinary projection. -/
theorem displayedLeafRaw_jet (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (α : PacketLabel m) (h : α.1.val = m) (h0 : α.1.val ≠ 0)
    (D : Set ℂ) (input : ℂ → ComplexSpace (n + k))
    (E : LiftedEvaluation (displayedRaw F C γ scaleCoeff scaleRep sign α) D input)
    (z : ℂ) (hz : z ∈ D) (word : List (ComplexDerivativeSlot (n + k))) :
    E.jet word z = complexIndependentJet word
      (fun x => (displayedCoeff F C γ scaleCoeff scaleRep sign (castLeaf α h)).value
        (ordinaryProjection x)) (input z) := by
  have hraw : displayedRaw F C γ scaleCoeff scaleRep sign α =
      ordinaryLifted Tag k
        (displayedCoeff F C γ scaleCoeff scaleRep sign (castLeaf α h)) :=
    displayedRaw_of_leaf F C γ scaleCoeff scaleRep sign α h h0
  obtain ⟨W, r, _, hzW, _, hlocal⟩ := E.locally_represented z hz
  have hjet := (hlocal z ⟨hzW, hz⟩).2 word
  have hfun : (displayedRaw F C γ scaleCoeff scaleRep sign α).value r =
      fun x => (displayedCoeff F C γ scaleCoeff scaleRep sign
        (castLeaf α h)).value (ordinaryProjection x) := by
    funext y
    have h1 := raw_value_of_eq hraw r y
    exact h1.trans rfl
  rw [hfun] at hjet
  exact hjet

/-- `logPlusNorm` vanishes at zero. -/
theorem logPlusNorm_zero : logPlusNorm (0 : ℂ) = 0 := by
  unfold logPlusNorm
  simp

/-- Elementary exponential dominance over any fixed polynomial power `(1 + x) ^ N`
once `x ≥ N + N^2 * (N + 1)`. -/
theorem one_add_pow_le_exp_of_ge (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : (N : ℝ) + (N : ℝ) * (N : ℝ) * ((N : ℝ) + 1) ≤ x) :
    (1 + x) ^ N ≤ Real.exp x := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 : (1 + x) / ((N : ℝ) + 1) ≤ Real.exp ((1 + x) / ((N : ℝ) + 1)) :=
    le_trans (by linarith) (Real.add_one_le_exp ((1 + x) / ((N : ℝ) + 1)))
  have h2 : ((1 + x) / ((N : ℝ) + 1)) ^ N ≤
      Real.exp ((N : ℝ) * ((1 + x) / ((N : ℝ) + 1))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) h1 N
  have h3 : ((N : ℝ) + 1) ^ N ≤ Real.exp ((N : ℝ) * (N : ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (N : ℝ)]) N
  have h4 : (1 + x) ^ N = ((1 + x) / ((N : ℝ) + 1)) ^ N * ((N : ℝ) + 1) ^ N := by
    rw [← mul_pow, div_mul_cancel₀ _ (ne_of_gt hN1)]
  rw [h4]
  refine le_trans (mul_le_mul h2 h3 (by positivity) (Real.exp_nonneg _)) ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hmul : ((N : ℝ) * ((1 + x) / ((N : ℝ) + 1)) + (N : ℝ) * (N : ℝ)) * ((N : ℝ) + 1) ≤
      x * ((N : ℝ) + 1) := by
    have h_eq : ((N : ℝ) * ((1 + x) / ((N : ℝ) + 1)) + (N : ℝ) * (N : ℝ)) * ((N : ℝ) + 1) =
        (N : ℝ) * (1 + x) + (N : ℝ) * (N : ℝ) * ((N : ℝ) + 1) := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hN1)]
    linarith
  exact le_of_mul_le_mul_right hmul hN1

/-- Explicit logarithm threshold ensuring `1 ≤ P.scale j u / (1 + P.referenceLog j u) ^ N`
for every band `j : Fin m`. -/
def scaleThreshold (m : ℕ) (N : ℕ) : RateThreshold m :=
  ⟨List.ofFn (fun j : Fin m =>
    (RateExpression.logarithm j, (N : ℝ) + (N : ℝ) * (N : ℝ) * ((N : ℝ) + 1)))⟩

/-- Every comparison expression in `scaleThreshold m N` appears in `A.threshold`. -/
theorem scaleThreshold_expressions {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (N : ℕ) :
    ∀ e ∈ (scaleThreshold m N).comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
  intro e he
  rcases List.mem_ofFn.mp he with ⟨j, rfl⟩
  obtain ⟨t, ht, hteq⟩ := A.logarithm_comparisons j
  exact ⟨t, ht, hteq.symm⟩

/-- Every comparison expression in `scaleThreshold m N` diverges along each test path. -/
theorem scaleThreshold_comparisons_diverge {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (N : ℕ) (i : ι) :
    ∀ e ∈ (scaleThreshold m N).comparisons,
      Filter.Tendsto (e.1.eval (A.test i).path) Filter.atTop Filter.atTop := by
  intro e he
  obtain ⟨t, ht, hteq⟩ := scaleThreshold_expressions A N e he
  rw [hteq]
  exact A.comparisons_diverge i t ht

/-- Every normalization request in the displayed working request is realized
on its owning band room by the lifted band-monomial formula evaluation.
Discharges the `normalization` field of `DisplayedEstimatesInput`
unconditionally. -/
def displayedNormalization (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι)
    (E : ∀ i, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (A.test i))
    (i : ι) (sign : Bool) (r : NormalizationRequest m)
    (_ : r ∈ ((displayedMergeRequest F C γ scaleCoeff scaleRep R Q)).normalizations) :
    FormulaEvaluation (E i) (PacketFormula.normalization sign r.band r.exponent)
      ((A.test i).geometry.room sign r.band).domain := by
  simpa only [neg_neg] using
    bandMonomialFormulaEvaluation (E i) sign r.band (fun l => -r.exponent l)

/-- A requested background atom is available at its actual point
of use, including a use on the preceding fringe.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,141–158. -/
theorem displayedBackgroundDomain (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b)
    {T : PacketTest F n b (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)}
    (E : PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep) T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (l : Fin m)
    {z : ℂ} (cover : T.CoverAt E.domain E.backgroundRawDomain z)
    (hd : T.BackgroundDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)
      l sign ⟨j.castSucc, α⟩ z) :
    z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, α⟩ := by
  obtain ⟨v, hv, hs, hb, he, ho, hz⟩ := hd
  have h := cover.2 v hv l hb ho hz
  rw [hs, he] at h
  exact h

/-- Each atom is covered on its selected source region, with the
threshold of the actual family.
Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:95–127,407–415. -/
theorem displayedRequestedSourceDomain (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b}
    (R : PacketRequest m n k b)
    {T : PacketTest F n b (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)}
    (E : PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep) T)
    (sign : Bool) (j : Fin m)
    (a : PacketAtom (displayedCore F C γ scaleCoeff scaleRep))
    (requested : RequestedSourceObject
      ((displayedMergeRequest F C γ scaleCoeff scaleRep R Q)) sign j a)
    {H : RateThreshold m}
    (cover : ∀ z : ℂ, T.InWindow H z.re → T.CoverAt E.domain E.backgroundRawDomain z) :
    T.sourceRegion H sign j a ⊆ a.domain E := by
  intro z hz
  have atPoint := cover z hz.1.2
  rcases requested with ⟨α, rfl, _⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, _⟩
  · exact atPoint.1 sign _ hz.2
  · exact hz.1.1.1
  · exact displayedBackgroundDomain F C γ scaleCoeff scaleRep R E sign j α l atPoint hz.2

open scoped Topology

/-- Explicit jet of the current-band scale `exp(log_{sign, j, j})` expressed
in terms of the evaluation jets `(E.logarithm sign j j).jet`. -/
def expScaleJet {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T)
    (sign : Bool) (j : Fin m) (u : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (((expJetForm u).map fun p =>
    p.1 * ((p.2.map fun u' => (E.logarithm sign j j).jet u' z).prod)).sum) *
    Complex.exp ((E.logarithm sign j j).jet [] z)

/-- Explicit jet of the transition weight `exp(-c * exp(log_{sign, j, j}))`
expressed in terms of `expScaleJet`. -/
def transitionWeightJet {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T)
    (sign : Bool) (j : Fin m) (c : ℝ) (q₁ : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (((expJetForm q₁).map fun p =>
    p.1 * ((p.2.map fun u => -(c : ℂ) * expScaleJet E sign j u z).prod)).sum) *
    Complex.exp (-(c : ℂ) * Complex.exp ((E.logarithm sign j j).jet [] z))

/-- Explicit independent jet of the truncated transition remainder formula at `z`,
expressed purely in terms of the evaluation jets of the parent raw, child raws,
and current-band logarithm. -/
def transitionRemainderJet {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T)
    (t : TransitionRequest m) (terms : Finset ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (E.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet word z -
    ∑ c ∈ terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet E t.sign t.band c qp.1 z *
          (E.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum

/-- The transition jet uses only the points of the owning fringe where
both the parent and every retained child are available.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,141–158,291–306. -/
def transitionFormulaEvaluationOn {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T)
    (t : TransitionRequest m) (terms : Finset ℝ)
    {D : Set ℂ} (hD : D ⊆ (T.geometry.room t.sign t.band).fringe)
    (hparent : D ⊆
      E.domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hchild : ∀ c ∈ terms, D ⊆
      E.domain t.sign (PacketLabel.child t.band t.prefixValues c)) :
    FormulaEvaluation E (PacketFormula.transition t.sign t.band t.prefixValues terms.toList)
      D := by
  classical
  let f : PacketFormula C' :=
    PacketFormula.transition t.sign t.band t.prefixValues terms.toList
  have atoms : ∀ a ∈ f.atoms,
      a = .raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∨
        ∃ c ∈ terms,
          a = .logarithm t.sign t.band t.band ∨
            a = .raw t.sign (PacketLabel.child t.band t.prefixValues c) := by
    intro a ha
    simpa [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms, PacketFormula.mem_atoms_sum] using ha
  have domains : ∀ a ∈ f.atoms,
      D ⊆ a.domain E := by
    intro a ha
    rcases atoms a ha with rfl | ⟨c, hc, rfl | rfl⟩
    · exact hparent
    · exact fun _ hz => (hD hz).1
    · exact hchild c hc
  refine
    { atom_domains := domains
      jet := transitionRemainderJet E t terms
      local_formula := fun z hz => ?_ }
  let allAtoms : Finset (PacketAtom C') :=
    insert (.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩)
      (insert (.logarithm t.sign t.band t.band)
        (terms.image fun c => PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues c)))
  have hmem_parent : PacketAtom.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∈ allAtoms :=
    Finset.mem_insert_self _ _
  have hmem_log : PacketAtom.logarithm t.sign t.band t.band ∈ allAtoms :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hmem_child : ∀ c ∈ terms,
      PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues c) ∈ allAtoms :=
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
    · exact hparent
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · exact fun _ hz => (hD hz).1
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
        exact hchild c hc
  let r : ∀ a : allAtoms, RepresentativeAt a.val.function
      ((a.val.evaluation E).lift) (T.input z) :=
    fun a => Classical.choose ((a.val.evaluation E).sample_representative
      (allDomains a.val a.property hz))
  let W := ⋂ a : allAtoms, a.val.function.domain (r a).representative
  let v : PacketAtom C' → ComplexSpace (n + k) → ℂ :=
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
  let Jl : ComplexSpace (n + k) → ℂ := v (.logarithm t.sign t.band t.band)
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
        v (.raw t.sign (PacketLabel.child t.band t.prefixValues c)) y) W :=
    fun c hc => (hw_smooth c).mul (hv_smooth _ (hmem_child c hc))
  have hF_diff : ∀ c ∈ terms, ∀ u y, y ∈ W →
      DifferentiableAt ℝ (complexIndependentJet u
        (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y)) *
          v (.raw t.sign (PacketLabel.child t.band t.prefixValues c)) y)) y :=
    fun c hc => smooth_jets_differentiable _ W hW (hF_smooth c hc)
  have hJl0 : Jl (T.input z) = (E.logarithm t.sign t.band t.band).jet [] z :=
    hv_jet (.logarithm t.sign t.band t.band) hmem_log []
  have hexpJl_jet : ∀ u,
      complexIndependentJet u (fun y => Complex.exp (Jl y)) (T.input z) =
        expScaleJet E t.sign t.band u z := by
    intro u
    rw [expJetForm_correct u Jl W hW hJl_diff (T.input z) hzW]
    unfold expScaleJet expJetEval
    rw [hJl0]
    congr 1
    apply list_sum_congr
    intro p _
    obtain ⟨k_coeff, us⟩ := p
    change k_coeff * ((us.map fun u' => complexIndependentJet u' Jl (T.input z)).prod) =
      k_coeff * ((us.map fun u' => (E.logarithm t.sign t.band t.band).jet u' z).prod)
    congr 1
    congr 1
    apply List.map_congr_left
    intro u' _
    exact hv_jet (.logarithm t.sign t.band t.band) hmem_log u'
  have hh_jet : ∀ (c : ℝ) u,
      complexIndependentJet u (fun y => -(c : ℂ) * Complex.exp (Jl y)) (T.input z) =
        -(c : ℂ) * expScaleJet E t.sign t.band u z := by
    intro c u
    rw [complexIndependentJet_const_mul u (-(c : ℂ)) (fun y => Complex.exp (Jl y))
      W hW (hh_diff c) hexpJl_diff (T.input z) hzW, hexpJl_jet u]
  have hw_jet : ∀ (c : ℝ) q₁,
      complexIndependentJet q₁ (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y))) (T.input z) =
        transitionWeightJet E t.sign t.band c q₁ z := by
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
      k_coeff * ((us.map fun u' => -(c : ℂ) * expScaleJet E t.sign t.band u' z).prod)
    congr 1
    congr 1
    apply List.map_congr_left
    intro u' _
    exact hh_jet c u'
  have hF_jet : ∀ c ∈ terms, ∀ word,
      complexIndependentJet word
        (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y)) *
          v (.raw t.sign (PacketLabel.child t.band t.prefixValues c)) y) (T.input z) =
        ((wordSplits word).map fun qp =>
          transitionWeightJet E t.sign t.band c qp.1 z *
            (E.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum := by
    intro c hc word
    rw [complexIndependentJet_mul_all_explicit word
      (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y)))
      (v (.raw t.sign (PacketLabel.child t.band t.prefixValues c)))
      W hW (hw_diff c) (hv_diff _ (hmem_child c hc)) (T.input z) hzW]
    apply list_sum_congr
    intro qp _
    rw [hw_jet c qp.1, hv_jet (.raw t.sign (PacketLabel.child t.band t.prefixValues c))
      (hmem_child c hc) qp.2]
    rfl
  have hfeval : f.eval v = fun x =>
      v (.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩) x -
        ∑ c ∈ terms,
          Complex.exp (-(c : ℂ) * Complex.exp (Jl x)) *
            v (.raw t.sign (PacketLabel.child t.band t.prefixValues c)) x := by
    funext x
    rw [show f = PacketFormula.transition t.sign t.band t.prefixValues terms.toList from rfl,
      transition_eval_eq, Finset.sum_map_toList]
  refine ⟨W, v, hW, hzW, ?_, ?_, ?_⟩
  · intro a ha
    have ha' : a ∈ allAtoms := hmem_atoms a ha
    refine ⟨(r ⟨a, ha'⟩).representative, (r ⟨a, ha'⟩).same_lift,
      fun x hx => Set.mem_iInter.mp hx ⟨a, ha'⟩, ?_⟩
    intro x _
    exact congrFun (dite_eq_left ha') x
  · intro x _
    simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.RegularAt, PacketFormula.regular_sum]
  · intro word
    rw [hfeval, remainder_jet_expand (v (.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩))
      terms (fun c y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y)) *
        v (.raw t.sign (PacketLabel.child t.band t.prefixValues c)) y)
      word W hW (hv_diff _ hmem_parent) hF_diff (T.input z) hzW]
    unfold transitionRemainderJet
    congr 1
    · exact (hv_jet (.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩) hmem_parent word).symm
    · exact Finset.sum_congr rfl (fun c hc => (hF_jet c hc word).symm)

/-- For any `room : CurrentRoom C' sign band` representing the band room at `z`,
the independent jet of `y ↦ exp(-c * room.scaleValue band y)` at `T.input z`
equals `transitionWeightJet E sign band c word z`. -/
theorem transitionWeightJet_eq_complexIndependentJet
    {C' : PacketCore Tag F n b} {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    (E : PacketEvaluation C' T) (sign : Bool) (band : Fin m) (c : ℝ)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign band).domain)
    (room : CurrentRoom C' sign band)
    (hroom : T.input z ∈ room.domain)
    (htag : room.lift = E.lift sign band) :
    complexIndependentJet word
        (fun y => Complex.exp (-(c : ℂ) * room.scaleValue band y)) (T.input z) =
      transitionWeightJet E sign band c word z := by
  let rL := room.logarithm band
  let W := (C'.logarithm sign band band).domain rL
  let Jl := (C'.logarithm sign band band).value rL
  have hW : IsOpen W := (C'.logarithm sign band band).domain_open rL
  have hzW : T.input z ∈ W := ((room.mem_domain (T.input z)).mp hroom).1 band
  have hLtag : (C'.logarithm sign band band).tag rL = (E.logarithm sign band band).lift :=
    (room.logarithm_lift band).trans (htag.trans (E.logarithm_lift sign band band).symm)
  have hJl_jet : ∀ u, complexIndependentJet u Jl (T.input z) =
      (E.logarithm sign band band).jet u z :=
    fun u => (evaluation_jet_at_representative (E.logarithm sign band band) hz ⟨rL, hzW, hLtag⟩ u).symm
  have hJl0 : Jl (T.input z) = (E.logarithm sign band band).jet [] z := hJl_jet []
  have hJl_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Jl W := (C'.logarithm sign band band).smooth rL
  have hJl_diff : ∀ u y, y ∈ W → DifferentiableAt ℝ (complexIndependentJet u Jl) y :=
    smooth_jets_differentiable Jl W hW hJl_smooth
  have hexpJl_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (Jl y)) W := hJl_smooth.cexp
  have hexpJl_diff : ∀ u y, y ∈ W →
      DifferentiableAt ℝ (complexIndependentJet u (fun y => Complex.exp (Jl y))) y :=
    smooth_jets_differentiable _ W hW hexpJl_smooth
  have hh_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => -(c : ℂ) * Complex.exp (Jl y)) W :=
    contDiffOn_const.mul hexpJl_smooth
  have hh_diff : ∀ u y, y ∈ W →
      DifferentiableAt ℝ (complexIndependentJet u (fun y => -(c : ℂ) * Complex.exp (Jl y))) y :=
    smooth_jets_differentiable _ W hW hh_smooth
  have hexpJl_jet : ∀ u,
      complexIndependentJet u (fun y => Complex.exp (Jl y)) (T.input z) =
        expScaleJet E sign band u z := by
    intro u
    rw [expJetForm_correct u Jl W hW hJl_diff (T.input z) hzW]
    unfold expScaleJet expJetEval
    rw [hJl0]
    congr 1
    apply list_sum_congr
    intro p _
    obtain ⟨k_coeff, us⟩ := p
    change k_coeff * ((us.map fun u' => complexIndependentJet u' Jl (T.input z)).prod) =
      k_coeff * ((us.map fun u' => (E.logarithm sign band band).jet u' z).prod)
    congr 1
    congr 1
    apply List.map_congr_left
    intro u' _
    exact hJl_jet u'
  have hh_jet : ∀ u,
      complexIndependentJet u (fun y => -(c : ℂ) * Complex.exp (Jl y)) (T.input z) =
        -(c : ℂ) * expScaleJet E sign band u z := by
    intro u
    rw [complexIndependentJet_const_mul u (-(c : ℂ)) (fun y => Complex.exp (Jl y))
      W hW hh_diff hexpJl_diff (T.input z) hzW, hexpJl_jet u]
  change complexIndependentJet word (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Jl y))) (T.input z) =
    transitionWeightJet E sign band c word z
  rw [expJetForm_correct word (fun y => -(c : ℂ) * Complex.exp (Jl y))
    W hW hh_diff (T.input z) hzW]
  unfold transitionWeightJet expJetEval
  rw [hJl0]
  congr 1
  apply list_sum_congr
  intro p _
  obtain ⟨k_coeff, us⟩ := p
  change k_coeff * ((us.map fun u' =>
      complexIndependentJet u' (fun y => -(c : ℂ) * Complex.exp (Jl y)) (T.input z)).prod) =
    k_coeff * ((us.map fun u' => -(c : ℂ) * expScaleJet E sign band u' z).prod)
  congr 1
  congr 1
  apply List.map_congr_left
  intro u' _
  exact hh_jet u'

end Hilbert16.ExponentialMonomial
