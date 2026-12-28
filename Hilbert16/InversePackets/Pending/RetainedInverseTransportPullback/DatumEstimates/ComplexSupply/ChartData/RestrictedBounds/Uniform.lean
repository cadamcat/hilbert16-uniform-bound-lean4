import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FormulaStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FamilyCertificate
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Evaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Sources
/-! # Uniform bounds with retained transition cuts on smaller chart rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.ControlledResponse

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {rs : FlagPacketResponse A seed}

private theorem geometry_scale_eq {P Q : FreePath F}
    (G : AngularGeometry P) (H : AngularGeometry Q) (path : P = Q)
    (determination : HEq G.determination H.determination)
    (sign : Bool) (j : Fin m) (z : ℂ) :
    (G.determination sign j).scale j z = (H.determination sign j).scale j z := by
  cases path
  have h := eq_of_heq determination
  exact congrArg (fun d => (d sign j).scale j z) h

private theorem atom_jet_eq (W : NarrowedResponse rs) (i : ι) (atom : PacketAtom C)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (atom.evaluation (W.restrictedEvaluation i)).jet word z =
      (atom.evaluation (rs.evaluation i)).jet word z :=
  congrArg (fun f => f word z) ((W.evaluationAgreement i).atom_jets atom)

private theorem narrowed_scale_eq (W : NarrowedResponse rs) (i : ι)
    (sign : Bool) (j : Fin m) (z : ℂ) :
    ((W.family.test i).geometry.determination sign j).scale j z =
      ((rs.family.test i).geometry.determination sign j).scale j z := by
  have hp := W.path i
  have hd := W.determination i
  exact geometry_scale_eq _ _ hp hd sign j z

private theorem narrowed_belowSide_subset (W : NarrowedResponse rs) (i : ι)
    (sign : Bool) (j : Fin m) :
    ((W.family.test i).geometry.room sign j).belowSide ⊆
      ((rs.family.test i).geometry.room sign j).belowSide := by
  intro z hz
  exact ⟨W.domains i sign j hz.1, by simpa only [W.side i sign j] using hz.2⟩

/-- Uniform bounds on the narrowed full evaluation, retaining the original
constants, indexed source lists and exact raw-transition truncations.
Source: 03-separation.tex:91–205; 04-calculus.tex:46–77,101–127. -/
structure NarrowedUniformBounds (W : NarrowedResponse rs)
    (B : UniformPacketBounds rs.family rs.evaluation) where
  bounds : UniformPacketBounds W.family W.restrictedEvaluation
  constant : bounds.constant = B.constant
  threshold : bounds.threshold = B.threshold
  joinPrecision : bounds.joinPrecision = B.joinPrecision
  fringePrecision : bounds.fringePrecision = B.fringePrecision
  sourceCount : bounds.sourceCount = B.sourceCount
  sourcePrecision : bounds.sourcePrecision = B.sourcePrecision
  counts : ∀ i sign j atom ha word hw direction,
    (bounds.sources i sign j atom ha word hw direction).count =
      (B.sources i sign j atom ha word hw direction).count
  terms : ∀ i sign j atom ha word hw direction
      (q : Fin (bounds.sources i sign j atom ha word hw direction).count),
    PacketSourceStartRestriction
      ((B.sources i sign j atom ha word hw direction).source
        (Fin.cast (counts i sign j atom ha word hw direction) q))
      ((bounds.sources i sign j atom ha word hw direction).source q)
      (W.family.test i).geometry.commonStart
  transition_cuts : ∀ t ht, (bounds.transition t ht).truncation =
    (B.transition t ht).truncation

private theorem packetFormula_sum_atoms (fs : List (PacketFormula C)) :
    (PacketFormula.sum fs).atoms = fs.flatMap PacketFormula.atoms := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      change PacketFormula.atoms f ++ (PacketFormula.sum fs).atoms =
        PacketFormula.atoms f ++ List.flatMap PacketFormula.atoms fs
      rw [ih]

private theorem transition_atoms_mem_cases (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) (atom : PacketAtom C)
    (h : atom ∈ (PacketFormula.transition sign j α terms).atoms) :
    atom = .raw sign ⟨j.castSucc, α⟩ ∨ atom = .logarithm sign j j ∨
      ∃ a ∈ terms, atom = .raw sign (PacketLabel.child j α a) := by
  have h' : atom = .raw sign ⟨j.castSucc, α⟩ ∨
      ∃ a ∈ terms, atom = .logarithm sign j j ∨
        atom = .raw sign (PacketLabel.child j α a) := by
    simpa [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      packetFormula_sum_atoms, PacketFormula.atoms, List.mem_append,
      List.mem_flatMap] using h
  rcases h' with hraw | ⟨a, ha, hterm⟩
  · exact Or.inl hraw
  · rcases hterm with hlog | hchild
    · exact Or.inr (Or.inl hlog)
    · exact Or.inr (Or.inr ⟨a, ha, hchild⟩)

/-- Restrict all uniform bounds of the response itself, without choosing
another truncation or another evaluation. Source: 03-separation.tex:91–205;
04-calculus.tex:46–77,101–127. -/
theorem NarrowedResponse.uniformBounds_exists (W : NarrowedResponse rs)
    (B : UniformPacketBounds rs.family rs.evaluation) :
    Nonempty (NarrowedUniformBounds W B) := by
  classical
  let restrictedSource := fun (i : ι) (sign : Bool) (j : Fin m) (atom : PacketAtom C)
      (ha : RequestedSourceObject R sign j atom)
      (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
      (direction : DefectDirection (n + k)) =>
    Classical.choice (W.sourceDecomposition_exists i ha
      (B.sources i sign j atom ha word hw direction))
  have hstart : ∀ i, (rs.family.test i).workingAnchor - R.backstep ≤
      (W.family.test i).workingAnchor - R.backstep :=
    fun i => sub_le_sub_right (W.anchor_response i) _
  have hready : ∀ i u, B.threshold.Ready (W.family.test i).path u →
      B.threshold.Ready (rs.family.test i).path u :=
    fun i u h => by rwa [W.path i] at h
  have hwin : ∀ i u, (W.family.test i).InWindow B.threshold u →
      (rs.family.test i).InWindow B.threshold u :=
    fun i u h => ⟨(hstart i).trans h.1, hready i u h.2⟩
  let bounds : UniformPacketBounds W.family W.restrictedEvaluation := {
    constant := B.constant
    constant_positive := B.constant_positive
    threshold := B.threshold
    threshold_expressions := by
      intro e he
      simpa only [W.threshold] using B.threshold_expressions e he
    coverage := by
      intro i z hz
      have hc := B.coverage i z (hwin i z.re hz)
      rw [(W.evaluationAgreement i).domains, (W.evaluationAgreement i).backgroundRawDomains]
      exact PacketTest.coverAt_mono (W.ownerRegion_subset i) hc
    comparisons_diverge := by
      intro i e he
      simpa only [W.path i] using B.comparisons_diverge i e he
    raw_growth := by
      intro i sign j α word hw z hz
      have hjet : ((W.restrictedEvaluation i).raw sign ⟨j.castSucc, α⟩).jet word z =
          ((rs.evaluation i).raw sign ⟨j.castSucc, α⟩).jet word z := by
        simpa [PacketAtom.evaluation] using atom_jet_eq W i
          (.raw sign ⟨j.castSucc, α⟩) word z
      have hscale := narrowed_scale_eq W i sign j z
      rw [hjet, hscale]
      simpa only [W.path i] using B.raw_growth i sign j α word hw z
        (PacketTest.mainRegion_mono (W.ownerRegion_subset i) (hstart i) (hready i) hz)
    side_growth := by
      intro i sign j α word hw z hz hdem
      have hjet : ((W.restrictedEvaluation i).raw sign ⟨j.castSucc, α⟩).jet word z =
          ((rs.evaluation i).raw sign ⟨j.castSucc, α⟩).jet word z := by
        simpa [PacketAtom.evaluation] using atom_jet_eq W i
          (.raw sign ⟨j.castSucc, α⟩) word z
      have hscale := narrowed_scale_eq W i sign j z
      rw [hjet, hscale]
      exact B.side_growth i sign j α word hw z
        (PacketTest.admittedRegion_mono (W.ownerRegion_subset i sign j .fringe) (hstart i)
          (hready i) hz)
        (PacketTest.mainDemandAt_mono (W.ownerRegion_subset i) hdem)
    background_raw_growth := by
      intro i sign j α l hα word hw z hz hwz hdem
      have hjet : ((W.restrictedEvaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z =
          ((rs.evaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z := by
        simpa [PacketAtom.evaluation] using atom_jet_eq W i
          (.backgroundRaw l sign ⟨j.castSucc, α⟩) word z
      have hscale := narrowed_scale_eq W i sign j z
      rw [hjet, hscale]
      simpa only [W.path i] using B.background_raw_growth i sign j α l hα word hw z
        (narrowed_belowSide_subset W i sign j hz) (hwin i _ hwz)
        (PacketTest.backgroundDemandAt_mono (W.ownerRegion_subset i) hdem)
    background_raw_side := by
      intro i sign j α l hα word hw z hz hwz hdem
      have hjet : ((W.restrictedEvaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z =
          ((rs.evaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z := by
        simpa [PacketAtom.evaluation] using atom_jet_eq W i
          (.backgroundRaw l sign ⟨j.castSucc, α⟩) word z
      have hscale := narrowed_scale_eq W i sign j z
      rw [hjet, hscale]
      exact B.background_raw_side i sign j α l hα word hw z
        (W.fringes i sign j hz) (hwin i _ hwz)
        (PacketTest.backgroundDemandAt_mono (W.ownerRegion_subset i) hdem)
    background_jets := by
      obtain ⟨K, hK⟩ := B.background_jets
      refine ⟨K, ?_⟩
      intro i sign j l word hw z hz hr
      have hjet : ((W.restrictedEvaluation i).background sign j l).jet word z =
          ((rs.evaluation i).background sign j l).jet word z := by
        simpa [PacketAtom.evaluation] using atom_jet_eq W i
          (.background sign j l) word z
      rw [hjet]
      exact hK i sign j l word hw z
        (narrowed_belowSide_subset W i sign j hz)
        (by simpa only [W.path i] using hr)
    safe_columns := by
      intro i a ha hreadyI
      have ha' : (rs.family.test i).geometry.commonStart < a :=
        (show (rs.family.test i).geometry.commonStart ≤
          (W.family.test i).geometry.commonStart by
            rw [W.start i]; exact le_max_left _ _).trans_lt ha
      have hready' : ∀ u ∈ Set.Icc a (a + R.safeIntervalLength),
          B.threshold.Ready (rs.family.test i).path u := by
        intro u hu
        simpa only [W.path i] using hreadyI u hu
      obtain ⟨u, hu, H⟩ := B.safe_columns i a ha' hready'
      refine ⟨u, hu, ?_⟩
      refine {
        growth := ?_
        entering := ?_
        background_growth := ?_
        background_entering := ?_
      }
      · intro sign j α word hw z hz hzu hwz hdem
        have hjet : ((W.restrictedEvaluation i).raw sign ⟨j.castSucc, α⟩).jet word z =
            ((rs.evaluation i).raw sign ⟨j.castSucc, α⟩).jet word z := by
          simpa [PacketAtom.evaluation] using atom_jet_eq W i
            (.raw sign ⟨j.castSucc, α⟩) word z
        have hscale := narrowed_scale_eq W i sign j z
        rw [hjet, hscale]
        exact H.growth sign j α word hw z
          (narrowed_belowSide_subset W i sign j hz) hzu (hwin i _ hwz)
          (PacketTest.mainDemandAt_mono (W.ownerRegion_subset i) hdem)
      · intro sign j hj α hex word hw z hzcoll hzdom hwz hdem hwindow
        have hjet : ((W.restrictedEvaluation i).raw sign ⟨j.castSucc, α⟩).jet word z =
            ((rs.evaluation i).raw sign ⟨j.castSucc, α⟩).jet word z := by
          simpa [PacketAtom.evaluation] using atom_jet_eq W i
            (.raw sign ⟨j.castSucc, α⟩) word z
        have hscale := narrowed_scale_eq W i sign j z
        rw [hjet, hscale]
        simpa only [W.path i, W.sidePower i] using H.entering sign j hj α
          (by simpa only [W.path i, W.sidePower i] using hex) word hw z
          (W.collars i sign ⟨j.val - 1, by omega⟩ hzcoll)
          (W.domains i sign j hzdom)
          (hwin i _ hwz)
          (PacketTest.mainDemandAt_mono (W.ownerRegion_subset i) hdem)
          (by simpa only [W.path i] using hwindow)
      · intro sign j α l hl word hw z hz hzu hwz hdem
        have hjet : ((W.restrictedEvaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z =
            ((rs.evaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z := by
          simpa [PacketAtom.evaluation] using atom_jet_eq W i
            (.backgroundRaw l sign ⟨j.castSucc, α⟩) word z
        have hscale := narrowed_scale_eq W i sign j z
        rw [hjet, hscale]
        exact H.background_growth sign j α l hl word hw z
          (narrowed_belowSide_subset W i sign j hz) hzu (hwin i _ hwz)
          (PacketTest.backgroundDemandAt_mono (W.ownerRegion_subset i) hdem)
      · intro sign j hj α l hl hex word hw z hzcoll hzdom hwz hdem hwindow
        have hjet : ((W.restrictedEvaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z =
            ((rs.evaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z := by
          simpa [PacketAtom.evaluation] using atom_jet_eq W i
            (.backgroundRaw l sign ⟨j.castSucc, α⟩) word z
        have hscale := narrowed_scale_eq W i sign j z
        rw [hjet, hscale]
        simpa only [W.path i, W.sidePower i] using H.background_entering sign j hj α l hl
          (by simpa only [W.path i, W.sidePower i] using hex) word hw z
          (W.collars i sign ⟨j.val - 1, by omega⟩ hzcoll)
          (W.domains i sign j hzdom)
          (hwin i _ hwz)
          (PacketTest.backgroundDemandAt_mono (W.ownerRegion_subset i) hdem)
          (by simpa only [W.path i] using hwindow)
    transition := by
      intro t ht
      let old := B.transition t ht
      let f : PacketFormula C :=
        PacketFormula.transition t.sign t.band t.prefixValues old.truncation.terms.toList
      have hsub : ∀ i, (W.family.test i).admittedRegion B.threshold t.sign t.band .fringe ⊆
          (rs.family.test i).admittedRegion B.threshold t.sign t.band .fringe := fun i =>
        PacketTest.admittedRegion_mono (W.ownerRegion_subset i t.sign t.band .fringe)
          (hstart i) (hready i)
      have hdomains : ∀ i, ∀ atom ∈ f.atoms,
          (W.family.test i).admittedRegion B.threshold t.sign t.band .fringe ⊆
            atom.domain (W.restrictedEvaluation i) := by
        intro i atom hatom
        rcases transition_atoms_mem_cases t.sign t.band t.prefixValues
            old.truncation.terms.toList atom hatom with hraw | hlog | ⟨a, ha, hchild⟩
        · subst atom
          change (W.family.test i).admittedRegion B.threshold t.sign t.band .fringe ⊆
            (W.restrictedEvaluation i).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩
          have hdom := (hsub i).trans
            ((old.evaluation i).atom_domains (.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩)
              (by simpa [f] using hatom))
          simpa only [PacketAtom.domain, (W.evaluationAgreement i).domains] using hdom
        · subst atom
          intro z hz
          exact hz.1.1
        · subst atom
          change (W.family.test i).admittedRegion B.threshold t.sign t.band .fringe ⊆
            (W.restrictedEvaluation i).domain t.sign (PacketLabel.child t.band t.prefixValues a)
          have hdom := (hsub i).trans
            ((old.evaluation i).atom_domains
              (.raw t.sign (PacketLabel.child t.band t.prefixValues a))
              (by simpa [f] using hatom))
          simpa only [PacketAtom.domain, (W.evaluationAgreement i).domains] using hdom
      have hrestrict : ∀ i, ∃ V : FormulaEvaluation (W.restrictedEvaluation i) f
          ((W.family.test i).admittedRegion B.threshold t.sign t.band .fringe),
          V.jet = (old.evaluation i).jet := by
        intro i
        exact formulaEvaluation_startRestriction_exists
          (W.input_eq i) (W.evaluationAgreement i) f (hsub i) (hdomains i) (old.evaluation i)
      let restrictedEvaluation : ∀ i, FormulaEvaluation (W.restrictedEvaluation i) f
          ((W.family.test i).admittedRegion B.threshold t.sign t.band .fringe) :=
        fun i => Classical.choose (hrestrict i)
      have hrestrictedEvaluation : ∀ i, (restrictedEvaluation i).jet =
          (old.evaluation i).jet := fun i => Classical.choose_spec (hrestrict i)
      refine {
        truncation := old.truncation
        truncation_terms := old.truncation_terms
        evaluation := restrictedEvaluation
        estimate := ?_
      }
      · intro i word hw z hz
        have hscale := narrowed_scale_eq W i t.sign t.band z
        rw [hrestrictedEvaluation i, hscale]
        exact old.estimate i word hw z (hsub i hz)
    joinPrecision := B.joinPrecision
    joinPrecision_positive := B.joinPrecision_positive
    fringePrecision := B.fringePrecision
    fringePrecision_positive := B.fringePrecision_positive
    background_join := by
      intro i sign j hj l z hz hr
      have h₁ : ((W.restrictedEvaluation i).background sign j l).jet [] z =
          ((rs.evaluation i).background sign j l).jet [] z := by
        simpa [PacketAtom.evaluation] using
          atom_jet_eq W i (.background sign j l) [] z
      have h₂ : ((W.restrictedEvaluation i).background sign ⟨j.val + 1, hj⟩ l).jet [] z =
          ((rs.evaluation i).background sign ⟨j.val + 1, hj⟩ l).jet [] z := by
        simpa [PacketAtom.evaluation] using atom_jet_eq W i
          (.background sign ⟨j.val + 1, hj⟩ l) [] z
      rw [h₁, h₂]
      simpa only [W.path i] using B.background_join i sign j hj l z
        (W.collars i sign j hz)
        (by simpa only [W.path i] using hr)
    background_fringe := by
      intro i sign j hj l z hz hr
      have h₁ : ((W.restrictedEvaluation i).background sign j l).jet [] z =
          ((rs.evaluation i).background sign j l).jet [] z := by
        simpa [PacketAtom.evaluation] using
          atom_jet_eq W i (.background sign j l) [] z
      have h₂ : ((W.restrictedEvaluation i).background sign ⟨j.val + 1, hj⟩ l).jet [] z =
          ((rs.evaluation i).background sign ⟨j.val + 1, hj⟩ l).jet [] z := by
        simpa [PacketAtom.evaluation] using atom_jet_eq W i
          (.background sign ⟨j.val + 1, hj⟩ l) [] z
      have hscale := narrowed_scale_eq W i sign j z
      rw [h₁, h₂, hscale]
      simpa only [W.path i] using B.background_fringe i sign j hj l z
        (W.fringes i sign j hz)
        (by simpa only [W.path i] using hr)
    sourceCount := B.sourceCount
    sourcePrecision := B.sourcePrecision
    sourcePrecision_positive := B.sourcePrecision_positive
    sources := fun i sign j atom ha word hw direction =>
      (restrictedSource i sign j atom ha word hw direction).decomposition
    source_count := by
      intro i sign j atom ha word hw direction
      calc
        (restrictedSource i sign j atom ha word hw direction).decomposition.count =
            (B.sources i sign j atom ha word hw direction).count :=
          (restrictedSource i sign j atom ha word hw direction).count
        _ ≤ B.sourceCount := B.source_count i sign j atom ha word hw direction
    source_precision := by
      intro i sign j atom ha word hw direction q
      rw [((restrictedSource i sign j atom ha word hw direction).terms q).precision]
      exact B.source_precision i sign j atom ha word hw direction
        (Fin.cast (restrictedSource i sign j atom ha word hw direction).count q)
    source_prefactor := by
      intro i sign j atom ha word hw direction q
      rw [((restrictedSource i sign j atom ha word hw direction).terms q).prefactor]
      exact B.source_prefactor i sign j atom ha word hw direction
        (Fin.cast (restrictedSource i sign j atom ha word hw direction).count q)
    source_cost_lower := by
      intro i sign j atom ha word hw direction q
      rw [((restrictedSource i sign j atom ha word hw direction).terms q).costLower]
      exact B.source_cost_lower i sign j atom ha word hw direction
        (Fin.cast (restrictedSource i sign j atom ha word hw direction).count q)
  }
  refine ⟨{
    bounds := bounds
    constant := rfl
    threshold := rfl
    joinPrecision := rfl
    fringePrecision := rfl
    sourceCount := rfl
    sourcePrecision := rfl
    transition_cuts := fun _ _ => rfl
    counts := ?_
    terms := ?_
  }⟩
  · intro i sign j atom ha word hw direction
    exact (restrictedSource i sign j atom ha word hw direction).count
  · intro i sign j atom ha word hw direction q
    exact (restrictedSource i sign j atom ha word hw direction).terms q

end Hilbert16.InversePackets.DatumEstimates.ControlledResponse
