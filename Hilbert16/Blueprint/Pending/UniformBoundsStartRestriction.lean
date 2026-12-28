import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FormulaStartRestriction
import Hilbert16.Blueprint.Pending.SourceDecompositionStartRestriction
import Hilbert16.Blueprint.Systems
/-! # Later angular starts for packet data -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

private theorem angular_scale_eq {P Q : FreePath F}
    (G : AngularGeometry P) (H : AngularGeometry Q) (path : P = Q)
    (determination : HEq G.determination H.determination)
    (sign : Bool) (j : Fin m) (z : ℂ) :
    (G.determination sign j).scale j z = (H.determination sign j).scale j z := by
  cases path
  have h := eq_of_heq determination
  exact congrArg (fun d => (d sign j).scale j z) h

private theorem startRestriction_domain_subset {T U : PacketTest F n b R}
    {s a : ℝ} (cut : PacketTestStartRestriction T U s a) (sign : Bool) (j : Fin m) :
    (U.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain := by
  intro z hz
  rw [cut.domains sign j] at hz
  exact hz.1

private theorem startRestriction_belowSide_subset {T U : PacketTest F n b R}
    {s a : ℝ} (cut : PacketTestStartRestriction T U s a) (sign : Bool) (j : Fin m) :
    (U.geometry.room sign j).belowSide ⊆ (T.geometry.room sign j).belowSide := by
  intro z hz
  change z ∈ (U.geometry.room sign j).domain ∧
    signedHeight sign z ≤ (U.geometry.room sign j).side z.re at hz
  have hdom := startRestriction_domain_subset cut sign j hz.1
  obtain ⟨_, _, hside, _, _, _⟩ := cut.rooms sign j
  exact ⟨hdom, by simpa [hside] using hz.2⟩

private theorem startRestriction_fringe_subset {T U : PacketTest F n b R}
    {s a : ℝ} (cut : PacketTestStartRestriction T U s a) (sign : Bool) (j : Fin m) :
    (U.geometry.room sign j).fringe ⊆ (T.geometry.room sign j).fringe := by
  intro z hz
  rw [cut.fringes sign j] at hz
  exact hz.1

private theorem startRestriction_collar_subset {T U : PacketTest F n b R}
    {s a : ℝ} (cut : PacketTestStartRestriction T U s a) (sign : Bool) (j : Fin m) :
    (U.geometry.room sign j).collar ⊆ (T.geometry.room sign j).collar := by
  intro z hz
  rw [cut.collars sign j] at hz
  exact hz.1

private theorem startRestriction_scale_eq {T U : PacketTest F n b R}
    {s a : ℝ} (cut : PacketTestStartRestriction T U s a) (sign : Bool) (j : Fin m)
    (z : ℂ) :
    ((U.geometry.determination sign j).scale j z) =
      ((T.geometry.determination sign j).scale j z) := by
  exact angular_scale_eq U.geometry T.geometry cut.path cut.determination sign j z

private theorem startRestriction_atom_jet_eq {T U : PacketTest F n b R}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    (agree : PacketStartEvaluationAgreement E E') (atom : PacketAtom C)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((atom.evaluation E').jet word z) = ((atom.evaluation E).jet word z) :=
  congrArg (fun f => f word z) (agree.atom_jets atom)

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

/-- Uniform bounds survive a later start with no change of constants.
Copy growth and safe-column estimates through room inclusion and jet equality.
Restrict transition formula evaluations with formulaEvaluation_startRestriction_exists;
choose each source list with sourceDecomposition_startRestriction_exists and
copy count/precision/prefactor inequalities using its indexed term agreement.
Source: 03-separation.tex:91–112,132–205; 04-calculus.tex:46–77,101–158. -/
theorem uniformBounds_startRestriction_exists {A : ControlledPacketTests F b R ι}
    {s a : ι → ℝ} (Q : ControlledPacketStartRestriction A s a)
    (hs : ∀ i, (A.test i).geometry.commonStart ≤ s i)
    (ha : ∀ i, (A.test i).workingAnchor ≤ a i)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (E' : ∀ i, PacketEvaluation C (Q.family.test i))
    (agree : ∀ i, PacketStartEvaluationAgreement (E i) (E' i))
    (B : UniformPacketBounds A E) : Nonempty (StartRestrictedUniformBounds Q E' B) := by
  classical
  have hown : ∀ i, ∀ sign j r,
      (Q.family.test i).ownerRegion sign j r ⊆ (A.test i).ownerRegion sign j r :=
    fun i => (Q.tests i).ownerRegion_subset
  have hstart : ∀ i, (A.test i).workingAnchor - R.backstep ≤
      (Q.family.test i).workingAnchor - R.backstep := fun i =>
    sub_le_sub_right ((ha i).trans_eq ((Q.tests i).anchor).symm) _
  have hready : ∀ i u, B.threshold.Ready (Q.family.test i).path u →
      B.threshold.Ready (A.test i).path u :=
    fun i u h => by rwa [(Q.tests i).path] at h
  have hwin_of : ∀ i u, (Q.family.test i).InWindow B.threshold u →
      (A.test i).InWindow B.threshold u :=
    fun i u h => ⟨(hstart i).trans h.1, hready i u h.2⟩
  let restrictedSource := fun (i : ι) (sign : Bool) (j : Fin m) (atom : PacketAtom C)
      (hobj : RequestedSourceObject R sign j atom)
      (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
      (direction : DefectDirection (n + k)) =>
    Classical.choice (sourceDecomposition_startRestriction_exists
      (Q.tests i) (ha i) (agree i) (B.sources i sign j atom hobj word hw direction))
  let bounds : UniformPacketBounds Q.family E' := {
    constant := B.constant
    constant_positive := B.constant_positive
    threshold := B.threshold
    threshold_expressions := by
      intro e he
      simpa only [Q.threshold] using B.threshold_expressions e he
    coverage := by
      intro i z hz
      rw [(agree i).domains, (agree i).backgroundRawDomains]
      exact PacketTest.coverAt_mono (hown i) (B.coverage i z (hwin_of i _ hz))
    comparisons_diverge := by
      intro i e he
      simpa only [(Q.tests i).path] using B.comparisons_diverge i e he
    raw_growth := by
      intro i sign j α word hw z hz
      have hjet : ((E' i).raw sign ⟨j.castSucc, α⟩).jet word z =
          ((E i).raw sign ⟨j.castSucc, α⟩).jet word z := by
        simpa [PacketAtom.evaluation] using startRestriction_atom_jet_eq (agree i)
          (.raw sign ⟨j.castSucc, α⟩) word z
      have hscale := startRestriction_scale_eq (Q.tests i) sign j z
      rw [hjet, hscale]
      simpa only [(Q.tests i).path] using B.raw_growth i sign j α word hw z
        (PacketTest.mainRegion_mono (hown i) (hstart i) (hready i) hz)
    side_growth := by
      intro i sign j α word hw z hz hdem
      have hjet : ((E' i).raw sign ⟨j.castSucc, α⟩).jet word z =
          ((E i).raw sign ⟨j.castSucc, α⟩).jet word z := by
        simpa [PacketAtom.evaluation] using startRestriction_atom_jet_eq (agree i)
          (.raw sign ⟨j.castSucc, α⟩) word z
      have hscale := startRestriction_scale_eq (Q.tests i) sign j z
      rw [hjet, hscale]
      simpa only [(Q.tests i).path] using B.side_growth i sign j α word hw z
        (PacketTest.admittedRegion_mono (hown i sign j .fringe) (hstart i) (hready i) hz)
        (PacketTest.mainDemandAt_mono (hown i) hdem)
    background_raw_growth := by
      intro i sign j α l hα word hw z hz hr hdem
      have hjet : ((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z =
          ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z := by
        simpa [PacketAtom.evaluation] using startRestriction_atom_jet_eq (agree i)
          (.backgroundRaw l sign ⟨j.castSucc, α⟩) word z
      have hscale := startRestriction_scale_eq (Q.tests i) sign j z
      rw [hjet, hscale]
      simpa only [(Q.tests i).path] using B.background_raw_growth i sign j α l hα word hw z
        (startRestriction_belowSide_subset (Q.tests i) sign j hz) (hwin_of i _ hr)
        (PacketTest.backgroundDemandAt_mono (hown i) hdem)
    background_raw_side := by
      intro i sign j α l hα word hw z hz hr hdem
      have hjet : ((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z =
          ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z := by
        simpa [PacketAtom.evaluation] using startRestriction_atom_jet_eq (agree i)
          (.backgroundRaw l sign ⟨j.castSucc, α⟩) word z
      have hscale := startRestriction_scale_eq (Q.tests i) sign j z
      rw [hjet, hscale]
      simpa only [(Q.tests i).path] using B.background_raw_side i sign j α l hα word hw z
        (startRestriction_fringe_subset (Q.tests i) sign j hz) (hwin_of i _ hr)
        (PacketTest.backgroundDemandAt_mono (hown i) hdem)
    background_jets := by
      obtain ⟨K, hK⟩ := B.background_jets
      refine ⟨K, ?_⟩
      intro i sign j l word hw z hz hr
      have hjet : ((E' i).background sign j l).jet word z =
          ((E i).background sign j l).jet word z := by
        simpa [PacketAtom.evaluation] using startRestriction_atom_jet_eq (agree i)
          (.background sign j l) word z
      rw [hjet]
      exact hK i sign j l word hw z
        (startRestriction_belowSide_subset (Q.tests i) sign j hz)
        (by simpa only [(Q.tests i).path] using hr)
    safe_columns := by
      intro i a ha hready
      have ha' : (A.test i).geometry.commonStart < a :=
        (hs i).trans_lt (by rw [← (Q.tests i).start]; exact ha)
      have hready' : ∀ u ∈ Set.Icc a (a + R.safeIntervalLength),
          B.threshold.Ready (A.test i).path u := by
        intro u hu
        simpa only [(Q.tests i).path] using hready u hu
      obtain ⟨u, hu, H⟩ := B.safe_columns i a ha' hready'
      refine ⟨u, hu, ?_⟩
      refine {
        growth := ?_
        entering := ?_
        background_growth := ?_
        background_entering := ?_
      }
      · intro sign j α word hw z hz hzu hr hdem
        have hjet : ((E' i).raw sign ⟨j.castSucc, α⟩).jet word z =
            ((E i).raw sign ⟨j.castSucc, α⟩).jet word z := by
          simpa [PacketAtom.evaluation] using startRestriction_atom_jet_eq (agree i)
            (.raw sign ⟨j.castSucc, α⟩) word z
        have hscale := startRestriction_scale_eq (Q.tests i) sign j z
        rw [hjet, hscale]
        simpa only [(Q.tests i).path] using H.growth sign j α word hw z
          (startRestriction_belowSide_subset (Q.tests i) sign j hz) hzu
          (hwin_of i _ hr) (PacketTest.mainDemandAt_mono (hown i) hdem)
      · intro sign j hj α hex word hw z hzcoll hzdom hr hdem hwindow
        have hjet : ((E' i).raw sign ⟨j.castSucc, α⟩).jet word z =
            ((E i).raw sign ⟨j.castSucc, α⟩).jet word z := by
          simpa [PacketAtom.evaluation] using startRestriction_atom_jet_eq (agree i)
            (.raw sign ⟨j.castSucc, α⟩) word z
        have hscale := startRestriction_scale_eq (Q.tests i) sign j z
        rw [hjet, hscale]
        simpa only [(Q.tests i).path, (Q.tests i).sidePower] using H.entering sign j hj α
          (by simpa only [(Q.tests i).path, (Q.tests i).sidePower] using hex) word hw z
          (startRestriction_collar_subset (Q.tests i) sign ⟨j.val - 1, by omega⟩ hzcoll)
          (startRestriction_domain_subset (Q.tests i) sign j hzdom)
          (hwin_of i _ hr) (PacketTest.mainDemandAt_mono (hown i) hdem)
          (by simpa only [(Q.tests i).path] using hwindow)
      · intro sign j α l hl word hw z hz hzu hr hdem
        have hjet : ((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z =
            ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z := by
          simpa [PacketAtom.evaluation] using startRestriction_atom_jet_eq (agree i)
            (.backgroundRaw l sign ⟨j.castSucc, α⟩) word z
        have hscale := startRestriction_scale_eq (Q.tests i) sign j z
        rw [hjet, hscale]
        simpa only [(Q.tests i).path] using H.background_growth sign j α l hl word hw z
          (startRestriction_belowSide_subset (Q.tests i) sign j hz) hzu
          (hwin_of i _ hr) (PacketTest.backgroundDemandAt_mono (hown i) hdem)
      · intro sign j hj α l hl hex word hw z hzcoll hzdom hr hdem hwindow
        have hjet : ((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z =
            ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z := by
          simpa [PacketAtom.evaluation] using startRestriction_atom_jet_eq (agree i)
            (.backgroundRaw l sign ⟨j.castSucc, α⟩) word z
        have hscale := startRestriction_scale_eq (Q.tests i) sign j z
        rw [hjet, hscale]
        simpa only [(Q.tests i).path, (Q.tests i).sidePower] using H.background_entering sign j hj α l hl
          (by simpa only [(Q.tests i).path, (Q.tests i).sidePower] using hex) word hw z
          (startRestriction_collar_subset (Q.tests i) sign ⟨j.val - 1, by omega⟩ hzcoll)
          (startRestriction_domain_subset (Q.tests i) sign j hzdom)
          (hwin_of i _ hr) (PacketTest.backgroundDemandAt_mono (hown i) hdem)
          (by simpa only [(Q.tests i).path] using hwindow)
    transition := by
      intro t ht
      let old := B.transition t ht
      let f : PacketFormula C :=
        PacketFormula.transition t.sign t.band t.prefixValues old.truncation.terms.toList
      have hsub : ∀ i, (Q.family.test i).admittedRegion B.threshold t.sign t.band .fringe ⊆
          (A.test i).admittedRegion B.threshold t.sign t.band .fringe := fun i =>
        PacketTest.admittedRegion_mono (hown i _ _ _) (hstart i) (hready i)
      have hdomains : ∀ i, ∀ atom ∈ f.atoms,
          (Q.family.test i).admittedRegion B.threshold t.sign t.band .fringe ⊆
            atom.domain (E' i) := by
        intro i atom hatom
        rcases transition_atoms_mem_cases t.sign t.band t.prefixValues
            old.truncation.terms.toList atom hatom with hraw | hlog | ⟨a, ha, hchild⟩
        · subst atom
          change (Q.family.test i).admittedRegion B.threshold t.sign t.band .fringe ⊆
            (E' i).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩
          have hdom := (hsub i).trans
            ((old.evaluation i).atom_domains (.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩)
              (by simpa [f] using hatom))
          simpa only [PacketAtom.domain, (agree i).domains] using hdom
        · subst atom
          intro z hz
          exact hz.1.1
        · subst atom
          change (Q.family.test i).admittedRegion B.threshold t.sign t.band .fringe ⊆
            (E' i).domain t.sign (PacketLabel.child t.band t.prefixValues a)
          have hdom := (hsub i).trans
            ((old.evaluation i).atom_domains
              (.raw t.sign (PacketLabel.child t.band t.prefixValues a))
              (by simpa [f] using hatom))
          simpa only [PacketAtom.domain, (agree i).domains] using hdom
      have hrestrict : ∀ i, ∃ V : FormulaEvaluation (E' i) f
          ((Q.family.test i).admittedRegion B.threshold t.sign t.band .fringe),
          V.jet = (old.evaluation i).jet := by
        intro i
        exact formulaEvaluation_startRestriction_exists
          (Q.tests i).input (agree i) f (hsub i) (hdomains i) (old.evaluation i)
      let restrictedEvaluation : ∀ i, FormulaEvaluation (E' i) f
          ((Q.family.test i).admittedRegion B.threshold t.sign t.band .fringe) :=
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
        have hscale := startRestriction_scale_eq (Q.tests i) t.sign t.band z
        rw [hrestrictedEvaluation i, hscale]
        exact old.estimate i word hw z (hsub i hz)
    joinPrecision := B.joinPrecision
    joinPrecision_positive := B.joinPrecision_positive
    fringePrecision := B.fringePrecision
    fringePrecision_positive := B.fringePrecision_positive
    background_join := by
      intro i sign j hj l z hz hr
      have h₁ : ((E' i).background sign j l).jet [] z =
          ((E i).background sign j l).jet [] z := by
        simpa [PacketAtom.evaluation] using
          startRestriction_atom_jet_eq (agree i) (.background sign j l) [] z
      have h₂ : ((E' i).background sign ⟨j.val + 1, hj⟩ l).jet [] z =
          ((E i).background sign ⟨j.val + 1, hj⟩ l).jet [] z := by
        simpa [PacketAtom.evaluation] using startRestriction_atom_jet_eq (agree i)
          (.background sign ⟨j.val + 1, hj⟩ l) [] z
      rw [h₁, h₂]
      simpa only [(Q.tests i).path] using B.background_join i sign j hj l z
        (startRestriction_collar_subset (Q.tests i) sign j hz)
        (by simpa only [(Q.tests i).path] using hr)
    background_fringe := by
      intro i sign j hj l z hz hr
      have h₁ : ((E' i).background sign j l).jet [] z =
          ((E i).background sign j l).jet [] z := by
        simpa [PacketAtom.evaluation] using
          startRestriction_atom_jet_eq (agree i) (.background sign j l) [] z
      have h₂ : ((E' i).background sign ⟨j.val + 1, hj⟩ l).jet [] z =
          ((E i).background sign ⟨j.val + 1, hj⟩ l).jet [] z := by
        simpa [PacketAtom.evaluation] using startRestriction_atom_jet_eq (agree i)
          (.background sign ⟨j.val + 1, hj⟩ l) [] z
      have hscale := startRestriction_scale_eq (Q.tests i) sign j z
      rw [h₁, h₂, hscale]
      simpa only [(Q.tests i).path] using B.background_fringe i sign j hj l z
        (startRestriction_fringe_subset (Q.tests i) sign j hz)
        (by simpa only [(Q.tests i).path] using hr)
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
    counts := ?_
    terms := ?_
    transition_truncation := fun _ _ => rfl
  }⟩
  · intro i sign j atom ha word hw direction
    exact (restrictedSource i sign j atom ha word hw direction).count
  · intro i sign j atom ha word hw direction q
    exact (restrictedSource i sign j atom ha word hw direction).terms q

end Hilbert16.Blueprint
