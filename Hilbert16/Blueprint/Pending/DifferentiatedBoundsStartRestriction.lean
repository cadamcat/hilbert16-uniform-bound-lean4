import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.UniformBoundsStartRestriction
import Hilbert16.Blueprint.Systems
/-! # Later angular starts for packet data -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

private def startRestrictionSourceIndex
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {s a : ι → ℝ}
    {Q : ControlledPacketStartRestriction A s a}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {E' : ∀ i, PacketEvaluation C (Q.family.test i)}
    {B : UniformPacketBounds A E}
    (V : StartRestrictedUniformBounds Q E' B)
    (q : PacketSourceIndex V.bounds) : PacketSourceIndex B := by
  exact {
    member := q.member
    sign := q.sign
    band := q.band
    atom := q.atom
    requested := q.requested
    word := q.word
    word_requested := q.word_requested
    direction := q.direction
    index := Fin.cast (V.counts q.member q.sign q.band q.atom q.requested
      q.word q.word_requested q.direction) q.index
  }

private theorem atoms_sum_eq_flatMap
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (fs : List (PacketFormula C)) :
    (PacketFormula.sum fs).atoms = fs.flatMap PacketFormula.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
      change (PacketFormula.add f (PacketFormula.sum fs)).atoms =
        PacketFormula.atoms f ++ List.flatMap PacketFormula.atoms fs
      simp only [PacketFormula.atoms, ih]

private theorem normalizationAtomSupport
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m) (ν : Space m)
    {atom : PacketAtom C}
    (ha : atom ∈ (PacketFormula.normalization sign j ν).atoms) :
    ∃ l : Fin m, atom = .logarithm sign j l := by
  have h := ha
  simp only [PacketFormula.normalization, PacketFormula.atoms] at h
  rw [atoms_sum_eq_flatMap] at h
  simp only [List.mem_flatMap, List.mem_ofFn] at h
  rcases h with ⟨f, ⟨l, rfl⟩, hmem⟩
  simp only [PacketFormula.atoms, List.mem_append, List.mem_nil_iff,
    false_or, List.mem_singleton] at hmem
  rcases hmem with rfl
  exact ⟨l, rfl⟩

private abbrev restrictedBackgroundTransitionTerm
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (a : ℝ) : PacketFormula C :=
  .mul (.exp (.mul (.constant (-(a : ℂ)))
      (.exp (.atom (.logarithm sign j j)))))
    (.atom (.backgroundRaw l sign (PacketLabel.child j α a)))

private theorem restrictedBackgroundTransitionTerm_map
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    terms.map (restrictedBackgroundTransitionTerm (C := C) l sign j α) =
      terms.map (fun a : ℝ =>
        .mul (.exp (.mul (.constant (-(a : ℂ)))
          (.exp (.atom (.logarithm sign j j)))))
          (.atom (.backgroundRaw l sign (PacketLabel.child j α a)))) := by
  apply List.map_congr_left
  intro a ha
  rfl

private theorem restrictedBackgroundTransitionSumAtomSupport
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) {atom : PacketAtom C}
    (ha : atom ∈ (PacketFormula.sum
      (terms.map (restrictedBackgroundTransitionTerm (C := C) l sign j α))).atoms) :
    atom = .logarithm sign j j ∨
      ∃ a ∈ terms, atom = .backgroundRaw l sign (PacketLabel.child j α a) := by
  have h := ha
  rw [atoms_sum_eq_flatMap] at h
  simp only [List.mem_flatMap] at h
  rcases h with ⟨f, hf, hmem⟩
  rcases List.mem_map.mp hf with ⟨a, ha, rfl⟩
  have hmem' : atom = .logarithm sign j j ∨
      atom = .backgroundRaw l sign (PacketLabel.child j α a) := by
    simpa [restrictedBackgroundTransitionTerm, PacketFormula.atoms] using hmem
  rcases hmem' with hlog | hraw
  · exact Or.inl hlog
  · exact Or.inr ⟨a, ha, hraw⟩

private theorem backgroundTransitionAtomSupport
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : List ℝ) {atom : PacketAtom C}
    (ha : atom ∈ (PacketFormula.backgroundTransition l sign j terms).atoms) :
    atom = .background sign j l ∨ atom = .logarithm sign j j ∨
      (∃ a ∈ terms, atom = .backgroundRaw l sign (PacketLabel.child j 0 a)) ∨
      atom = .backgroundRaw l sign ⟨j.castSucc, 0⟩ := by
  have hdecomp : atom = .background sign j l ∨ atom ∈ (PacketFormula.sum
      (terms.map (restrictedBackgroundTransitionTerm (C := C) l sign j 0))).atoms := by
    rw [restrictedBackgroundTransitionTerm_map]
    simpa [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms, PacketFormula.sum, restrictedBackgroundTransitionTerm] using ha
  rcases hdecomp with htop | hterms
  · exact Or.inl htop
  · rcases restrictedBackgroundTransitionSumAtomSupport l sign j 0 terms hterms with hlog | hraw
    · exact Or.inr (Or.inl hlog)
    · exact Or.inr (Or.inr (Or.inl hraw))

private theorem backgroundLabelTransitionAtomSupport
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) {atom : PacketAtom C}
    (ha : atom ∈ (PacketFormula.backgroundLabelTransition l sign j α terms).atoms) :
    atom = .background sign j l ∨ atom = .logarithm sign j j ∨
      (∃ a ∈ terms, atom = .backgroundRaw l sign (PacketLabel.child j α a)) ∨
      atom = .backgroundRaw l sign ⟨j.castSucc, α⟩ := by
  have hdecomp : atom = .backgroundRaw l sign ⟨j.castSucc, α⟩ ∨ atom ∈ (PacketFormula.sum
      (terms.map (restrictedBackgroundTransitionTerm (C := C) l sign j α))).atoms := by
    simpa [PacketFormula.backgroundLabelTransition, PacketFormula.sub,
      PacketFormula.neg, PacketFormula.atoms, PacketFormula.sum,
      restrictedBackgroundTransitionTerm] using ha
  rcases hdecomp with htop | hterms
  · exact Or.inr (Or.inr (Or.inr htop))
  · rcases restrictedBackgroundTransitionSumAtomSupport l sign j α terms hterms with hlog | hraw
    · exact Or.inr (Or.inl hlog)
    · exact Or.inr (Or.inr (Or.inl hraw))

/-- On the restricted interval each background transition still has its original formula
inputs.
See 03-separation.tex:106–112,132–147 and 04-calculus.tex:95–109,141–158. -/
private theorem restrictedBackgroundFormulaAtomDomains
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {s a : ℝ} {T U : PacketTest F n b R}
    (cut : PacketTestStartRestriction T U s a)
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    (agree : PacketStartEvaluationAgreement E E')
    (sign : Bool) (j l : Fin m) (α : Space j.val) (terms : List ℝ)
    {f : PacketFormula C} {D D' : Set ℂ} (old : FormulaEvaluation E f D) (hsub : D' ⊆ D)
    (hfringe : D' ⊆ (U.geometry.room sign j).fringe)
    (support : ∀ atom, atom ∈ f.atoms →
      atom = .background sign j l ∨ atom = .logarithm sign j j ∨
        (∃ a ∈ terms, atom = .backgroundRaw l sign (PacketLabel.child j α a)) ∨
        atom = .backgroundRaw l sign ⟨j.castSucc, α⟩) :
    ∀ atom, atom ∈ f.atoms → D' ⊆ atom.domain E' := by
  intro atom ha z hz
  cases atom with
  | raw sign' label =>
      rcases support (.raw sign' label) ha with hbg | hlog | hraw | htopRaw
      · cases hbg
      · cases hlog
      · rcases hraw with ⟨a, _, hraw⟩
        cases hraw
      · cases htopRaw
  | backgroundRaw node sign' label =>
      have hdomain := old.atom_domains (.backgroundRaw node sign' label) ha (hsub hz)
      have heq := congrFun (congrFun (congrFun agree.backgroundRawDomains node) sign') label
      simpa [PacketAtom.domain] using heq.symm ▸ hdomain
  | background sign' band node =>
      rcases support (.background sign' band node) ha with hbg | hlog | hraw | htopRaw
      · cases hbg
        exact (hfringe hz).1
      · cases hlog
      · rcases hraw with ⟨a, _, hraw⟩
        cases hraw
      · cases htopRaw
  | logarithm sign' band node =>
      rcases support (.logarithm sign' band node) ha with hbg | hlog | hraw | htopRaw
      · cases hbg
      · cases hlog
        exact (hfringe hz).1
      · rcases hraw with ⟨a, _, hraw⟩
        cases hraw
      · cases htopRaw
  | cutoff c =>
      rcases support (.cutoff c) ha with hbg | hlog | hraw | htopRaw
      · cases hbg
      · cases hlog
      · rcases hraw with ⟨a, _, hraw⟩
        cases hraw
      · cases htopRaw

private theorem startRestrictionSourceAgreement
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {s a : ι → ℝ}
    {Q : ControlledPacketStartRestriction A s a}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {E' : ∀ i, PacketEvaluation C (Q.family.test i)}
    {B : UniformPacketBounds A E}
    (V : StartRestrictedUniformBounds Q E' B)
    (q : PacketSourceIndex V.bounds) :
    PacketSourceStartRestriction (startRestrictionSourceIndex V q).term q.term (s q.member) :=
  V.terms q.member q.sign q.band q.atom q.requested q.word q.word_requested q.direction q.index

/-- An active summand after restricting the start is active in the original decomposition.
See 03-separation.tex:106–112,174–205 and 04-calculus.tex:407–429. -/
private theorem startRestriction_active_toOld
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {s a : ι → ℝ}
    {Q : ControlledPacketStartRestriction A s a}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {E' : ∀ i, PacketEvaluation C (Q.family.test i)}
    {B : UniformPacketBounds A E}
    (ha : ∀ i, (A.test i).workingAnchor ≤ a i)
    (V : StartRestrictedUniformBounds Q E' B)
    (q : PacketSourceIndex V.bounds) {z : ℂ} (hz : z ∈ q.active) :
    z ∈ (startRestrictionSourceIndex V q).active := by
  rcases hz with ⟨hzsrc, hvalue⟩
  have hzOld : z ∈ (A.test q.member).sourceRegion B.threshold q.sign q.band q.atom :=
    PacketTest.sourceRegion_mono (Q.tests q.member).ownerRegion_subset
      ((ha q.member).trans_eq (Q.tests q.member).anchor.symm)
      (fun u h => by rw [V.threshold, (Q.tests q.member).path] at h; exact h) hzsrc
  have hhalf : s q.member < z.re := by
    have hd := BandRoom.belowSide_subset_domain _ hzsrc.1.1
    rw [(Q.tests q.member).domains q.sign q.band] at hd
    exact hd.2
  have hvalueOld : (startRestrictionSourceIndex V q).term.value z ≠ 0 := by
    have hv := (startRestrictionSourceAgreement V q).value z
    rw [if_pos hhalf] at hv
    rw [← hv]
    exact hvalue
  exact ⟨hzOld, hvalueOld⟩

private theorem startRestriction_room_subset
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {s a : ι → ℝ}
    (Q : ControlledPacketStartRestriction A s a) (i : ι) (sign : Bool) (j : Fin m) :
    ((Q.family.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain := by
  intro z hz
  rw [(Q.tests i).domains sign j] at hz
  exact hz.1

private theorem startRestriction_collar_subset
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {s a : ι → ℝ}
    (Q : ControlledPacketStartRestriction A s a) (i : ι) (sign : Bool) (j : Fin m) :
    ((Q.family.test i).geometry.room sign j).collar ⊆ ((A.test i).geometry.room sign j).collar := by
  intro z hz
  rw [(Q.tests i).collars sign j] at hz
  exact hz.1

private theorem startRestriction_fringe_subset
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {s a : ι → ℝ}
    (Q : ControlledPacketStartRestriction A s a) (i : ι) (sign : Bool) (j : Fin m) :
    ((Q.family.test i).geometry.room sign j).fringe ⊆ ((A.test i).geometry.room sign j).fringe := by
  intro z hz
  rw [(Q.tests i).fringes sign j] at hz
  exact hz.1

private theorem geometryScale_eq
    {m k : ℕ} {F : FlagSignature m k} {P1 P2 : FreePath F}
    (hp : P1 = P2) {D1 : Bool → Fin m → BandDetermination P1}
    {D2 : Bool → Fin m → BandDetermination P2} (hd : HEq D1 D2)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (D1 sign j).scale l z = (D2 sign j).scale l z := by
  subst hp
  cases hd
  rfl

private theorem startRestriction_scale_eq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {s a : ι → ℝ}
    (Q : ControlledPacketStartRestriction A s a) (i : ι) (sign : Bool)
    (j l : Fin m) (z : ℂ) :
    ((Q.family.test i).geometry.determination sign j).scale l z =
      ((A.test i).geometry.determination sign j).scale l z := by
  exact geometryScale_eq (Q.tests i).path (Q.tests i).determination sign j l z

private theorem startRestrictionJoinCost_eq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {s a : ι → ℝ}
    (Q : ControlledPacketStartRestriction A s a) (i : ι) (j : Fin m) (u : ℝ) :
    (Q.family.test i).path.joinCost j u = (A.test i).path.joinCost j u := by
  rw [(Q.tests i).path]

private theorem formulaEvaluation_startRestriction_proof
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {s a : ℝ} {T U : PacketTest F n b R}
    (cut : PacketTestStartRestriction T U s a)
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    (agree : PacketStartEvaluationAgreement E E')
    (f : PacketFormula C) {D D' : Set ℂ} (hsub : D' ⊆ D)
    (hdomains : ∀ atom ∈ f.atoms, D' ⊆ atom.domain E')
    (old : FormulaEvaluation E f D) :
    ∃ V' : FormulaEvaluation E' f D', V'.jet = old.jet := by
  refine ⟨{ atom_domains := hdomains, jet := old.jet, local_formula := ?_ }, rfl⟩
  intro z hz
  obtain ⟨W, v, hopen, hinput, hrepresentatives, hregular, hjet⟩ :=
    old.local_formula z (hsub hz)
  refine ⟨W, v, hopen, ?_, ?_, hregular, ?_⟩
  · exact (congrFun cut.input z).symm ▸ hinput
  · intro atom ha
    obtain ⟨r, htag, hdomain, hvalue⟩ := hrepresentatives atom ha
    refine ⟨r, ?_, hdomain, hvalue⟩
    exact htag.trans (agree.atom_lifts atom).symm
  · intro word
    simpa only [cut.input] using hjet word

private noncomputable def restrictFormulaEvaluation
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {s a : ℝ} {T U : PacketTest F n b R}
    (cut : PacketTestStartRestriction T U s a)
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    (agree : PacketStartEvaluationAgreement E E')
    (f : PacketFormula C) {D D' : Set ℂ} (hsub : D' ⊆ D)
    (hdomains : ∀ atom ∈ f.atoms, D' ⊆ atom.domain E')
    (old : FormulaEvaluation E f D) : FormulaEvaluation E' f D' :=
  Classical.choose (formulaEvaluation_startRestriction_proof cut agree f hsub hdomains old)

private theorem restrictFormulaEvaluation_jet
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {s a : ℝ} {T U : PacketTest F n b R}
    (cut : PacketTestStartRestriction T U s a)
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    (agree : PacketStartEvaluationAgreement E E')
    (f : PacketFormula C) {D D' : Set ℂ} (hsub : D' ⊆ D)
    (hdomains : ∀ atom ∈ f.atoms, D' ⊆ atom.domain E')
    (old : FormulaEvaluation E f D) :
    (restrictFormulaEvaluation cut agree f hsub hdomains old).jet = old.jet :=
  Classical.choose_spec (formulaEvaluation_startRestriction_proof cut agree f hsub hdomains old)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- All differentiated source losses persist on later angular starts.
Use V.bounds as the uniform part. Map each new source index to its old index
via V.counts, retaining every other index field. V.terms identifies costs,
mechanisms and precision; nonzero clipped values give old active membership.
Restrict normalizations and background transitions with the formula helper;
copy losses, join reserves and current/later normalization estimates.
Source: 03-separation.tex:187–204; 04-calculus.tex:101–158,407–452. -/
theorem differentiatedBounds_startRestriction_exists {A : ControlledPacketTests F b R ι}
    {s a : ι → ℝ} {Q : ControlledPacketStartRestriction A s a}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {E' : ∀ i, PacketEvaluation C (Q.family.test i)}
    (ha : ∀ i, (A.test i).workingAnchor ≤ a i)
    (agree : ∀ i, PacketStartEvaluationAgreement (E i) (E' i))
    (B : DifferentiatedPacketBounds A E)
    (V : StartRestrictedUniformBounds Q E' B.toUniformPacketBounds) :
    Nonempty (StartRestrictedDifferentiatedBounds B V) := by
  have hfringeV : ∀ i sign j,
      (Q.family.test i).admittedRegion V.bounds.threshold sign j .fringe ⊆
        (A.test i).admittedRegion B.threshold sign j .fringe := fun i sign j =>
    PacketTest.admittedRegion_mono ((Q.tests i).ownerRegion_subset sign j .fringe)
      (sub_le_sub_right ((ha i).trans_eq ((Q.tests i).anchor).symm) _)
      (fun u h => by rw [V.threshold, (Q.tests i).path] at h; exact h)
  let norm : ∀ i sign r, r ∈ R.normalizations →
      FormulaEvaluation (E' i) (PacketFormula.normalization sign r.band r.exponent)
        ((Q.family.test i).geometry.room sign r.band).domain := by
    intro i sign r hr
    apply restrictFormulaEvaluation (Q.tests i) (agree i)
      (PacketFormula.normalization sign r.band r.exponent)
    · intro z hz
      rw [(Q.tests i).domains sign r.band] at hz
      exact hz.1
    · intro atom ha z hz
      obtain ⟨l, rfl⟩ := normalizationAtomSupport sign r.band r.exponent ha
      simpa [PacketAtom.domain] using hz
    · exact B.normalization i sign r hr
  have hnorm : ∀ i sign r (hr : r ∈ R.normalizations),
      (norm i sign r hr).jet = (B.normalization i sign r hr).jet := by
    intro i sign r hr
    exact restrictFormulaEvaluation_jet (Q.tests i) (agree i)
      (PacketFormula.normalization sign r.band r.exponent)
      (by
        intro z hz
        rw [(Q.tests i).domains sign r.band] at hz
        exact hz.1)
      (by
        intro atom ha z hz
        obtain ⟨l, rfl⟩ := normalizationAtomSupport sign r.band r.exponent ha
        simpa [PacketAtom.domain] using hz)
      (B.normalization i sign r hr)
  let L : FixedSourceLossData Q.family E' V.bounds := {
    normalization := norm
    joinWeight := B.joinWeight
    joinWeight_nonnegative := B.joinWeight_nonnegative
    joinReserve := B.joinReserve
    joinReserve_positive := B.joinReserve_positive
    joinReserve_lt_one := B.joinReserve_lt_one
    join_precision_room := by
      intro q j hjoin
      let old := startRestrictionSourceIndex V q
      have hjoinOld : old.term.mechanism.joinIndex = some j := by rw [← (startRestrictionSourceAgreement V q).mechanism]; exact hjoin
      have h := B.join_precision_room old j hjoinOld
      rw [← (startRestrictionSourceAgreement V q).precision, ← (startRestrictionSourceAgreement V q).costLower] at h; dsimp [old, startRestrictionSourceIndex] at h; simpa only [← (Q.tests q.member).constant, ← congrFun (Q.tests q.member).epsilon j] using h
  }
  have hnumeric : ∀ (epsilon K : ℝ) (H : RateThreshold m),
      NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData epsilon K H →
        NumericalSourceLossBounds Q.family E' V.bounds L epsilon K H := by
    intro epsilon K H hOld
    refine {
      cost_large := ?_
      cutoff_raw_loss := ?_
      cutoff_background_raw_loss := ?_
      cutoff_background_loss := ?_
      cutoff_rule_loss := ?_
      cutoff_normalization_loss := ?_
      cutoff_scale_loss := ?_
      join_normalization_loss := ?_
      later_join_normalization_loss := ?_
      join_factor_loss := ?_
    }
    · intro q z hz hready
      have hzOld := startRestriction_active_toOld ha V q hz
      have hreadyOld : H.Ready (A.test q.member).path z.re := by
        simpa only [(Q.tests q.member).path] using hready
      have h := hOld.cost_large (startRestrictionSourceIndex V q) z hzOld hreadyOld
      rw [← (startRestrictionSourceAgreement V q).cost] at h
      exact h
    · intro q hjoin sign α word hw z hz hready hdem hzdom
      let old := startRestrictionSourceIndex V q; have hjoinOld : old.term.mechanism.joinIndex = none := by rw [← (startRestrictionSourceAgreement V q).mechanism]; exact hjoin
      have hzOld := startRestriction_active_toOld ha V q hz
      have hreadyOld : H.Ready (A.test q.member).path z.re := by
        simpa only [(Q.tests q.member).path] using hready
      have hzdomOld : z ∈ (E q.member).lossDomain sign α :=
        PacketEvaluation.lossDomain_mono (E q.member) (E' q.member)
          (fun j => (Q.tests q.member).ownerRegion_subset sign j .band)
          (by rw [(agree q.member).domains]) hzdom
      have hjet : ((E' q.member).raw sign α).jet =
          ((E q.member).raw sign α).jet := by
        simpa [PacketAtom.evaluation] using
          (agree q.member).atom_jets (.raw sign α)
      have h := hOld.cutoff_raw_loss old hjoinOld sign α word hw z hzOld hreadyOld
        (PacketTest.mainLossDemandAt_mono (Q.tests q.member).ownerRegion_subset hdem) hzdomOld
      rw [← (startRestrictionSourceAgreement V q).cost] at h; dsimp [old, startRestrictionSourceIndex] at h; simpa only [← hjet] using h
    · intro q hjoin sign j α l hα word hw z hz hready hdem hzdom
      let old := startRestrictionSourceIndex V q; have hjoinOld : old.term.mechanism.joinIndex = none := by rw [← (startRestrictionSourceAgreement V q).mechanism]; exact hjoin
      have hzOld := startRestriction_active_toOld ha V q hz
      have hreadyOld : H.Ready (A.test q.member).path z.re := by
        simpa only [(Q.tests q.member).path] using hready
      have hzdomOld := congrFun (congrFun (congrFun
        (agree q.member).backgroundRawDomains l) sign) ⟨j.castSucc, α⟩ ▸ hzdom
      have hjet : ((E' q.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet =
          ((E q.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet := by
        simpa [PacketAtom.evaluation] using
          (agree q.member).atom_jets (.backgroundRaw l sign ⟨j.castSucc, α⟩)
      have h := hOld.cutoff_background_raw_loss old hjoinOld sign j α l hα word hw z hzOld hreadyOld
        (PacketTest.backgroundDemandAt_mono (Q.tests q.member).ownerRegion_subset hdem) hzdomOld
      rw [← (startRestrictionSourceAgreement V q).cost] at h; dsimp [old, startRestrictionSourceIndex] at h; simpa only [← hjet] using h
    · intro q hjoin l word hw z hz hready
      let old := startRestrictionSourceIndex V q
      have hsign : old.sign = q.sign := rfl
      have hband : old.band = q.band := rfl
      have hjoinOld : old.term.mechanism.joinIndex = none := by rw [← (startRestrictionSourceAgreement V q).mechanism]; exact hjoin
      have hzOld := startRestriction_active_toOld ha V q hz
      have hreadyOld : H.Ready (A.test q.member).path z.re := by
        simpa only [(Q.tests q.member).path] using hready
      have hjet : ((E' q.member).background q.sign q.band l).jet =
          ((E q.member).background q.sign q.band l).jet := by
        simpa [PacketAtom.evaluation] using
          (agree q.member).atom_jets (.background q.sign q.band l)
      have h := hOld.cutoff_background_loss old hjoinOld l word hw z hzOld hreadyOld
      rw [← (startRestrictionSourceAgreement V q).cost] at h; dsimp [old, startRestrictionSourceIndex] at h; simpa [hsign, hband, ← hjet] using h
    · intro q c r hr hd hl cos hc hmech word hw z hz hready
      let old := startRestrictionSourceIndex V q
      have hmechOld : old.term.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc := by rw [(startRestrictionSourceAgreement V q).mechanism] at hmech; exact hmech
      have hzOld := startRestriction_active_toOld ha V q hz
      have hreadyOld : H.Ready (A.test q.member).path z.re := by
        simpa only [(Q.tests q.member).path] using hready
      have hjet : ((E' q.member).cutoff c).jet = ((E q.member).cutoff c).jet := by
        simpa [PacketAtom.evaluation] using
          (agree q.member).atom_jets (.cutoff c)
      have h := hOld.cutoff_rule_loss old c r hr hd hl cos hc hmechOld word hw z hzOld hreadyOld
      rw [← (startRestrictionSourceAgreement V q).cost] at h; dsimp [old, startRestrictionSourceIndex] at h; simpa only [← hjet] using h
    · intro q hjoin r hr hband word hw z hz hready
      let old := startRestrictionSourceIndex V q
      have hsign : old.sign = q.sign := rfl
      have hjoinOld : old.term.mechanism.joinIndex = none := by rw [← (startRestrictionSourceAgreement V q).mechanism]; exact hjoin
      have hzOld := startRestriction_active_toOld ha V q hz
      have hreadyOld : H.Ready (A.test q.member).path z.re := by
        simpa only [(Q.tests q.member).path] using hready
      have h := hOld.cutoff_normalization_loss old hjoinOld r hr hband word hw z hzOld hreadyOld
      rw [← (startRestrictionSourceAgreement V q).cost] at h; dsimp [old, startRestrictionSourceIndex] at h; simpa [hsign, ← hnorm q.member q.sign r hr] using h
    · intro q hjoin sign j l hjl z hz hready hroom
      let old := startRestrictionSourceIndex V q
      have hjoinOld : old.term.mechanism.joinIndex = none := by rw [← (startRestrictionSourceAgreement V q).mechanism]; exact hjoin
      have hzOld := startRestriction_active_toOld ha V q hz
      have hreadyOld : H.Ready (A.test q.member).path z.re := by
        simpa only [(Q.tests q.member).path] using hready
      have hroomOld := startRestriction_room_subset Q q.member sign j hroom
      have hscale := startRestriction_scale_eq Q q.member sign j l z
      have h := hOld.cutoff_scale_loss old hjoinOld sign j l hjl z hzOld hreadyOld hroomOld
      rw [← (startRestrictionSourceAgreement V q).cost] at h
      dsimp [old, startRestrictionSourceIndex] at h
      simpa only [← hscale] using h
    · intro q j hjoin r hr hband word hw z hz hready hzcollar
      let old := startRestrictionSourceIndex V q
      have hsign : old.sign = q.sign := rfl
      have hjoinOld : old.term.mechanism.joinIndex = some j := by rw [← (startRestrictionSourceAgreement V q).mechanism]; exact hjoin
      have hzOld := startRestriction_active_toOld ha V q hz
      have hreadyOld : H.Ready (A.test q.member).path z.re := by
        simpa only [(Q.tests q.member).path] using hready
      have hcollarOld := startRestriction_collar_subset Q q.member q.sign j hzcollar
      have hscale := startRestriction_scale_eq Q q.member q.sign j j z
      have hcost := (startRestrictionJoinCost_eq Q q.member j z.re).symm
      have h := hOld.join_normalization_loss old j hjoinOld r hr hband word hw z hzOld hreadyOld hcollarOld
      dsimp [old, startRestrictionSourceIndex] at h; simpa [hsign, ← hnorm q.member q.sign r hr, ← hscale, hcost] using h
    · intro q j hjoin r hr hlt word hw z hz hready hzdom
      let old := startRestrictionSourceIndex V q
      have hjoinOld : old.term.mechanism.joinIndex = some j := by rw [← (startRestrictionSourceAgreement V q).mechanism]; exact hjoin
      have hzOld := startRestriction_active_toOld ha V q hz
      have hreadyOld : H.Ready (A.test q.member).path z.re := by
        simpa only [(Q.tests q.member).path] using hready
      have hdomOld := startRestriction_room_subset Q q.member q.sign r.band hzdom
      have hcost := (startRestrictionJoinCost_eq Q q.member j z.re).symm
      have h := hOld.later_join_normalization_loss old j hjoinOld r hr hlt word hw z hzOld hreadyOld hdomOld
      dsimp [old, startRestrictionSourceIndex] at h
      rw [← hnorm q.member q.sign r hr] at h
      rw [hcost] at h
      exact h
    · intro q j hjoin z hz hready
      let old := startRestrictionSourceIndex V q
      have hjoinOld : old.term.mechanism.joinIndex = some j := by rw [← (startRestrictionSourceAgreement V q).mechanism]; exact hjoin
      have hzOld := startRestriction_active_toOld ha V q hz
      have hreadyOld : H.Ready (A.test q.member).path z.re := by
        simpa only [(Q.tests q.member).path] using hready
      have hcost := (startRestrictionJoinCost_eq Q q.member j z.re).symm
      have h := hOld.join_factor_loss old j hjoinOld z hzOld hreadyOld
      unfold JoinFactorsBoundedAt at h ⊢
      dsimp [old, startRestrictionSourceIndex] at h
      rw [hcost] at h
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro sign l α hjl hα word hw hzroom hzdom
        have hzroomOld := startRestriction_room_subset Q q.member sign l hzroom
        have hjet : ((E' q.member).raw sign ⟨l.castSucc, α⟩).jet =
            ((E q.member).raw sign ⟨l.castSucc, α⟩).jet := by
          simpa [PacketAtom.evaluation] using
            (agree q.member).atom_jets (.raw sign ⟨l.castSucc, α⟩)
        have hdom := congrFun (congrFun (agree q.member).domains sign) ⟨l.castSucc, α⟩ ▸ hzdom
        simpa only [hjet] using h.1 sign l α hjl
          (PacketTest.mainDemandAt_mono (Q.tests q.member).ownerRegion_subset hα) word hw hzroomOld hdom
      · intro sign j' α l hjl hl word hw hzroom hdem hzdom
        have hzroomOld := startRestriction_room_subset Q q.member sign j' hzroom
        have hjet : ((E' q.member).backgroundRaw l sign ⟨j'.castSucc, α⟩).jet =
            ((E q.member).backgroundRaw l sign ⟨j'.castSucc, α⟩).jet := by
          simpa [PacketAtom.evaluation] using
            (agree q.member).atom_jets (.backgroundRaw l sign ⟨j'.castSucc, α⟩)
        have hdom := congrFun (congrFun (congrFun
          (agree q.member).backgroundRawDomains l) sign) ⟨j'.castSucc, α⟩ ▸ hzdom
        simpa only [hjet] using h.2.1 sign j' α l hjl hl word hw hzroomOld
          (PacketTest.backgroundDemandAt_mono (Q.tests q.member).ownerRegion_subset hdem) hdom
      · intro sign l l' hjl word hw hzroom
        have hzroomOld := startRestriction_room_subset Q q.member sign l hzroom
        have hjet : ((E' q.member).background sign l l').jet =
            ((E q.member).background sign l l').jet := by
          simpa [PacketAtom.evaluation] using
            (agree q.member).atom_jets (.background sign l l')
        simpa only [hjet] using h.2.2.1 sign l l' hjl word hw hzroomOld
      · intro sign j' l hjl hle hzroom
        have hroom := startRestriction_room_subset Q q.member sign j' hzroom
        have hscale := startRestriction_scale_eq Q q.member sign j' l z
        simpa only [hscale] using h.2.2.2 sign j' l hjl hle hroom
  let D : DifferentiatedPacketBounds Q.family E' := {
    toUniformPacketBounds := V.bounds
    fixedSourceLossData := L
    sourceLossEvent := by
      intro epsilon hε
      obtain ⟨K₀, H₀, hallowed, htail⟩ := B.sourceLossEvent epsilon hε
      refine ⟨K₀, H₀, ?_, ?_⟩
      · simpa only [Q.threshold] using hallowed
      · intro K H hK hH
        obtain ⟨hKnn, hbounds⟩ := htail K H hK hH
        refine ⟨hKnn, ?_⟩
        intro hcmp
        apply hnumeric epsilon K H
        apply hbounds
        simpa only [V.threshold] using hcmp
    background_transition := fun l sign j t ht matchAt => by
      change UniformBackgroundTransition Q.family E' l sign j t.budget
        V.bounds.threshold V.bounds.constant
      let old := B.background_transition l sign j t ht matchAt
      let formula : PacketFormula C :=
        PacketFormula.backgroundTransition l sign j old.truncation.terms.toList
      let support : ∀ atom, atom ∈ formula.atoms →
          atom = .background sign j l ∨ atom = .logarithm sign j j ∨
            (∃ a ∈ old.truncation.terms.toList,
              atom = .backgroundRaw l sign (PacketLabel.child j 0 a)) ∨
            atom = .backgroundRaw l sign ⟨j.castSucc, 0⟩ :=
        fun atom ha => backgroundTransitionAtomSupport l sign j old.truncation.terms.toList
          (by simpa [formula] using ha)
      let hdomains : ∀ i atom, atom ∈ formula.atoms →
          (Q.family.test i).admittedRegion V.bounds.threshold sign j .fringe ⊆ atom.domain (E' i) :=
        fun i atom ha =>
          (restrictedBackgroundFormulaAtomDomains (Q.tests i) (agree i)
            sign j l 0 old.truncation.terms.toList (old.evaluation i) (hfringeV i sign j)
            (fun _ hz => hz.1) support) atom ha
      let evaluation : ∀ i, FormulaEvaluation (E' i) formula
          ((Q.family.test i).admittedRegion V.bounds.threshold sign j .fringe) := fun i =>
        restrictFormulaEvaluation (Q.tests i) (agree i) formula
          (hfringeV i sign j) (hdomains i) (old.evaluation i)
      let result : UniformBackgroundTransition Q.family E' l sign j t.budget
          V.bounds.threshold V.bounds.constant := {
        truncation := old.truncation
        cutoff_positive := old.cutoff_positive
        truncation_terms := old.truncation_terms
        evaluation := evaluation
        estimate := by
          intro i word hw z hz
          have h := old.estimate i word hw z (hfringeV i sign j hz)
          rw [V.constant, startRestriction_scale_eq Q i sign j j z,
            restrictFormulaEvaluation_jet (Q.tests i) (agree i) formula
              (hfringeV i sign j) (hdomains i) (old.evaluation i)]
          exact h
        zero_child := by
          intro i h word hw z hz
          have hOld := old.zero_child i h word hw z (hfringeV i sign j hz)
          have hraw : ((E' i).backgroundRaw l sign (PacketLabel.child j 0 0)).jet word =
              ((E i).backgroundRaw l sign (PacketLabel.child j 0 0)).jet word := by
            simpa [PacketAtom.evaluation] using
              congrFun ((agree i).atom_jets
                (.backgroundRaw l sign (PacketLabel.child j 0 0))) word
          have hbg : ((E' i).background sign ⟨j.val + 1, h⟩ l).jet word =
              ((E i).background sign ⟨j.val + 1, h⟩ l).jet word := by
            simpa [PacketAtom.evaluation] using
              congrFun ((agree i).atom_jets
                (.background sign ⟨j.val + 1, h⟩ l)) word
          simpa only [← hraw, ← hbg] using hOld
      }
      exact result
    background_label_transition := fun l sign j α t ht hα hreq => by
      change UniformBackgroundLabelTransition Q.family E' l sign j α t.budget
        V.bounds.threshold V.bounds.constant
      let old := B.background_label_transition l sign j α t ht hα hreq
      let formula : PacketFormula C :=
        PacketFormula.backgroundLabelTransition l sign j α old.truncation.terms.toList
      let support : ∀ atom, atom ∈ formula.atoms →
          atom = .background sign j l ∨ atom = .logarithm sign j j ∨
            (∃ a ∈ old.truncation.terms.toList,
              atom = .backgroundRaw l sign (PacketLabel.child j α a)) ∨
            atom = .backgroundRaw l sign ⟨j.castSucc, α⟩ :=
        fun atom ha => backgroundLabelTransitionAtomSupport l sign j α
          old.truncation.terms.toList (by simpa [formula] using ha)
      let hdomains : ∀ i atom, atom ∈ formula.atoms →
          (Q.family.test i).admittedRegion V.bounds.threshold sign j .fringe ⊆ atom.domain (E' i) :=
        fun i atom ha =>
          (restrictedBackgroundFormulaAtomDomains (Q.tests i) (agree i)
            sign j l α old.truncation.terms.toList (old.evaluation i) (hfringeV i sign j)
            (fun _ hz => hz.1) support) atom ha
      let evaluation : ∀ i, FormulaEvaluation (E' i) formula
          ((Q.family.test i).admittedRegion V.bounds.threshold sign j .fringe) := fun i =>
        restrictFormulaEvaluation (Q.tests i) (agree i) formula
          (hfringeV i sign j) (hdomains i) (old.evaluation i)
      let result : UniformBackgroundLabelTransition Q.family E' l sign j α t.budget
          V.bounds.threshold V.bounds.constant := {
        truncation := old.truncation
        truncation_terms := old.truncation_terms
        evaluation := evaluation
        estimate := by
          intro i word hw z hz
          have h := old.estimate i word hw z (hfringeV i sign j hz)
          rw [V.constant, startRestriction_scale_eq Q i sign j j z,
            restrictFormulaEvaluation_jet (Q.tests i) (agree i) formula
              (hfringeV i sign j) (hdomains i) (old.evaluation i)]
          exact h
      }
      exact result
    differentiated_background_join := by
      intro i sign j hnext l word hw z hz hready
      have hzOld : z ∈ ((A.test i).geometry.room sign j).collar := by
        exact startRestriction_collar_subset Q i sign j hz
      have hreadyOld : B.toUniformPacketBounds.threshold.Ready (A.test i).path z.re := by
        simpa only [V.threshold, (Q.tests i).path] using hready
      have hbound := B.differentiated_background_join i sign j hnext l word hw z hzOld hreadyOld
      have hbg1 : ((E' i).background sign j l).jet word z =
          ((E i).background sign j l).jet word z := by
        simpa [PacketAtom.evaluation] using
          congrFun (congrFun ((agree i).atom_jets (.background sign j l)) word) z
      have hbg2 : ((E' i).background sign ⟨j.val + 1, hnext⟩ l).jet word z =
          ((E i).background sign ⟨j.val + 1, hnext⟩ l).jet word z := by
        simpa [PacketAtom.evaluation] using
          congrFun (congrFun
            ((agree i).atom_jets (.background sign ⟨j.val + 1, hnext⟩ l)) word) z
      rw [← hbg1, ← hbg2, ← V.constant, ← V.joinPrecision,
        (startRestrictionJoinCost_eq Q i j z.re).symm] at hbound
      exact hbound
  }
  exact ⟨{
    bounds := D
    uniform := rfl
    losses := hnumeric
    joinWeight := rfl
    joinReserve := rfl
    background_truncation := fun _ _ _ _ _ _ => rfl }⟩

end Hilbert16.Blueprint
