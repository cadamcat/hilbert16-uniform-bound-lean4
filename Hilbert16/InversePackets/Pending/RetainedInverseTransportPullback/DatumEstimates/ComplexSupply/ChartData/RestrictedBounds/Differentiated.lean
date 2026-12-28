import Hilbert16.Blueprint.FamilyThresholdEvents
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
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Uniform
/-! # Differentiated source losses with retained cuts on smaller chart rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.ControlledResponse

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {rs : FlagPacketResponse A seed}

private def narrowedSourceIndex {W : NarrowedResponse rs}
    {B : UniformPacketBounds rs.family rs.evaluation} (V : NarrowedUniformBounds W B)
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

private theorem restrictedBackgroundFormulaAtomDomains (W : NarrowedResponse rs)
    (member : ι) (sign : Bool) (j l : Fin m) (α : Space j.val) (terms : List ℝ)
    {f : PacketFormula C} {D D' : Set ℂ}
    (old : FormulaEvaluation (rs.evaluation member) f D) (hsub : D' ⊆ D)
    (hfringe : D' ⊆ ((W.family.test member).geometry.room sign j).fringe)
    (support : ∀ atom, atom ∈ f.atoms →
      atom = .background sign j l ∨ atom = .logarithm sign j j ∨
        (∃ a ∈ terms, atom = .backgroundRaw l sign (PacketLabel.child j α a)) ∨
        atom = .backgroundRaw l sign ⟨j.castSucc, α⟩) :
    ∀ atom, atom ∈ f.atoms → D' ⊆ atom.domain (W.restrictedEvaluation member) := by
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
      have heq := congrFun (congrFun (congrFun (W.evaluationAgreement member).backgroundRawDomains node) sign') label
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

private theorem narrowedSourceAgreement {W : NarrowedResponse rs}
    {B : UniformPacketBounds rs.family rs.evaluation} (V : NarrowedUniformBounds W B)
    (q : PacketSourceIndex V.bounds) :
    PacketSourceStartRestriction (narrowedSourceIndex V q).term q.term
      (W.family.test q.member).geometry.commonStart :=
  V.terms q.member q.sign q.band q.atom q.requested q.word q.word_requested q.direction q.index

private theorem narrowed_active_toOld {W : NarrowedResponse rs}
    {B : UniformPacketBounds rs.family rs.evaluation} (V : NarrowedUniformBounds W B)
    (q : PacketSourceIndex V.bounds) {z : ℂ} (hz : z ∈ q.active) :
    z ∈ (narrowedSourceIndex V q).active := by
  obtain ⟨hsrc, hvalue⟩ := hz
  have hhalf : (W.family.test q.member).geometry.commonStart < z.re := by
    simpa only [(W.family.test q.member).geometry.common_start] using hsrc.1.1.1.1
  have hvalueOld : (narrowedSourceIndex V q).term.value z ≠ 0 := by
    have hv := (narrowedSourceAgreement V q).value z
    rw [if_pos hhalf] at hv
    rw [← hv]
    exact hvalue
  exact ⟨PacketTest.sourceRegion_mono (W.ownerRegion_subset q.member) (W.anchor_response q.member)
    (fun u h => by simpa only [V.threshold, W.path q.member] using h) hsrc, hvalueOld⟩

private theorem geometryScale_eq
    {m k : ℕ} {F : FlagSignature m k} {P1 P2 : FreePath F}
    (hp : P1 = P2) {D1 : Bool → Fin m → BandDetermination P1}
    {D2 : Bool → Fin m → BandDetermination P2} (hd : HEq D1 D2)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (D1 sign j).scale l z = (D2 sign j).scale l z := by
  subst hp
  cases hd
  rfl

private theorem narrowed_scale_eq (W : NarrowedResponse rs) (member : ι)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    ((W.family.test member).geometry.determination sign j).scale l z =
      ((rs.family.test member).geometry.determination sign j).scale l z :=
  geometryScale_eq (W.path member) (W.determination member) sign j l z

private theorem narrowedJoinCost_eq (W : NarrowedResponse rs) (member : ι)
    (j : Fin m) (u : ℝ) :
    (W.family.test member).path.joinCost j u = (rs.family.test member).path.joinCost j u := by
  rw [W.path member]

private theorem formulaEvaluation_narrowing_proof (W : NarrowedResponse rs) (member : ι)
    (f : PacketFormula C) {D D' : Set ℂ} (hsub : D' ⊆ D)
    (hdomains : ∀ atom ∈ f.atoms, D' ⊆ atom.domain (W.restrictedEvaluation member))
    (old : FormulaEvaluation (rs.evaluation member) f D) :
    ∃ V' : FormulaEvaluation (W.restrictedEvaluation member) f D', V'.jet = old.jet :=
  formulaEvaluation_startRestriction_exists (W.input_eq member)
    (W.evaluationAgreement member) f hsub hdomains old

private def restrictFormulaEvaluation (W : NarrowedResponse rs) (member : ι)
    (f : PacketFormula C) {D D' : Set ℂ} (hsub : D' ⊆ D)
    (hdomains : ∀ atom ∈ f.atoms, D' ⊆ atom.domain (W.restrictedEvaluation member))
    (old : FormulaEvaluation (rs.evaluation member) f D) :
    FormulaEvaluation (W.restrictedEvaluation member) f D' :=
  Classical.choose (formulaEvaluation_narrowing_proof W member f hsub hdomains old)

private theorem restrictFormulaEvaluation_jet (W : NarrowedResponse rs) (member : ι)
    (f : PacketFormula C) {D D' : Set ℂ} (hsub : D' ⊆ D)
    (hdomains : ∀ atom ∈ f.atoms, D' ⊆ atom.domain (W.restrictedEvaluation member))
    (old : FormulaEvaluation (rs.evaluation member) f D) :
    (restrictFormulaEvaluation W member f hsub hdomains old).jet = old.jet :=
  Classical.choose_spec (formulaEvaluation_narrowing_proof W member f hsub hdomains old)

/-- Differentiated bounds on the narrowed full evaluation retain the old
source losses, reserves and both kinds of planned transition cuts.
Source: 03-separation.tex:91–205; 04-calculus.tex:46–77,101–158,407–452. -/
structure NarrowedDifferentiatedBounds {W : NarrowedResponse rs}
    (B : DifferentiatedPacketBounds rs.family rs.evaluation)
    (V : NarrowedUniformBounds W B.toUniformPacketBounds) where
  bounds : DifferentiatedPacketBounds W.family W.restrictedEvaluation
  uniform : bounds.toUniformPacketBounds = V.bounds
  losses : ∀ (epsilon K : ℝ) (H : RateThreshold m),
    NumericalSourceLossBounds rs.family rs.evaluation B.toUniformPacketBounds
      B.fixedSourceLossData epsilon K H →
      NumericalSourceLossBounds W.family W.restrictedEvaluation bounds.toUniformPacketBounds
        bounds.fixedSourceLossData epsilon K H
  joinWeight : bounds.joinWeight = B.joinWeight
  joinReserve : bounds.joinReserve = B.joinReserve
  transition_cuts : ∀ t ht, (bounds.transition t ht).truncation =
    (B.transition t ht).truncation
  background_cuts : ∀ l sign j t ht hm,
    (bounds.background_transition l sign j t ht hm).truncation =
      (B.background_transition l sign j t ht hm).truncation

/-- Retain the response's differentiated bounds through the native chart
narrowing, using its original indexed sources and original transition cuts.
Source: 03-separation.tex:91–205; 04-calculus.tex:46–77,101–158,407–452. -/
theorem NarrowedResponse.differentiatedBounds_exists (W : NarrowedResponse rs)
    (B : DifferentiatedPacketBounds rs.family rs.evaluation)
    (V : NarrowedUniformBounds W B.toUniformPacketBounds) :
    Nonempty (NarrowedDifferentiatedBounds B V) := by
  let norm : ∀ i sign r, r ∈ R.normalizations →
      FormulaEvaluation (W.restrictedEvaluation i) (PacketFormula.normalization sign r.band r.exponent)
        ((W.family.test i).geometry.room sign r.band).domain := by
    intro i sign r hr
    apply restrictFormulaEvaluation W i
      (PacketFormula.normalization sign r.band r.exponent)
    · exact W.domains i sign r.band
    · intro atom ha z hz
      obtain ⟨l, rfl⟩ := normalizationAtomSupport sign r.band r.exponent ha
      simpa [PacketAtom.domain] using hz
    · exact B.normalization i sign r hr
  have hnorm : ∀ i sign r (hr : r ∈ R.normalizations),
      (norm i sign r hr).jet = (B.normalization i sign r hr).jet := by
    intro i sign r hr
    exact restrictFormulaEvaluation_jet W i
      (PacketFormula.normalization sign r.band r.exponent)
      (by
        exact W.domains i sign r.band)
      (by
        intro atom ha z hz
        obtain ⟨l, rfl⟩ := normalizationAtomSupport sign r.band r.exponent ha
        simpa [PacketAtom.domain] using hz)
      (B.normalization i sign r hr)
  let L : FixedSourceLossData W.family W.restrictedEvaluation V.bounds := {
    normalization := norm
    joinWeight := B.joinWeight
    joinWeight_nonnegative := B.joinWeight_nonnegative
    joinReserve := B.joinReserve
    joinReserve_positive := B.joinReserve_positive
    joinReserve_lt_one := B.joinReserve_lt_one
    join_precision_room := by
      intro q j hjoin
      let old := narrowedSourceIndex V q
      have hjoinOld : old.term.mechanism.joinIndex = some j := by rw [← (narrowedSourceAgreement V q).mechanism]; exact hjoin
      have h := B.join_precision_room old j hjoinOld
      rw [← (narrowedSourceAgreement V q).precision, ← (narrowedSourceAgreement V q).costLower] at h; dsimp [old, narrowedSourceIndex] at h; simpa only [← W.constant q.member, ← congrFun (W.epsilon q.member) j] using h
  }
  have hnumeric : ∀ (epsilon K : ℝ) (H : RateThreshold m),
      NumericalSourceLossBounds rs.family rs.evaluation B.toUniformPacketBounds B.fixedSourceLossData epsilon K H →
        NumericalSourceLossBounds W.family W.restrictedEvaluation V.bounds L epsilon K H := by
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
      have hzOld := narrowed_active_toOld V q hz
      have hreadyOld : H.Ready (rs.family.test q.member).path z.re := by
        simpa only [W.path q.member] using hready
      have h := hOld.cost_large (narrowedSourceIndex V q) z hzOld hreadyOld
      rw [← (narrowedSourceAgreement V q).cost] at h
      exact h
    · intro q hjoin sign α word hw z hz hready hdem hzdom
      let old := narrowedSourceIndex V q; have hjoinOld : old.term.mechanism.joinIndex = none := by rw [← (narrowedSourceAgreement V q).mechanism]; exact hjoin
      have hzOld := narrowed_active_toOld V q hz
      have hreadyOld : H.Ready (rs.family.test q.member).path z.re := by
        simpa only [W.path q.member] using hready
      have hzdomOld : z ∈ (rs.evaluation q.member).lossDomain sign α :=
        PacketEvaluation.lossDomain_mono (rs.evaluation q.member) (W.restrictedEvaluation q.member)
          (fun j z hz => ⟨W.domains q.member sign j hz.1,
            by simpa only [W.side q.member sign j] using hz.2⟩)
          (by rw [(W.evaluationAgreement q.member).domains]) hzdom
      have hjet : ((W.restrictedEvaluation q.member).raw sign α).jet =
          ((rs.evaluation q.member).raw sign α).jet := by
        simpa [PacketAtom.evaluation] using
          (W.evaluationAgreement q.member).atom_jets (.raw sign α)
      have h := hOld.cutoff_raw_loss old hjoinOld sign α word hw z hzOld hreadyOld
        (PacketTest.mainLossDemandAt_mono (W.ownerRegion_subset q.member) hdem) hzdomOld
      rw [← (narrowedSourceAgreement V q).cost] at h; dsimp [old, narrowedSourceIndex] at h; simpa only [← hjet] using h
    · intro q hjoin sign j α l hα word hw z hz hready hdem hzdom
      let old := narrowedSourceIndex V q; have hjoinOld : old.term.mechanism.joinIndex = none := by rw [← (narrowedSourceAgreement V q).mechanism]; exact hjoin
      have hzOld := narrowed_active_toOld V q hz
      have hreadyOld : H.Ready (rs.family.test q.member).path z.re := by
        simpa only [W.path q.member] using hready
      have hzdomOld := congrFun (congrFun (congrFun
        (W.evaluationAgreement q.member).backgroundRawDomains l) sign) ⟨j.castSucc, α⟩ ▸ hzdom
      have hjet : ((W.restrictedEvaluation q.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet =
          ((rs.evaluation q.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet := by
        simpa [PacketAtom.evaluation] using
          (W.evaluationAgreement q.member).atom_jets (.backgroundRaw l sign ⟨j.castSucc, α⟩)
      have h := hOld.cutoff_background_raw_loss old hjoinOld sign j α l hα word hw z hzOld hreadyOld
        (PacketTest.backgroundDemandAt_mono (W.ownerRegion_subset q.member) hdem) hzdomOld
      rw [← (narrowedSourceAgreement V q).cost] at h; dsimp [old, narrowedSourceIndex] at h; simpa only [← hjet] using h
    · intro q hjoin l word hw z hz hready
      let old := narrowedSourceIndex V q
      have hsign : old.sign = q.sign := rfl
      have hband : old.band = q.band := rfl
      have hjoinOld : old.term.mechanism.joinIndex = none := by rw [← (narrowedSourceAgreement V q).mechanism]; exact hjoin
      have hzOld := narrowed_active_toOld V q hz
      have hreadyOld : H.Ready (rs.family.test q.member).path z.re := by
        simpa only [W.path q.member] using hready
      have hjet : ((W.restrictedEvaluation q.member).background q.sign q.band l).jet =
          ((rs.evaluation q.member).background q.sign q.band l).jet := by
        simpa [PacketAtom.evaluation] using
          (W.evaluationAgreement q.member).atom_jets (.background q.sign q.band l)
      have h := hOld.cutoff_background_loss old hjoinOld l word hw z hzOld hreadyOld
      rw [← (narrowedSourceAgreement V q).cost] at h; dsimp [old, narrowedSourceIndex] at h; simpa [hsign, hband, ← hjet] using h
    · intro q c r hr hd hl cos hc hmech word hw z hz hready
      let old := narrowedSourceIndex V q
      have hmechOld : old.term.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc := by rw [(narrowedSourceAgreement V q).mechanism] at hmech; exact hmech
      have hzOld := narrowed_active_toOld V q hz
      have hreadyOld : H.Ready (rs.family.test q.member).path z.re := by
        simpa only [W.path q.member] using hready
      have hjet : ((W.restrictedEvaluation q.member).cutoff c).jet = ((rs.evaluation q.member).cutoff c).jet := by
        simpa [PacketAtom.evaluation] using
          (W.evaluationAgreement q.member).atom_jets (.cutoff c)
      have h := hOld.cutoff_rule_loss old c r hr hd hl cos hc hmechOld word hw z hzOld hreadyOld
      rw [← (narrowedSourceAgreement V q).cost] at h; dsimp [old, narrowedSourceIndex] at h; simpa only [← hjet] using h
    · intro q hjoin r hr hband word hw z hz hready
      let old := narrowedSourceIndex V q
      have hsign : old.sign = q.sign := rfl
      have hjoinOld : old.term.mechanism.joinIndex = none := by rw [← (narrowedSourceAgreement V q).mechanism]; exact hjoin
      have hzOld := narrowed_active_toOld V q hz
      have hreadyOld : H.Ready (rs.family.test q.member).path z.re := by
        simpa only [W.path q.member] using hready
      have h := hOld.cutoff_normalization_loss old hjoinOld r hr hband word hw z hzOld hreadyOld
      rw [← (narrowedSourceAgreement V q).cost] at h; dsimp [old, narrowedSourceIndex] at h; simpa [hsign, ← hnorm q.member q.sign r hr] using h
    · intro q hjoin sign j l hjl z hz hready hroom
      let old := narrowedSourceIndex V q
      have hjoinOld : old.term.mechanism.joinIndex = none := by rw [← (narrowedSourceAgreement V q).mechanism]; exact hjoin
      have hzOld := narrowed_active_toOld V q hz
      have hreadyOld : H.Ready (rs.family.test q.member).path z.re := by
        simpa only [W.path q.member] using hready
      have hroomOld := W.domains q.member sign j hroom
      have hscale := narrowed_scale_eq W q.member sign j l z
      have h := hOld.cutoff_scale_loss old hjoinOld sign j l hjl z hzOld hreadyOld hroomOld
      rw [← (narrowedSourceAgreement V q).cost] at h
      dsimp [old, narrowedSourceIndex] at h
      simpa only [← hscale] using h
    · intro q j hjoin r hr hband word hw z hz hready hzcollar
      let old := narrowedSourceIndex V q
      have hsign : old.sign = q.sign := rfl
      have hjoinOld : old.term.mechanism.joinIndex = some j := by rw [← (narrowedSourceAgreement V q).mechanism]; exact hjoin
      have hzOld := narrowed_active_toOld V q hz
      have hreadyOld : H.Ready (rs.family.test q.member).path z.re := by
        simpa only [W.path q.member] using hready
      have hcollarOld := W.collars q.member q.sign j hzcollar
      have hscale := narrowed_scale_eq W q.member q.sign j j z
      have hcost := (narrowedJoinCost_eq W q.member j z.re).symm
      have h := hOld.join_normalization_loss old j hjoinOld r hr hband word hw z hzOld hreadyOld hcollarOld
      dsimp [old, narrowedSourceIndex] at h; simpa [hsign, ← hnorm q.member q.sign r hr, ← hscale, hcost] using h
    · intro q j hjoin r hr hlt word hw z hz hready hzdom
      let old := narrowedSourceIndex V q
      have hjoinOld : old.term.mechanism.joinIndex = some j := by rw [← (narrowedSourceAgreement V q).mechanism]; exact hjoin
      have hzOld := narrowed_active_toOld V q hz
      have hreadyOld : H.Ready (rs.family.test q.member).path z.re := by
        simpa only [W.path q.member] using hready
      have hdomOld := W.domains q.member q.sign r.band hzdom
      have hcost := (narrowedJoinCost_eq W q.member j z.re).symm
      have h := hOld.later_join_normalization_loss old j hjoinOld r hr hlt word hw z hzOld hreadyOld hdomOld
      dsimp [old, narrowedSourceIndex] at h
      rw [← hnorm q.member q.sign r hr] at h
      rw [hcost] at h
      exact h
    · intro q j hjoin z hz hready
      let old := narrowedSourceIndex V q
      have hjoinOld : old.term.mechanism.joinIndex = some j := by rw [← (narrowedSourceAgreement V q).mechanism]; exact hjoin
      have hzOld := narrowed_active_toOld V q hz
      have hreadyOld : H.Ready (rs.family.test q.member).path z.re := by
        simpa only [W.path q.member] using hready
      have hcost := (narrowedJoinCost_eq W q.member j z.re).symm
      have h := hOld.join_factor_loss old j hjoinOld z hzOld hreadyOld
      unfold JoinFactorsBoundedAt at h ⊢
      dsimp [old, narrowedSourceIndex] at h
      rw [hcost] at h
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro sign l α hjl hα word hw hzroom hzdom
        have hzroomOld := W.domains q.member sign l hzroom
        have hjet : ((W.restrictedEvaluation q.member).raw sign ⟨l.castSucc, α⟩).jet =
            ((rs.evaluation q.member).raw sign ⟨l.castSucc, α⟩).jet := by
          simpa [PacketAtom.evaluation] using
            (W.evaluationAgreement q.member).atom_jets (.raw sign ⟨l.castSucc, α⟩)
        have hdom := congrFun (congrFun (W.evaluationAgreement q.member).domains sign) ⟨l.castSucc, α⟩ ▸ hzdom
        simpa only [hjet] using h.1 sign l α hjl
          (PacketTest.mainDemandAt_mono (W.ownerRegion_subset q.member) hα) word hw hzroomOld hdom
      · intro sign j' α l hjl hl word hw hzroom hdem hzdom
        have hzroomOld := W.domains q.member sign j' hzroom
        have hjet : ((W.restrictedEvaluation q.member).backgroundRaw l sign ⟨j'.castSucc, α⟩).jet =
            ((rs.evaluation q.member).backgroundRaw l sign ⟨j'.castSucc, α⟩).jet := by
          simpa [PacketAtom.evaluation] using
            (W.evaluationAgreement q.member).atom_jets (.backgroundRaw l sign ⟨j'.castSucc, α⟩)
        have hdom := congrFun (congrFun (congrFun
          (W.evaluationAgreement q.member).backgroundRawDomains l) sign) ⟨j'.castSucc, α⟩ ▸ hzdom
        simpa only [hjet] using h.2.1 sign j' α l hjl hl word hw hzroomOld
          (PacketTest.backgroundDemandAt_mono (W.ownerRegion_subset q.member) hdem) hdom
      · intro sign l l' hjl word hw hzroom
        have hzroomOld := W.domains q.member sign l hzroom
        have hjet : ((W.restrictedEvaluation q.member).background sign l l').jet =
            ((rs.evaluation q.member).background sign l l').jet := by
          simpa [PacketAtom.evaluation] using
            (W.evaluationAgreement q.member).atom_jets (.background sign l l')
        simpa only [hjet] using h.2.2.1 sign l l' hjl word hw hzroomOld
      · intro sign j' l hjl hle hzroom
        have hroom := W.domains q.member sign j' hzroom
        have hscale := narrowed_scale_eq W q.member sign j' l z
        simpa only [hscale] using h.2.2.2 sign j' l hjl hle hroom
  let D : DifferentiatedPacketBounds W.family W.restrictedEvaluation := {
    toUniformPacketBounds := V.bounds
    fixedSourceLossData := L
    sourceLossEvent := by
      intro epsilon hε
      obtain ⟨K₀, H₀, hallowed, htail⟩ := B.sourceLossEvent epsilon hε
      refine ⟨K₀, H₀, ?_, ?_⟩
      · simpa only [W.threshold] using hallowed
      · intro K H hK hH
        obtain ⟨hKnn, hbounds⟩ := htail K H hK hH
        refine ⟨hKnn, ?_⟩
        intro hcmp
        apply hnumeric epsilon K H
        apply hbounds
        simpa only [V.threshold] using hcmp
    background_transition := fun l sign j t ht matchAt => by
      change UniformBackgroundTransition W.family W.restrictedEvaluation l sign j t.budget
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
      have hsub : ∀ i, (W.family.test i).admittedRegion V.bounds.threshold sign j .fringe ⊆
          (rs.family.test i).admittedRegion B.threshold sign j .fringe := fun i =>
        PacketTest.admittedRegion_mono (W.ownerRegion_subset i sign j .fringe)
          (sub_le_sub_right (W.anchor_response i) _)
          (fun u h => by simpa only [V.threshold, W.path i] using h)
      let hdomains : ∀ i atom, atom ∈ formula.atoms →
          (W.family.test i).admittedRegion V.bounds.threshold sign j .fringe ⊆
            atom.domain (W.restrictedEvaluation i) :=
        fun i atom ha =>
          (restrictedBackgroundFormulaAtomDomains W i
            sign j l 0 old.truncation.terms.toList (old.evaluation i) (hsub i)
            (fun _ hz => hz.1) support) atom ha
      let evaluation : ∀ i, FormulaEvaluation (W.restrictedEvaluation i) formula
          ((W.family.test i).admittedRegion V.bounds.threshold sign j .fringe) := fun i =>
        restrictFormulaEvaluation W i formula
          (hsub i) (hdomains i) (old.evaluation i)
      let result : UniformBackgroundTransition W.family W.restrictedEvaluation l sign j t.budget
          V.bounds.threshold V.bounds.constant := {
        truncation := old.truncation
        cutoff_positive := old.cutoff_positive
        truncation_terms := old.truncation_terms
        evaluation := evaluation
        estimate := by
          intro i word hw z hz
          have h := old.estimate i word hw z (hsub i hz)
          rw [V.constant, narrowed_scale_eq W i sign j j z,
            restrictFormulaEvaluation_jet W i formula (hsub i) (hdomains i) (old.evaluation i)]
          exact h
        zero_child := by
          intro i h word hw z hz
          have hOld := old.zero_child i h word hw z (hsub i hz)
          have hraw : ((W.restrictedEvaluation i).backgroundRaw l sign (PacketLabel.child j 0 0)).jet word =
              ((rs.evaluation i).backgroundRaw l sign (PacketLabel.child j 0 0)).jet word := by
            simpa [PacketAtom.evaluation] using
              congrFun ((W.evaluationAgreement i).atom_jets
                (.backgroundRaw l sign (PacketLabel.child j 0 0))) word
          have hbg : ((W.restrictedEvaluation i).background sign ⟨j.val + 1, h⟩ l).jet word =
              ((rs.evaluation i).background sign ⟨j.val + 1, h⟩ l).jet word := by
            simpa [PacketAtom.evaluation] using
              congrFun ((W.evaluationAgreement i).atom_jets
                (.background sign ⟨j.val + 1, h⟩ l)) word
          simpa only [← hraw, ← hbg] using hOld
      }
      exact result
    background_label_transition := fun l sign j α t ht hα hreq => by
      change UniformBackgroundLabelTransition W.family W.restrictedEvaluation l sign j α t.budget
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
      have hsub : ∀ i, (W.family.test i).admittedRegion V.bounds.threshold sign j .fringe ⊆
          (rs.family.test i).admittedRegion B.threshold sign j .fringe := fun i =>
        PacketTest.admittedRegion_mono (W.ownerRegion_subset i sign j .fringe)
          (sub_le_sub_right (W.anchor_response i) _)
          (fun u h => by simpa only [V.threshold, W.path i] using h)
      let hdomains : ∀ i atom, atom ∈ formula.atoms →
          (W.family.test i).admittedRegion V.bounds.threshold sign j .fringe ⊆
            atom.domain (W.restrictedEvaluation i) :=
        fun i atom ha =>
          (restrictedBackgroundFormulaAtomDomains W i
            sign j l α old.truncation.terms.toList (old.evaluation i) (hsub i)
            (fun _ hz => hz.1) support) atom ha
      let evaluation : ∀ i, FormulaEvaluation (W.restrictedEvaluation i) formula
          ((W.family.test i).admittedRegion V.bounds.threshold sign j .fringe) := fun i =>
        restrictFormulaEvaluation W i formula
          (hsub i) (hdomains i) (old.evaluation i)
      let result : UniformBackgroundLabelTransition W.family W.restrictedEvaluation l sign j α t.budget
          V.bounds.threshold V.bounds.constant := {
        truncation := old.truncation
        truncation_terms := old.truncation_terms
        evaluation := evaluation
        estimate := by
          intro i word hw z hz
          have h := old.estimate i word hw z (hsub i hz)
          rw [V.constant, narrowed_scale_eq W i sign j j z,
            restrictFormulaEvaluation_jet W i formula (hsub i) (hdomains i) (old.evaluation i)]
          exact h
      }
      exact result
    differentiated_background_join := by
      intro i sign j hnext l word hw z hz hready
      have hzOld : z ∈ ((rs.family.test i).geometry.room sign j).collar := by
        exact W.collars i sign j hz
      have hreadyOld : B.toUniformPacketBounds.threshold.Ready (rs.family.test i).path z.re := by
        simpa only [V.threshold, W.path i] using hready
      have hbound := B.differentiated_background_join i sign j hnext l word hw z hzOld hreadyOld
      have hbg1 : ((W.restrictedEvaluation i).background sign j l).jet word z =
          ((rs.evaluation i).background sign j l).jet word z := by
        simpa [PacketAtom.evaluation] using
          congrFun (congrFun ((W.evaluationAgreement i).atom_jets (.background sign j l)) word) z
      have hbg2 : ((W.restrictedEvaluation i).background sign ⟨j.val + 1, hnext⟩ l).jet word z =
          ((rs.evaluation i).background sign ⟨j.val + 1, hnext⟩ l).jet word z := by
        simpa [PacketAtom.evaluation] using
          congrFun (congrFun
            ((W.evaluationAgreement i).atom_jets (.background sign ⟨j.val + 1, hnext⟩ l)) word) z
      rw [← hbg1, ← hbg2, ← V.constant, ← V.joinPrecision,
        (narrowedJoinCost_eq W i j z.re).symm] at hbound
      exact hbound
  }
  exact ⟨{
    bounds := D
    uniform := rfl
    losses := hnumeric
    joinWeight := rfl
    joinReserve := rfl
    transition_cuts := V.transition_cuts
    background_cuts := fun _ _ _ _ _ _ => rfl }⟩

end Hilbert16.InversePackets.DatumEstimates.ControlledResponse
