import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedZeroPrefixFamily
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryProducers.SectionBounds
import Hilbert16.OrdinaryProducers.SectionTransition
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Differentiated correction for removing negative children -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.OrdinaryProducers Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private def transitionTerm (t : TransitionRequest m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (a : ℝ) (x : ComplexSpace (n + k)) : ℂ :=
  Complex.exp (-(a : ℂ) * Complex.exp (v (.logarithm t.sign t.band t.band) x)) *
    v (.raw t.sign (PacketLabel.child t.band t.prefixValues a)) x

/-- The exponential factor for one transition child, on its owning band. -/
def transitionWeightJet {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (t : TransitionRequest m) (a : ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (bandMonomialEvaluation E t.sign t.band (Pi.single t.band a)).jet word z

/-- The weighted jet of a transition child uses only the actual independent
jets of that child and of the current owning logarithm. -/
def transitionChildJet {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (t : TransitionRequest m) (a : ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  ((wordSplits word).map fun (weightWord, childWord) =>
    transitionWeightJet E t a weightWord z *
      (E.raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet childWord z).sum

theorem transitionChildJet_zero_of_raw {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (t : TransitionRequest m) (a : ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hraw : ∀ w, w.Sublist word →
      (E.raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet w z = 0) :
    transitionChildJet E t a word z = 0 := by
  unfold transitionChildJet
  apply List.sum_eq_zero
  intro q hq
  obtain ⟨split, hsplit, rfl⟩ := List.mem_map.mp hq
  change transitionWeightJet E t a split.1 z *
    (E.raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet split.2 z = 0
  rw [hraw _ (wordSplits_sublist word split hsplit).2, mul_zero]

theorem transitionWeightValue {sign : Bool} {band : Fin m}
    (room : CurrentRoom C sign band) (a : ℝ) (x : ComplexSpace (n + k)) :
    room.monomialValue (Pi.single band a) x = Complex.exp (-(a : ℂ) * room.scaleValue band x) := by
  unfold CurrentRoom.monomialValue
  congr 1
  rw [Finset.sum_eq_single band]
  · rw [Pi.single_eq_same, neg_mul]
    rfl
  · intro c _ hc
    rw [Pi.single_eq_of_ne hc, Complex.ofReal_zero, zero_mul]
  · exact fun hb => (hb (Finset.mem_univ _)).elim

private theorem atomJet_of_representative {Q : PacketRequest m n k b}
    {T : PacketTest F n b Q} (E : PacketEvaluation C T) (c : PacketAtom C)
    (z : ℂ) (hz : z ∈ c.domain E)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U) (hx : T.input z ∈ U)
    (v : ComplexSpace (n + k) → ℂ)
    (hrepr : ∃ r : c.function.Representative,
      c.function.tag r = (c.evaluation E).lift ∧ U ⊆ c.function.domain r ∧
        EqOn v (c.function.value r) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) v U ∧
      ∀ w, complexIndependentJet w v (T.input z) = (c.evaluation E).jet w z := by
  obtain ⟨r, htag, hsub, heq⟩ := hrepr
  refine ⟨((c.function.smooth r).mono hsub).congr heq, fun w => ?_⟩
  have hevent : v =ᶠ[𝓝 (T.input z)] c.function.value r := by
    filter_upwards [hU.mem_nhds hx] with y hy using heq hy
  exact ((Hilbert16.Blueprint.complexIndependentJet_eventuallyEq hevent w).self_of_nhds).trans
    (evaluation_jet_at_representative (c.evaluation E) hz ⟨r, hsub hx, htag⟩ w).symm

private theorem transitionTerm_jet_eq {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (t : TransitionRequest m) (a : ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ (T.geometry.room t.sign t.band).domain)
    (hchild : z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues a))
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U) (hx : T.input z ∈ U)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (hreps : ∀ c ∈ (PacketFormula.transition t.sign t.band t.prefixValues [a]).atoms,
      ∃ r : c.function.Representative,
        c.function.tag r = (c.evaluation E).lift ∧ U ⊆ c.function.domain r ∧
          EqOn (v c) (c.function.value r) U) :
    complexIndependentJet word (transitionTerm t v a) (T.input z) =
      transitionChildJet E t a word z := by
  let logAtom : PacketAtom C := .logarithm t.sign t.band t.band
  let childAtom : PacketAtom C := .raw t.sign (PacketLabel.child t.band t.prefixValues a)
  obtain ⟨r, hrTag, hrDom, hrValue⟩ :=
    hreps logAtom ((mem_transition_atoms t.sign t.band t.prefixValues [a] _).2
      (Or.inr ⟨a, List.mem_singleton.mpr rfl, Or.inl rfl⟩))
  have hraw := atomJet_of_representative E childAtom z hchild U hU hx (v childAtom)
    (hreps childAtom ((mem_transition_atoms t.sign t.band t.prefixValues [a] _).2
      (Or.inr ⟨a, List.mem_singleton.mpr rfl, Or.inr rfl⟩)))
  let exponent : Space m := Pi.single t.band a
  obtain ⟨W, room, _, hzW, htag, hcover⟩ :=
    bandMonomial_local_coverage E t.sign t.band exponent z hz
  change CurrentRoom C t.sign t.band at room
  have hxroom : T.input z ∈ room.domain := hcover z ⟨hzW, hz⟩
  have htag' : logAtom.function.tag r =
      (C.logarithm t.sign t.band t.band).tag (room.logarithm t.band) := by
    exact hrTag.trans ((E.logarithm_lift t.sign t.band t.band).trans
      (htag.symm.trans (room.logarithm_lift _).symm))
  have hweight : EqOn
      (fun y => Complex.exp (-(a : ℂ) * Complex.exp (v logAtom y)))
      (room.monomialValue exponent) (U ∩ room.domain) := by
    intro y hy
    have h := logAtom.function.overlap r (room.logarithm t.band) htag'
      ⟨hrDom hy.1, (room.mem_domain y).mp hy.2 |>.1 t.band⟩
    change Complex.exp (-(a : ℂ) * Complex.exp (v logAtom y)) =
      room.monomialValue (Pi.single t.band a) y
    have heq : v logAtom y =
        (C.logarithm t.sign t.band t.band).value (room.logarithm t.band) y :=
      (hrValue hy.1).trans h
    rw [transitionWeightValue room, heq]
    rfl
  have hpoly := complexIndependentJet_mul_all_explicit word
    (room.monomialValue exponent) (v childAtom) (U ∩ room.domain)
    (hU.inter room.domain_open)
    (smooth_jets_differentiable _ _ (hU.inter room.domain_open)
      ((room.monomial_smooth exponent).mono inter_subset_right))
    (smooth_jets_differentiable _ _ (hU.inter room.domain_open) (hraw.1.mono inter_subset_left))
    (T.input z) ⟨hx, hxroom⟩
  have heq : EqOn (transitionTerm t v a)
      (fun y => room.monomialValue exponent y * v childAtom y) (U ∩ room.domain) :=
    fun y hy => congrArg (fun w => w * v childAtom y) (hweight hy)
  rw [complexIndependentJet_eqOn word (hU.inter room.domain_open) heq ⟨hx, hxroom⟩, hpoly]
  have hjet w : complexIndependentJet w (room.monomialValue exponent) (T.input z) =
      transitionWeightJet E t a w z :=
    (evaluation_jet_at_representative (bandMonomialEvaluation E t.sign t.band exponent) hz
      ⟨room, hxroom, htag⟩ w).symm
  simp only [transitionChildJet, hjet, hraw.2]
  rfl

private theorem transition_eq_remainder (t : TransitionRequest m) (terms : Finset ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) :
    (PacketFormula.transition t.sign t.band t.prefixValues terms.toList).eval v =
      fun x => v (.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩) x -
        ∑ a ∈ terms, transitionTerm t v a x := by
  funext x
  rw [transition_eval_eq, Finset.sum_map_toList]
  rfl

private theorem transition_atoms_subset (t : TransitionRequest m) {s terms : Finset ℝ}
    (h : s ⊆ terms) {c : PacketAtom C}
    (hc : c ∈ (PacketFormula.transition t.sign t.band t.prefixValues s.toList).atoms) :
    c ∈ (PacketFormula.transition t.sign t.band t.prefixValues terms.toList).atoms := by
  rw [mem_transition_atoms] at hc ⊢
  rcases hc with hc | ⟨a, ha, hc⟩
  · exact Or.inl hc
  · exact Or.inr ⟨a, Finset.mem_toList.mpr (h (Finset.mem_toList.mp ha)), hc⟩

/-- The deleted contribution consists of the actual weighted child jets in a
common representative of the original transition. Source: 04-calculus.tex:46–77,101–109,513–534. -/
def NegativeTransitionCorrectionBound {Q : PacketRequest m n k b}
    (P : PlannedPacketRequest C Q) {ι : Type}
    {A : ControlledPacketTests F b P.working ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (O : PacketResponse A E)
    (H : RateThreshold m) (K : ℝ) : Prop :=
  ∀ i t (ht : t ∈ P.working.transitions), t.prefixValues = 0 →
    ∀ word ∈ P.working.derivatives, ∀ z,
      z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe →
      (O.family.test i).workingAnchor ≤ z.re → H.Ready (O.family.test i).path z.re →
      O.bounds.threshold.Ready (O.family.test i).path z.re →
      ∀ (U : Set (ComplexSpace (n + k)))
        (v : PacketAtom C → ComplexSpace (n + k) → ℂ),
        IsOpen U → (O.family.test i).input z ∈ U →
        (∀ c ∈ (PacketFormula.transition t.sign t.band t.prefixValues
          (P.truncation t ht).terms.toList).atoms, ∃ r : c.function.Representative,
          c.function.tag r = (c.evaluation (O.evaluation i)).lift ∧
          U ⊆ c.function.domain r ∧ EqOn (v c) (c.function.value r) U) →
        ∑ a ∈ (P.truncation t ht).terms.filter (· < 0),
            ‖complexIndependentJet word (transitionTerm t v a) ((O.family.test i).input z)‖ ≤
          K * Real.exp
            (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re)

/-- The original plan provides the domain for each deleted summand. A bound
on their actual weighted jets therefore controls the correction in every
choice of local transition representatives. -/
theorem negativeCorrection_of_transitionChildJets {Q : PacketRequest m n k b}
    (P : PlannedPacketRequest C Q) {ι : Type}
    {A : ControlledPacketTests F b P.working ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (O : PacketResponse A E)
    (H : RateThreshold m) (K : ℝ)
    (bound : ∀ i t (ht : t ∈ P.working.transitions), t.prefixValues = 0 →
      ∀ word ∈ P.working.derivatives, ∀ z,
        z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe →
        (O.family.test i).workingAnchor ≤ z.re → H.Ready (O.family.test i).path z.re →
        ∑ a ∈ (P.truncation t ht).terms.filter (· < 0),
            ‖transitionChildJet (O.evaluation i) t a word z‖ ≤ K * Real.exp
          (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    NegativeTransitionCorrectionBound P O H K := by
  intro i t ht hzero word hword z hz hanchor hready baseReady U v hU hx hreps
  convert bound i t ht hzero word hword z hz hanchor hready using 1
  apply Finset.sum_congr rfl
  intro a ha
  have hterm := (Finset.mem_filter.mp ha).1
  let child : PacketDomainUse m :=
    ⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩
  have hdom : z ∈ (O.evaluation i).domain t.sign (PacketLabel.child t.band t.prefixValues a) :=
    (O.bounds.coverage i z ⟨(sub_le_self _ P.working.backstep_nonnegative).trans hanchor,
      baseReady⟩).1 _ _ (Or.inr ⟨child, P.child_use t ht a hterm, rfl, rfl, rfl,
        Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩)
  rw [transitionTerm_jet_eq (O.evaluation i) t a word z hz.1 hdom U hU hx v]
  intro c hc
  apply hreps c
  rw [mem_transition_atoms] at hc ⊢
  rcases hc with hc | ⟨x, hxmem, hc⟩
  · exact Or.inl hc
  · have hxa : x = a := List.mem_singleton.mp hxmem
    exact Or.inr ⟨x, Finset.mem_toList.mpr (hxa.symm ▸ hterm), hc⟩

private theorem filtered_transition_jet (t : TransitionRequest m) (terms : Finset ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hsm : ∀ c ∈ (PacketFormula.transition t.sign t.band t.prefixValues terms.toList).atoms,
      ContDiffOn ℝ (⊤ : ℕ∞) (v c) U)
    (word : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) (hx : x ∈ U) :
    complexIndependentJet word
        ((PacketFormula.transition t.sign t.band t.prefixValues
          (terms.filter (0 ≤ ·)).toList).eval v) x =
      complexIndependentJet word
        ((PacketFormula.transition t.sign t.band t.prefixValues terms.toList).eval v) x +
      ∑ a ∈ terms.filter (· < 0), complexIndependentJet word (transitionTerm t v a) x := by
  let parent := v (.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩)
  have hparent := smooth_jets_differentiable parent U hU <|
    hsm (.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩)
      ((mem_transition_atoms t.sign t.band t.prefixValues terms.toList _).2 (Or.inl rfl))
  have hterms : ∀ a ∈ terms, ∀ word x, x ∈ U →
      DifferentiableAt ℝ (complexIndependentJet word (transitionTerm t v a)) x := by
    intro a ha
    have hlog := hsm (.logarithm t.sign t.band t.band)
      ((mem_transition_atoms t.sign t.band t.prefixValues terms.toList _).2
        (Or.inr ⟨a, Finset.mem_toList.mpr ha, Or.inl rfl⟩))
    have hchild := hsm (.raw t.sign (PacketLabel.child t.band t.prefixValues a))
      ((mem_transition_atoms t.sign t.band t.prefixValues terms.toList _).2
        (Or.inr ⟨a, Finset.mem_toList.mpr ha, Or.inr rfl⟩))
    apply smooth_jets_differentiable (transitionTerm t v a) U hU
    unfold transitionTerm
    refine ContDiffOn.mul ?_ hchild
    have hweighted : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => -(a : ℂ) • Complex.exp (v (.logarithm t.sign t.band t.band) y)) U :=
      hlog.cexp.const_smul _
    exact ContDiffOn.cexp (by simpa only [smul_eq_mul] using hweighted)
  rw [transition_eq_remainder, transition_eq_remainder,
    remainder_jet_expand parent _ _ word U hU hparent
      (fun a ha => hterms a (Finset.mem_filter.mp ha).1) x hx,
    remainder_jet_expand parent terms _ word U hU hparent hterms x hx]
  have hpartition := Finset.sum_filter_add_sum_filter_not terms (fun a : ℝ => 0 ≤ a)
    (fun a => complexIndependentJet word (transitionTerm t v a) x)
  simp only [not_le] at hpartition
  rw [← hpartition]
  abel

/-- Cleaned evaluations and their jet estimates on the original planned
response, given the differentiated bounds on its removed children.
Source: 04-calculus.tex:513–537. -/
def cleanedZeroPrefixFamily_of_negative_correction {Q : PacketRequest m n k b}
    (P : PlannedPacketRequest C Q) {ι : Type}
    {A : ControlledPacketTests F b P.working ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (O : PacketResponse A E)
    (cuts : PlannedCuts P O) (H : RateThreshold m) (K : ℝ) (hK : 0 ≤ K)
    (hexpr : ∀ e ∈ H.comparisons, ∃ t ∈ O.family.threshold.comparisons, e.1 = t.1)
    (hcorrection : NegativeTransitionCorrectionBound P O H K) :
    CleanedZeroPrefixFamily P O.family O.evaluation := by
  classical
  let H' : RateThreshold m := ⟨O.bounds.threshold.comparisons ++ H.comparisons⟩
  let old i t ht : FormulaEvaluation (O.evaluation i)
      (PacketFormula.transition t.sign t.band t.prefixValues (P.truncation t ht).terms.toList)
      ((O.family.test i).admittedRegion H' t.sign t.band .fringe) := by
    let o := ((O.bounds.transition t ht).evaluation i).restrict
      (D' := (O.family.test i).admittedRegion H' t.sign t.band .fringe)
      (fun z hz => ⟨hz.1, hz.2.1, fun e he => hz.2.2 e (List.mem_append_left _ he)⟩)
    have hformula : PacketFormula.transition (C := C) t.sign t.band t.prefixValues
        (O.bounds.transition t ht).truncation.terms.toList =
        PacketFormula.transition t.sign t.band t.prefixValues
          (P.truncation t ht).terms.toList := by rw [cuts.1 t ht]
    exact ⟨hformula ▸ o.atom_domains, o.jet, hformula ▸ o.local_formula⟩
  let eval i t ht (hzero : t.prefixValues = 0) :
      FormulaEvaluation (O.evaluation i) (cleanedTransitionFormula C t (P.truncation t ht).terms)
        ((O.family.test i).admittedRegion H' t.sign t.band .fringe) := by
    classical
    have hformula : PacketFormula.transition (C := C) t.sign t.band t.prefixValues
        ((P.truncation t ht).terms.filter (0 ≤ ·)).toList =
        cleanedTransitionFormula C t (P.truncation t ht).terms := by
      exact congrArg (fun α => PacketFormula.transition t.sign t.band α
        ((P.truncation t ht).terms.filter (0 ≤ ·)).toList) hzero
    let loc (z : ℂ) (hz : z ∈ ((O.family.test i).admittedRegion H' t.sign t.band .fringe)) :=
      (old i t ht).local_formula z hz
    let vals (z : ℂ) (hz : z ∈ ((O.family.test i).admittedRegion H' t.sign t.band .fringe)) :=
      (loc z hz).choose_spec.choose
    refine {
      atom_domains := hformula ▸ fun c hc =>
        (old i t ht).atom_domains c (transition_atoms_subset t (Finset.filter_subset _ _) hc)
      jet := fun word z => if hz : z ∈ ((O.family.test i).admittedRegion H' t.sign t.band .fringe) then
        complexIndependentJet word ((cleanedTransitionFormula C t (P.truncation t ht).terms).eval
          (vals z hz)) ((O.family.test i).input z) else 0
      local_formula := ?_ }
    intro z hz
    have hl := (loc z hz).choose_spec.choose_spec
    refine ⟨(loc z hz).choose, vals z hz, hl.1, hl.2.1, ?_, ?_,
      fun word => dite_eq_left hz⟩
    · intro c hc
      rw [← hformula] at hc
      exact hl.2.2.1 c (transition_atoms_subset t (Finset.filter_subset _ _) hc)
    · intro y _
      rw [← hformula]
      exact transition_regular t.sign t.band t.prefixValues _ _ y
  refine {
    constant := O.bounds.constant + K
    constant_positive := add_pos_of_pos_of_nonneg O.bounds.constant_positive hK
    threshold := H'
    threshold_expressions := ?_
    transition := eval
    estimate := ?_ }
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact O.bounds.threshold_expressions e he
    · exact hexpr e he
  · intro i t ht hzero word hword z hz hanchor hready
    have h₁ : O.bounds.threshold.Ready (O.family.test i).path z.re :=
      fun e he => hready e (List.mem_append_left _ he)
    have h₂ : H.Ready (O.family.test i).path z.re :=
      fun e he => hready e (List.mem_append_right _ he)
    have active : z ∈ (O.family.test i).admittedRegion H' t.sign t.band .fringe :=
      ⟨hz, (sub_le_self _ P.working.backstep_nonnegative).trans hanchor, hready⟩
    let loc := (old i t ht).local_formula z active
    let U := loc.choose
    let v := loc.choose_spec.choose
    have hl := loc.choose_spec.choose_spec
    have hsm : ∀ c ∈ (PacketFormula.transition t.sign t.band t.prefixValues
        (P.truncation t ht).terms.toList).atoms, ContDiffOn ℝ (⊤ : ℕ∞) (v c) U := by
      intro c hc
      obtain ⟨r, _, hsub, heq⟩ := hl.2.2.1 c hc
      exact ((c.function.smooth r).mono hsub).congr heq
    have hjet : (eval i t ht hzero).jet word z = (old i t ht).jet word z +
        ∑ a ∈ (P.truncation t ht).terms.filter (· < 0),
          complexIndependentJet word (transitionTerm t v a) ((O.family.test i).input z) := by
      change (if _h : z ∈ ((O.family.test i).admittedRegion H' t.sign t.band .fringe) then
        complexIndependentJet word
          ((cleanedTransitionFormula C t (P.truncation t ht).terms).eval v)
          ((O.family.test i).input z) else 0) = _
      rw [dite_eq_left active, hl.2.2.2.2 word]
      have h := filtered_transition_jet t (P.truncation t ht).terms v U hl.1 hsm word
        ((O.family.test i).input z) hl.2.1
      have hformula : cleanedTransitionFormula C t (P.truncation t ht).terms =
          PacketFormula.transition t.sign t.band t.prefixValues
            ((P.truncation t ht).terms.filter (0 ≤ ·)).toList :=
        congrArg (fun α => PacketFormula.transition t.sign t.band α
          ((P.truncation t ht).terms.filter (0 ≤ ·)).toList) hzero.symm
      rw [hformula]
      exact h
    rw [hjet]
    have hcor := (norm_sum_le _ _).trans
      (hcorrection i t ht hzero word hword z hz hanchor h₂ h₁ U v hl.1 hl.2.1 hl.2.2.1)
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add ((O.bounds.transition t ht).estimate i word hword z ⟨hz, active.2.1, h₁⟩) hcor

#print axioms negativeCorrection_of_transitionChildJets
#print axioms cleanedZeroPrefixFamily_of_negative_correction

end Hilbert16.InversePackets.DatumEstimates
