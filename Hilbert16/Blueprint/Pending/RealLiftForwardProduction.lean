import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RealLiftFormulaDomains
import Hilbert16.Blueprint.Pending.RealLiftFormulaLocal
import Hilbert16.Blueprint.RealLiftAnchorCopies
import Hilbert16.Blueprint.RealLiftAvailabilityCopies
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftDifferentiatedCopies
import Hilbert16.Blueprint.RealLiftFiniteBoundsCopies
import Hilbert16.Blueprint.RealLiftGrowthCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.RealLiftSourceCopies
import Hilbert16.Blueprint.Systems
/-! # Selected forward anchor production under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

section RealLiftForwardTransport

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
variable {C : PacketCore Tag F n b} {L : Space (n + k) → Tag}
variable {hL : Set.EqOn L C.realLift C.realDomain}

private theorem reselect_sum (fs : List (PacketFormula C)) :
    (PacketFormula.sum fs).reselectRealLift C L hL =
      PacketFormula.sum (fs.map fun f => f.reselectRealLift C L hL) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    unfold PacketFormula.sum
    rw [List.foldr_cons, List.map_cons, List.foldr_cons]
    simp only [PacketFormula.reselectRealLift]
    congr 1

private theorem reselect_ofFn {n : ℕ} (g : Fin n → PacketFormula C) :
    (PacketFormula.sum (List.ofFn g)).reselectRealLift C L hL =
      PacketFormula.sum (List.ofFn fun i => (g i).reselectRealLift C L hL) := by
  rw [reselect_sum, ← List.ofFn_comp']

private theorem reselect_sub (f g : PacketFormula C) :
    (f.sub g).reselectRealLift C L hL =
      (f.reselectRealLift C L hL).sub (g.reselectRealLift C L hL) := by
  rfl

private theorem reselect_mapped_sum (terms : List ℝ) (f : ℝ → PacketFormula C) :
    (PacketFormula.sum (terms.map f)).reselectRealLift C L hL =
      PacketFormula.sum (terms.map fun a => (f a).reselectRealLift C L hL) := by
  rw [reselect_sum, List.map_map]
  rfl

private theorem normalization_reselect (sign : Bool) (j : Fin m) (ν : Space m) :
    (PacketFormula.normalization (C := C) sign j ν).reselectRealLift C L hL =
      PacketFormula.normalization (C := C.reselectRealLift L hL) sign j ν := by
  simp only [PacketFormula.normalization, PacketFormula.reselectRealLift]
  rw [reselect_ofFn]
  simp only [PacketFormula.reselectRealLift, PacketAtom.reselectRealLift]

private theorem transition_reselect (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    (PacketFormula.transition (C := C) sign j α terms).reselectRealLift C L hL =
      PacketFormula.transition (C := C.reselectRealLift L hL) sign j α terms := by
  simp only [PacketFormula.transition]
  rw [reselect_sub, reselect_mapped_sum]
  rfl

private theorem backgroundTransition_reselect (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : List ℝ) :
    (PacketFormula.backgroundTransition (C := C) l sign j terms).reselectRealLift C L hL =
      PacketFormula.backgroundTransition (C := C.reselectRealLift L hL) l sign j terms := by
  simp only [PacketFormula.backgroundTransition]
  rw [reselect_sub, reselect_mapped_sum]
  rfl

private theorem backgroundLabelTransition_reselect (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    (PacketFormula.backgroundLabelTransition (C := C) l sign j α terms).reselectRealLift C L hL =
      PacketFormula.backgroundLabelTransition (C := C.reselectRealLift L hL) l sign j α terms := by
  simp only [PacketFormula.backgroundLabelTransition]
  rw [reselect_sub, reselect_mapped_sum]
  rfl

private theorem atom_toOriginal_reselect (a : PacketAtom C) :
    (a.reselectRealLift C L hL).toOriginalRealLift C L hL = a := by
  cases a <;> rfl

private theorem domain_reselect {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (a : PacketAtom C) :
    (a.reselectRealLift C L hL).domain (E.reselectRealLift C L hL) = a.domain E := by
  cases a <;> rfl

private theorem domain_toOriginal {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (a : PacketAtom (C.reselectRealLift L hL)) :
    a.domain (E.reselectRealLift C L hL) = (a.toOriginalRealLift C L hL).domain E := by
  cases a <;> rfl

private theorem jet_toOriginal {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (a : PacketAtom (C.reselectRealLift L hL)) :
    (a.evaluation (E.reselectRealLift C L hL)).jet =
      ((a.toOriginalRealLift C L hL).evaluation E).jet := by
  cases a <;> rfl

private theorem atoms_reselect (f : PacketFormula C) :
    (f.reselectRealLift C L hL).atoms =
      f.atoms.map (PacketAtom.reselectRealLift C L hL) := by
  induction f with
  | constant _ => rfl
  | coordinate _ => rfl
  | atom _ => rfl
  | add f g ihf ihg =>
    simp only [PacketFormula.atoms, PacketFormula.reselectRealLift, ihf, ihg, List.map_append]
  | mul f g ihf ihg =>
    simp only [PacketFormula.atoms, PacketFormula.reselectRealLift, ihf, ihg, List.map_append]
  | inv f ih => simp only [PacketFormula.atoms, PacketFormula.reselectRealLift, ih]
  | exp f ih => simp only [PacketFormula.atoms, PacketFormula.reselectRealLift, ih]
  | differentiate _ f ih => simp only [PacketFormula.atoms, PacketFormula.reselectRealLift, ih]

private theorem eval_reselect (f : PacketFormula C)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) :
    (f.reselectRealLift C L hL).eval (fun a => v (a.toOriginalRealLift C L hL)) = f.eval v := by
  induction f with
  | constant _ => rfl
  | coordinate _ => rfl
  | atom a =>
    funext x
    simp only [PacketFormula.eval, PacketFormula.reselectRealLift, atom_toOriginal_reselect]
  | add f g ihf ihg =>
    funext x
    simp only [PacketFormula.eval, PacketFormula.reselectRealLift, ihf, ihg]
  | mul f g ihf ihg =>
    funext x
    simp only [PacketFormula.eval, PacketFormula.reselectRealLift, ihf, ihg]
  | inv f ih =>
    funext x
    simp only [PacketFormula.eval, PacketFormula.reselectRealLift, ih]
  | exp f ih =>
    funext x
    simp only [PacketFormula.eval, PacketFormula.reselectRealLift, ih]
  | differentiate _ f ih =>
    funext x
    simp only [PacketFormula.eval, PacketFormula.reselectRealLift]
    rw [ih]

private theorem regular_reselect (f : PacketFormula C)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (f.reselectRealLift C L hL).RegularAt (fun a => v (a.toOriginalRealLift C L hL)) x ↔
      f.RegularAt v x := by
  induction f with
  | constant _ => simp only [PacketFormula.RegularAt, PacketFormula.reselectRealLift]
  | coordinate _ => simp only [PacketFormula.RegularAt, PacketFormula.reselectRealLift]
  | atom _ => simp only [PacketFormula.RegularAt, PacketFormula.reselectRealLift]
  | add f g ihf ihg =>
    simp only [PacketFormula.RegularAt, PacketFormula.reselectRealLift, ihf, ihg]
  | mul f g ihf ihg =>
    simp only [PacketFormula.RegularAt, PacketFormula.reselectRealLift, ihf, ihg]
  | inv f ih =>
    simp only [PacketFormula.RegularAt, PacketFormula.reselectRealLift, ih, eval_reselect]
  | exp f ih => simp only [PacketFormula.RegularAt, PacketFormula.reselectRealLift, ih]
  | differentiate _ f ih =>
    simp only [PacketFormula.RegularAt, PacketFormula.reselectRealLift, ih]

private theorem reuseRep {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} (a : PacketAtom C) {W : Set (ComplexSpace (n + k))}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (r : a.function.Representative)
    (htag : a.function.tag r = (a.evaluation E).lift) (hdom : W ⊆ a.function.domain r)
    (hv : Set.EqOn (v a) (a.function.value r) W) :
    ∃ r' : (a.reselectRealLift C L hL).function.Representative,
      (a.reselectRealLift C L hL).function.tag r' =
        ((a.reselectRealLift C L hL).evaluation (E.reselectRealLift C L hL)).lift ∧
        W ⊆ (a.reselectRealLift C L hL).function.domain r' ∧
        Set.EqOn (v ((a.reselectRealLift C L hL).toOriginalRealLift C L hL))
          ((a.reselectRealLift C L hL).function.value r') W := by
  cases a <;> exact ⟨r, htag, hdom, hv⟩

private def formulaReselect {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {f : PacketFormula C} {D : Set ℂ} (V : FormulaEvaluation E f D) :
    FormulaEvaluation (E.reselectRealLift C L hL) (f.reselectRealLift C L hL) D where
  atom_domains := by
    intro a ha
    rw [atoms_reselect, List.mem_map] at ha
    rcases ha with ⟨a0, ha0, rfl⟩
    simpa [domain_reselect E a0] using V.atom_domains a0 ha0
  jet := V.jet
  local_formula := by
    intro z hz
    rcases V.local_formula z hz with ⟨W, v, hW, hzW, hrep, hreg, hjet⟩
    refine ⟨W, fun a => v (a.toOriginalRealLift C L hL), hW, hzW, ?_, ?_, ?_⟩
    · intro a ha
      rw [atoms_reselect, List.mem_map] at ha
      rcases ha with ⟨a0, ha0, rfl⟩
      rcases hrep a0 ha0 with ⟨r, htag, hdom, hv⟩
      exact reuseRep a0 v r htag hdom hv
    · intro x hx
      exact (regular_reselect f v x).2 (hreg x hx)
    · intro word
      rw [eval_reselect]
      exact hjet word

private theorem region_reselect {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) {j : Fin m} (s : SourceMechanism C j) :
    (s.reselectRealLift C L hL).region (E.reselectRealLift C L hL) sign = s.region E sign := by
  cases s <;> rfl

private theorem baseline_reselect {R : PacketRequest m n k b}
    (sign : Bool) (T : PacketTest F n b R) {j : Fin m} (s : SourceMechanism C j) :
    (s.reselectRealLift C L hL).baseline sign T = s.baseline sign T := by
  cases s with
  | cutoff _ _ _ _ _ cosineNode _ =>
    cases cosineNode with
    | none => rfl
    | some _ => rfl
  | join _ _ => rfl

private theorem joinIndex_reselect {j : Fin m} (s : SourceMechanism C j) :
    (s.reselectRealLift C L hL).joinIndex = s.joinIndex := by
  cases s <;> rfl

private theorem mechanism_roundtrip {j : Fin m} (s : SourceMechanism C j) :
    (s.reselectRealLift C L hL).toOriginalRealLift C L hL = s := by
  cases s <;> rfl

private theorem requested_toOriginal_iff (R : PacketRequest m n k b) (sign : Bool) (j : Fin m)
    (a : PacketAtom (C.reselectRealLift L hL)) :
    RequestedSourceObject R sign j (a.toOriginalRealLift C L hL) ↔ RequestedSourceObject R sign j a := by
  cases a <;> simp [PacketAtom.toOriginalRealLift, RequestedSourceObject]

private def sourceReselect {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) : PacketSource (E.reselectRealLift C L hL) sign j H where
  mechanism := S.mechanism.reselectRealLift C L hL
  value := S.value
  support := by
    rw [region_reselect E sign S.mechanism]
    exact S.support
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := fun z hz hready hv => by
    rw [baseline_reselect sign T S.mechanism]
    exact S.cost_comparison z hz hready hv
  cost_positive := S.cost_positive
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := S.estimate

/-- Copy the source decomposition when only the choice of real lift changes.
Formal detail (no source line, bookkeeping). -/
private def decompReselect {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {a : PacketAtom (C.reselectRealLift L hL)}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m}
    (S : SourceDecomposition E sign j (a.toOriginalRealLift C L hL) word direction H) :
    SourceDecomposition (E.reselectRealLift C L hL) sign j a word direction H where
  count := S.count
  source := fun q => sourceReselect (S.source q)
  atom_domain := by cases a <;> exact S.atom_domain
  exact_sum := by
    intro z hz
    have hz' : z ∈ T.sourceRegion H sign j (a.toOriginalRealLift C L hL) := by
      cases a <;> exact hz
    have hV : ∀ q, (sourceReselect (L := L) (hL := hL) (S.source q)).value =
        (S.source q).value := fun _ => rfl
    cases direction <;>
      simpa [liftedDefect, jet_toOriginal E a, hV] using S.exact_sum z hz'
  root_count := S.root_count

/-- Transfer all estimates along the identification of evaluations after reselecting the
real lift.
Formal detail (no source line, bookkeeping). -/
private def uniformReselect {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) :
    UniformPacketBounds A (fun i => (E i).reselectRealLift C L hL) where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  coverage := B.coverage
  comparisons_diverge := B.comparisons_diverge
  raw_growth := B.raw_growth
  side_growth := B.side_growth
  background_raw_growth := B.background_raw_growth
  background_raw_side := B.background_raw_side
  background_jets := B.background_jets
  safe_columns := fun i a ha hready => (B.safe_columns i a ha hready).imp
    (fun _ hu => ⟨hu.1, hu.2.reselectRealLift C L hL⟩)
  transition := fun t ht =>
    { truncation := (B.transition t ht).truncation
      truncation_terms := (B.transition t ht).truncation_terms
      evaluation := fun i =>
        (formulaReselect ((B.transition t ht).evaluation i)).withFormula
          (transition_reselect t.sign t.band t.prefixValues
            (B.transition t ht).truncation.terms.toList)
      estimate := (B.transition t ht).estimate }
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := B.background_join
  background_fringe := B.background_fringe
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := fun i sign j a ha word hw direction =>
    decompReselect (B.sources i sign j (a.toOriginalRealLift C L hL)
      ((requested_toOriginal_iff R sign j a).mpr ha) word hw direction)
  source_count := fun i sign j a ha word hw direction =>
    B.source_count i sign j (a.toOriginalRealLift C L hL)
      ((requested_toOriginal_iff R sign j a).mpr ha) word hw direction
  source_precision := fun i sign j a ha word hw direction q =>
    B.source_precision i sign j (a.toOriginalRealLift C L hL)
      ((requested_toOriginal_iff R sign j a).mpr ha) word hw direction q
  source_prefactor := fun i sign j a ha word hw direction q =>
    B.source_prefactor i sign j (a.toOriginalRealLift C L hL)
      ((requested_toOriginal_iff R sign j a).mpr ha) word hw direction q
  source_cost_lower := fun i sign j a ha word hw direction q =>
    B.source_cost_lower i sign j (a.toOriginalRealLift C L hL)
      ((requested_toOriginal_iff R sign j a).mpr ha) word hw direction q

private def sourceIndexToOriginal {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E)
    (s : PacketSourceIndex (uniformReselect (L := L) (hL := hL) B)) :
    PacketSourceIndex B where
  member := s.member
  sign := s.sign
  band := s.band
  atom := s.atom.toOriginalRealLift C L hL
  requested := (requested_toOriginal_iff R s.sign s.band s.atom).mpr s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

private theorem joinIndex_toOriginal {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E)
    (s : PacketSourceIndex (uniformReselect (L := L) (hL := hL) B)) :
    s.term.mechanism.joinIndex =
      (sourceIndexToOriginal (L := L) (hL := hL) B s).term.mechanism.joinIndex := by
  dsimp only [PacketSourceIndex.term, sourceIndexToOriginal, uniformReselect, decompReselect,
    sourceReselect]
  exact joinIndex_reselect _

private def differentiatedReselect {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) :
    DifferentiatedPacketBounds A (fun i => (E i).reselectRealLift C L hL) :=
  DifferentiatedPacketBounds.reselectRealLift C L hL B

end RealLiftForwardTransport

/-- Apply the old producer to the inverse-mapped target; map its SAME family,
bounds, controls and histories, retaining every selected rate/growth constant.
Source: 03-separation.tex:78–112,1211–1287,1335–1374;
02-flags.tex:366–407,581–727; 04-calculus.tex:34–77,210–241,704–794. -/
theorem uniformForwardAnchor_reselect_produce {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (V : PacketAvailability C plan) (U : UniformForwardAnchorProduction C plan V)
    (R : PacketRequest m n k b)
    (T : PacketTargets (C.reselectRealLift L hL) (plan R).working) :
    ∃ I : IndependentAnchorTests T (plan R).comparisons,
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤ U.rateConstant * (I.family.test q).path.rate i u) ∧
      (∀ Q : PacketRequest m n k b, Q.GrowthExtension R →
        PacketLabelGrowth I.family I.evaluation Q (U.growthBound Q)) ∧
      ∃ history : ℕ → V.History, ∀ q,
        (V.state (history q)).request = (plan R).working ∧
        HEq ((V.state (history q)).family.test ()) (I.family.test q) ∧
        ((V.state (history q)).evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ Q : PacketRequest m n k b, Q.GrowthExtension R →
          PacketLabelGrowth (V.state (history q)).family
            (fun i => ((V.state (history q)).evaluation i).reselectRealLift C L hL) Q
            (U.growthBound Q) := by
  -- The inverse target is an original target with the same points and lifts.
  -- `U.produce` supplies one family there; reselection copies that family,
  -- its bounds, its geometry and its nominal growth certificates.
  obtain ⟨I₀, hBounds, hGeom, hThresholds, hRate, hGrowth, history, hhist⟩ :=
    U.produce R (T.toOriginalRealLift C L hL)
  rcases hBounds with ⟨B⟩
  rcases hGeom with ⟨G⟩
  let J := I₀.reselectRealLift C L hL
  refine ⟨{
    subsequence := J.subsequence
    strictMono := J.strictMono
    family := J.family
    evaluation := J.evaluation
    comparisons := J.comparisons
    coverage := J.coverage
    anchor_input := J.anchor_input
    anchor_room := J.anchor_room
    anchor_lift := J.anchor_lift
    anchors_far := J.anchors_far
    threshold_clockFree := J.threshold_clockFree
  }, ⟨differentiatedReselect B⟩, ⟨{
    start := G.start
    path_bound := G.path_bound
    polylogPower := G.polylogPower
    polylog_bound := G.polylog_bound
    bufferPower := G.bufferPower
    buffer_bound := G.buffer_bound
    sideWeight := G.sideWeight
    side_weight_bound := G.side_weight_bound
    epsilon := G.epsilon
    epsilon_positive := G.epsilon_positive
    epsilon_fixed := G.epsilon_fixed
  }⟩, hThresholds, hRate, ?_, history, ?_⟩
  · intro Q hQ
    exact (hGrowth Q hQ).reselectRealLift C L hL
  · intro q
    rcases hhist q with ⟨hreq, htest, hlift, hgrow⟩
    refine ⟨hreq, htest, hlift, ?_⟩
    intro Q hQ
    exact (hgrow Q hQ).reselectRealLift C L hL

end Hilbert16.Blueprint
