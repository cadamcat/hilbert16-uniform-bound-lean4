import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.HeldPreparationLists
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
/-! # The complete original scalar packet as a later tail -/

noncomputable section

namespace Hilbert16.InversePackets

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The only label at prefix depth zero. -/
private def depthZeroRoot (m : ℕ) : PacketLabel m := ⟨0, 0⟩

/-- Add both depth-zero root labels. Cuts, joins, words and domain uses stay. -/
private def enlargeFullPacketRequest {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    labels := R.labels ∪ {(true, depthZeroRoot m)} ∪ {(false, depthZeroRoot m)} }

/-- The actual request used to retain both full-tail roots. Only labels change.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–158. -/
def canonicalFullPacketTailRequest {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  enlargeFullPacketRequest R

private theorem request_refines_trans {m n k : ℕ} {b : Space n}
    {R S T : PacketRequest m n k b} (hRS : R.Refines S) (hST : S.Refines T) :
    R.Refines T := by
  rcases hRS with ⟨hlabelsRS, hjoinsRS, hderivativesRS, husesRS, hweightRS,
    hepsilonRS, htransitionsRS, hnormalizationsRS, hjetRS, htaylorRS, hbackstepRS,
    hsmallerRS, hlargerRS, hreqRS⟩
  rcases hST with ⟨hlabelsST, hjoinsST, hderivativesST, husesST, hweightST,
    hepsilonST, htransitionsST, hnormalizationsST, hjetST, htaylorST, hbackstepST,
    hsmallerST, hlargerST, hreqST⟩
  exact ⟨hlabelsRS.trans hlabelsST, hjoinsRS.trans hjoinsST,
    hderivativesRS.trans hderivativesST,
    fun u hu => husesST u (husesRS u hu),
    le_trans hweightRS hweightST,
    fun j => le_trans (hepsilonST j) (hepsilonRS j),
    fun t ht => htransitionsST t (htransitionsRS t ht),
    hnormalizationsRS.trans hnormalizationsST,
    le_trans hjetRS hjetST, le_trans htaylorRS htaylorST,
    le_trans hbackstepRS hbackstepST,
    hsmallerST.trans hsmallerRS, hlargerST.trans hlargerRS,
    fun U h => hreqST U (hreqRS U h)⟩

private theorem request_refines_enlarged {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) :
    R.Refines (enlargeFullPacketRequest R) := by
  refine ⟨?_, subset_rfl, subset_rfl, (fun _ h => h), le_rfl, (fun _ => le_rfl),
    (fun _ ht => ht), subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl,
    (fun _ h => h)⟩
  · intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)

private theorem depthZeroRoot_mem_enlarged {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) (sign : Bool) :
    (sign, depthZeroRoot m) ∈ (enlargeFullPacketRequest R).labels := by
  cases sign with
  | false =>
    exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
  | true =>
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl))

/-- The original plan of the root-augmented request, read as a plan of `R`.
Its truncations are the cuts already chosen for that request. -/
private def fullTailPlan (D : PacketData C) (R : PacketRequest m n k b) :
    PlannedPacketRequest C R :=
  let Q := enlargeFullPacketRequest R
  let P := D.plan Q
  { toQuantitativePacketPlan := {
      toPacketPlan := {
        working := P.working
        refines := request_refines_trans (request_refines_enlarged R) P.refines }
      comparisons := P.comparisons
      comparisons_clockFree := P.comparisons_clockFree }
    buffer_requests := P.buffer_requests
    safe_interval := P.safe_interval
    collar_window := P.collar_window
    truncation := P.truncation
    truncation_terms := P.truncation_terms
    child_use := P.child_use
    backgroundTruncation := P.backgroundTruncation
    backgroundTruncation_terms := P.backgroundTruncation_terms
    background_child_use := P.background_child_use }

/-- Announcing both roots of the full tail keeps the held demands. -/
theorem canonicalFullPacketTailRequest_held {L R : PacketRequest m n k b}
    (kept : HeldDemandsKept L R) :
    HeldDemandsKept (canonicalFullPacketTailRequest L) (canonicalFullPacketTailRequest R) := by
  classical
  have listed (Q : PacketRequest m n k b) (x : Bool × PacketLabel m) :
      x ∈ (enlargeFullPacketRequest Q).labels ↔
        x ∈ Q.labels ∨ (x = (true, depthZeroRoot m) ∨ x = (false, depthZeroRoot m)) := by
    simp only [enlargeFullPacketRequest, Finset.mem_union, Finset.mem_singleton, or_assoc]
  exact kept.addFixed (fun x => x = (true, depthZeroRoot m) ∨ x = (false, depthZeroRoot m))
    (fun _ => False) (listed L) (fun x mem => (listed R x).mp mem)
    (fun _ => (or_iff_left id).symm) (fun _ mem => Or.inl mem) rfl rfl rfl rfl rfl rfl rfl

/-- The root-augmented plan keeps the held demands of the packet's own plan. -/
private theorem fullTailPlan_held (D : PacketData C) (planHeld : PlanKeepsHeld D) :
    PreparationKeepsHeld C (fun R => (fullTailPlan D R).working) :=
  fun zeros kept => planHeld (zeros.mono (request_refines_enlarged _))
    (canonicalFullPacketTailRequest_held kept)

/-- The same histories, indexed by the root-augmented plans. -/
private def fullTailAvailability (D : PacketData C) :
    PacketAvailability C (fullTailPlan D) where
  History := D.availability.History
  state := D.availability.state
  free_rules := D.availability.free_rules
  next := D.availability.next
  requested := D.availability.requested
  compatible := D.availability.compatible
  initial_joins := fun R => by
    calc
      (fullTailPlan D R).working.retainedJoins =
          (D.plan (enlargeFullPacketRequest R)).working.retainedJoins := rfl
      _ = (enlargeFullPacketRequest R).retainedJoins :=
        D.availability.initial_joins (enlargeFullPacketRequest R)
      _ = R.retainedJoins := rfl
  extension_joins := D.availability.extension_joins
  clock_expression := D.availability.clock_expression
  gap_expressions := D.availability.gap_expressions
  same_path := D.availability.same_path
  anchor := D.availability.anchor
  lifts := D.availability.lifts
  joins := D.availability.joins
  join_collars := D.availability.join_collars
  collar_window := D.availability.collar_window
  through_anchors := fun R targets =>
    D.availability.through_anchors (enlargeFullPacketRequest R) targets

/-- The tail evaluation is the original raw evaluation, on the same domains
and with the same lifts. Source: 04-calculus.tex:95–109,1033–1048. -/
private def fullTailEvaluation {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) :
    LaterTailEvaluation C.toPacketAtlas.asLaterTail E where
  domain := E.domain
  domain_open := E.domain_open
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  raw := E.raw
  lift := fun sign j α _ => E.raw_lift sign j α
  requested := fun sign j α _ h => E.requested_band sign j α h
  domain_uses := fun u hu hnone _ hvalid => by
    have h := E.requested_domains u hu
    rw [hnone] at h
    exact h hvalid

private theorem rawRequested {R : PacketRequest m n k b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩) :
    RequestedSourceObject (C := C) R sign j
      (PacketAtom.raw (C := C) sign ⟨j.castSucc, α⟩) :=
  Or.inl ⟨α, rfl, hα⟩

/-- Supported defects of a raw label are already the tail's sources.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
private def fullTailSources {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (direction : DefectDirection (n + k)) :
    LaterTailSources (fullTailEvaluation (E i)) sign j α word direction B.threshold where
  count := (B.sources i sign j _ (rawRequested sign j α hα) word hword direction).count
  source := (B.sources i sign j _ (rawRequested sign j α hα) word hword direction).source
  domain := (B.sources i sign j _ (rawRequested sign j α hα) word hword direction).atom_domain
  exact_sum := (B.sources i sign j _ (rawRequested sign j α hα) word hword direction).exact_sum

private theorem rawJet_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : f =ᶠ[𝓝 x] g) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f =ᶠ[𝓝 x] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons slot rest ih =>
      apply (ih.fderiv (𝕜 := ℝ)).mono
      intro y hy
      rcases slot with ⟨j, imaginary⟩
      have happly := congrArg
        (fun L : ComplexSpace d →L[ℝ] ℂ =>
          L (Pi.single j (if imaginary then Complex.I else (1 : ℂ)))) hy
      simpa [complexIndependentJet] using happly

private theorem rawJet_eqOn {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hfg : EqOn f g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word f x = complexIndependentJet word g x :=
  (rawJet_eventuallyEq (eventuallyEq_of_mem (hU.mem_nhds hx) hfg) word).eq_of_nhds

private theorem raw_eval_sum (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.eval v x + (PacketFormula.sum fs).eval v x = f.eval v x + _
    rw [ih]
    rfl

private theorem raw_atoms_sum (fs : List (PacketFormula C)) :
    (PacketFormula.sum fs).atoms = fs.flatMap PacketFormula.atoms := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms, List.flatMap_cons]
    rw [← PacketFormula.sum, ih]

private def rawChildTerm (sign : Bool) (j : Fin m) (α : Space j.val) (t : ℝ) :
    PacketFormula C :=
  PacketFormula.mul
    (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(t : ℂ)))
      (PacketFormula.exp (PacketFormula.atom (PacketAtom.logarithm sign j j)))))
    (PacketFormula.atom (PacketAtom.raw sign (PacketLabel.child j α t)))

private theorem raw_transition_eq (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) :
    PacketFormula.transition sign j α terms =
      PacketFormula.sub (PacketFormula.atom (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        (PacketFormula.sum (terms.map (rawChildTerm (C := C) sign j α))) := rfl

private theorem raw_mem_atoms_parent (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) :
    PacketAtom.raw (C := C) sign ⟨j.castSucc, α⟩ ∈
      (PacketFormula.transition sign j α terms).atoms := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.atoms, List.nil_append, List.singleton_append]
  exact List.mem_cons_self

private theorem raw_log_in_childTerm (sign : Bool) (j : Fin m) (α : Space j.val) (t : ℝ) :
    PacketAtom.logarithm (C := C) sign j j ∈ (rawChildTerm sign j α t).atoms := by
  simp only [rawChildTerm, PacketFormula.atoms, List.nil_append, List.singleton_append]
  exact List.mem_cons_self

private theorem raw_child_in_childTerm (sign : Bool) (j : Fin m) (α : Space j.val) (t : ℝ) :
    PacketAtom.raw (C := C) sign (PacketLabel.child j α t) ∈
      (rawChildTerm sign j α t).atoms := by
  simp only [rawChildTerm, PacketFormula.atoms, List.nil_append, List.singleton_append]
  exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem raw_mem_of_childTerm {sign : Bool} {j : Fin m} {α : Space j.val}
    {terms : List ℝ} {a : ℝ} (ha : a ∈ terms) {atom : PacketAtom C}
    (hatom : atom ∈ (rawChildTerm sign j α a).atoms) :
    atom ∈ (PacketFormula.transition sign j α terms).atoms := by
  rw [raw_transition_eq]
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms, List.nil_append]
  rw [raw_atoms_sum]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, hatom⟩)

private theorem raw_mem_atoms_child (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) {a : ℝ} (ha : a ∈ terms) :
    PacketAtom.raw (C := C) sign (PacketLabel.child j α a) ∈
      (PacketFormula.transition sign j α terms).atoms :=
  raw_mem_of_childTerm ha (raw_child_in_childTerm sign j α a)

private theorem raw_mem_atoms_log (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) {a : ℝ} (ha : a ∈ terms) :
    PacketAtom.logarithm (C := C) sign j j ∈
      (PacketFormula.transition sign j α terms).atoms :=
  raw_mem_of_childTerm ha (raw_log_in_childTerm sign j α a)

private theorem raw_transition_eval (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign j α terms).eval v x =
      v (PacketAtom.raw sign ⟨j.castSucc, α⟩) x -
        (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) x)) *
            v (PacketAtom.raw sign (PacketLabel.child j α t)) x).sum := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.eval, raw_eval_sum, List.map_map, Function.comp_def]
  rw [neg_one_mul]
  rfl

private theorem raw_listSum_subtype {M : Type} [AddCommMonoid M] (s : Finset ℝ) (g : ℝ → M) :
    (s.toList.map g).sum = ∑ a : s, g a.1 := by
  rw [Finset.sum_map_toList, ← Finset.sum_coe_sort]

/-- The differentiated transition of the original packet is the tail transition
of the same truncation. The local formula keeps the parent, the selected
children and the current-band logarithm.
Source: 04-calculus.tex:101–109,1033–1048. -/
private def fullTailTransition {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {H : RateThreshold m} {K : ℝ} (t : TransitionRequest m)
    (T : UniformTransition A E t H K) :
    LaterTailTransition C.toPacketAtlas.asLaterTail A E
      (fun i => fullTailEvaluation (E i)) t H K := by
  classical
  exact {
    truncation := T.truncation
    remainder := fun i word z => (T.evaluation i).jet word z
    local_remainder := by
      intro i z hz
      let V := C.toPacketAtlas.asLaterTail
      let terms := T.truncation.terms
      let formula : PacketFormula C :=
        PacketFormula.transition t.sign t.band t.prefixValues terms.toList
      obtain ⟨W0, v, hW0, hx, hreps, _, hjet⟩ := (T.evaluation i).local_formula z hz
      obtain ⟨parent, hptag, hpdom, hpeq⟩ := hreps _
        (raw_mem_atoms_parent t.sign t.band t.prefixValues terms.toList)
      have hptag' := hptag.trans ((E i).raw_lift t.sign t.band t.prefixValues)
      by_cases hterms : terms = ∅
      · have hzdom : z ∈ ((A.test i).geometry.room t.sign t.band).domain :=
          BandRoom.belowSide_subset_domain _
            (BandRoom.fringe_subset_belowSide _ hz.1)
        obtain ⟨_, rate, _, hzU, hrtag, hloc⟩ :=
          ((E i).logarithm t.sign t.band t.band).locally_represented z hzdom
        have hxin : (A.test i).input z ∈
            (C.logarithm t.sign t.band t.band).domain rate :=
          (hloc z ⟨hzU, hzdom⟩).1
        let W := W0 ∩ (C.logarithm t.sign t.band t.band).domain rate
        let childFun : ∀ a : terms,
            (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).Representative :=
          fun a => (Finset.isEmpty_coe_sort.mpr hterms).elim a
        refine ⟨W, parent, childFun, rate,
          hW0.inter ((C.logarithm t.sign t.band t.band).domain_open rate), ⟨hx, hxin⟩,
          inter_subset_left.trans hpdom, hptag', ?_, inter_subset_right,
          hrtag.trans ((E i).logarithm_lift t.sign t.band t.band), ?_⟩
        · intro a
          exact (Finset.isEmpty_coe_sort.mpr hterms).elim a
        · intro word
          rw [hjet word]
          refine rawJet_eqOn
            (hW0.inter ((C.logarithm t.sign t.band t.band).domain_open rate)) ?_ word ⟨hx, hxin⟩
          intro x hxW
          have hformula : formula.eval v x =
              (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value parent x - 0 := by
            rw [raw_transition_eval, hpeq hxW.1,
              show terms.toList = [] from Finset.toList_eq_nil.mpr hterms,
              List.map_nil, List.sum_nil]
            rfl
          have hzero : (∑ a : terms,
              Complex.exp (-(a.val : ℂ) *
                Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).value
                  (childFun a) x) = 0 := by
            haveI : IsEmpty (↥terms) := Finset.isEmpty_coe_sort.mpr hterms
            exact Fintype.sum_empty _
          exact hformula.trans (congrArg
            (fun s => (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value parent x - s)
            hzero.symm)
      · have hne : terms.Nonempty := Finset.nonempty_iff_ne_empty.mpr hterms
        obtain ⟨a0, ha0⟩ := hne
        obtain ⟨rate, hrtag, hrdom, hreq⟩ := hreps _
          (raw_mem_atoms_log t.sign t.band t.prefixValues terms.toList
            (Finset.mem_toList.mpr ha0))
        have hchild_mem (a : terms) :
            PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues a.val) ∈
              formula.atoms :=
          raw_mem_atoms_child t.sign t.band t.prefixValues terms.toList
            (Finset.mem_toList.mpr a.property)
        choose child hctag hcdom hceq using fun a => hreps _ (hchild_mem a)
        refine ⟨W0, parent, child, rate, hW0, hx, hpdom, hptag', ?_, hrdom,
          hrtag.trans ((E i).logarithm_lift t.sign t.band t.band), ?_⟩
        · intro a
          refine ⟨hcdom a, hctag a⟩
        · intro word
          rw [hjet word]
          refine rawJet_eqOn hW0 ?_ word hx
          intro x hxW
          rw [raw_transition_eval, hpeq hxW]
          have hsum :
              (terms.toList.map fun (a : ℝ) =>
                Complex.exp ((-(a : ℂ)) *
                    Complex.exp (v (PacketAtom.logarithm t.sign t.band t.band) x)) *
                  v (PacketAtom.raw t.sign
                    (PacketLabel.child t.band t.prefixValues a)) x).sum =
              ∑ a : terms,
                Complex.exp (-(a.val : ℂ) *
                  Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                  (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).value
                    (child a) x := by
            rw [raw_listSum_subtype]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hreq hxW, hceq a hxW]
            rfl
          rw [hsum]
          rfl
    estimate := T.estimate }

/-- Growth, safe columns, transitions and raw sources of one controlled family,
read on the depth-zero tail. Every label is a tail label at depth zero.
Source: 04-calculus.tex:101–127,1080–1105. -/
private def fullTailBounds {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) :
    UniformLaterTailBounds C.toPacketAtlas.asLaterTail A E
      (fun i => fullTailEvaluation (E i)) where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  coverage := fun i sign α z _ hw hd => (B.coverage i z hw).1 sign α hd
  comparisons_diverge := B.comparisons_diverge
  growth := fun i sign j α _ => B.raw_growth i sign j α
  side_growth := fun i sign j α _ => B.side_growth i sign j α
  safe_columns := fun i a ha hready => by
    obtain ⟨u, hu, safe⟩ := B.safe_columns i a ha hready
    refine ⟨u, hu, safe, ?_, ?_⟩
    · intro sign j α _ word hw z hz hzu
      exact safe.growth sign j α word hw z hz.1.1 hzu hz.1.2 hz.2
    · exact fun sign j hj α _ => safe.entering sign j hj α
  transition := fun t ht _ => fullTailTransition t (B.transition t ht)
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := fun i sign j α _ hα word hw direction =>
    fullTailSources B i sign j α hα word hw direction
  source_count := fun i sign j α _ hα word hw direction => by
    simpa [fullTailSources] using
      B.source_count i sign j (PacketAtom.raw sign ⟨j.castSucc, α⟩)
        (rawRequested sign j α hα) word hw direction
  source_precision := fun i sign j α _ hα word hw direction s => by
    simpa [fullTailSources] using
      B.source_precision i sign j (PacketAtom.raw sign ⟨j.castSucc, α⟩)
        (rawRequested sign j α hα) word hw direction s
  source_prefactor := fun i sign j α _ hα word hw direction s => by
    simpa [fullTailSources] using
      B.source_prefactor i sign j (PacketAtom.raw sign ⟨j.castSucc, α⟩)
        (rawRequested sign j α hα) word hw direction s
  source_cost := fun i sign j α _ hα word hw direction s => by
    simpa [fullTailSources] using
      B.source_cost_lower i sign j (PacketAtom.raw sign ⟨j.castSucc, α⟩)
        (rawRequested sign j α hα) word hw direction s

/-- Forgetting the central designation retains the full original raw tree,
finite plans, selected histories and differentiated estimates.
Source: 04-calculus.tex:95–158,1033–1048,1080–1105. -/
private def fullPacketTailData (D : PacketData C) (planHeld : PlanKeepsHeld D) :
    LaterTailData C C.toPacketAtlas.asLaterTail where
  plan := fullTailPlan D
  plan_held := fullTailPlan_held D planHeld
  root_requested := fun R sign =>
    (D.plan (enlargeFullPacketRequest R)).refines.1 (depthZeroRoot_mem_enlarged R sign)
  root_fringe_use := fun _ _ _ hj => by
    change _ = 0 at hj
    omega
  truncation := fun R t ht _ => (fullTailPlan D R).truncation t ht
  child_use := fun R t ht _ a ha => (fullTailPlan D R).child_use t ht a ha
  availability := fullTailAvailability D
  history_tail := fun h u =>
    fullTailEvaluation ((D.availability.state h).evaluation u)
  history_bounds := fun h =>
    ⟨fullTailBounds (D.availability.state h).bounds.toUniformPacketBounds⟩

/-- The full-tail data selected from this exact original packet data.
Its availability retains the original histories, states and successor operation.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–158,1033–1048. -/
def canonicalFullPacketTailData (D : PacketData C) (planHeld : PlanKeepsHeld D) :
    LaterTailData C C.toPacketAtlas.asLaterTail :=
  fullPacketTailData D planHeld

/-- Forgetting the central designation retains the full original raw
tree, finite plans, selected histories and differentiated estimates.
Source: 04-calculus.tex:95–158,1033–1048,1080–1105. -/
-- Add the two depth-zero root labels before applying D.plan; keep its cuts.
-- Reindex D.availability through this request augmentation, keeping its states.
-- The tail evaluation is the original E.raw with the same domains and lifts.
-- Project each state's actual bounds, transitions and sources to tail bounds.
-- All tail-label guards at depth zero are automatic; no new source is needed.
theorem exists_full_packet_tail_data {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (D : PacketData C) (planHeld : PlanKeepsHeld D) :
    Nonempty (LaterTailData C C.toPacketAtlas.asLaterTail) :=
  ⟨fullPacketTailData D planHeld⟩

#print axioms canonicalFullPacketTailRequest_held
#print axioms canonicalFullPacketTailData

end Hilbert16.InversePackets
